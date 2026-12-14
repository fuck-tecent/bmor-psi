import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Conjectures.Tfc.Tf008.Pack06
import Conjectures.Tfc.Tf008.Pack07
import Conjectures.Tfc.Tf008.Pack08

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Operator-norm parameter Lipschitz control for the actual Gamma convolution

F043 / TF008, weighted-map Section 2, parameter part of (2.3).
The strict outer-to-middle interval margins absorb the source logarithm
before integration. Both endpoint kernels are the original Gamma kernels.
Their already proved sharp potential decay pays the same operator-norm
conclusion. Coefficient C1, its compact derivative bound, the kernel mean
value argument and the all-input operator estimate are proved here.
No kernel Lipschitz law, compactness, inverse or ground-state entry is assumed.
-/


open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction Pointwise

namespace TfcTf000.NearNewtonRieszParameter

open TfcTf000.NearNewtonSpace TfcTf000.NearNewtonRieszDecay TfcTf000.NearNewtonRieszMap
open TfcTf000.SmallSetInteraction

private theorem gamma_contDiffAt_pos {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ 1 Real.Gamma s := by
  let U : Set ℂ := {z | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ Complex.Gamma U := by
    intro z hz
    apply (Complex.differentiableAt_Gamma z ?_).differentiableWithinAt
    intro n heq
    have hre : z.re = -(n : ℝ) := by
      simpa only [Complex.neg_re, Complex.natCast_re] using congrArg Complex.re heq
    have hpos : 0 < z.re := hz
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hz : (s : ℂ) ∈ U := by simpa only [U, mem_setOf_eq, Complex.ofReal_re] using hs
  have hc : ContDiffAt ℂ 1 Complex.Gamma (s : ℂ) :=
    (hd.contDiffOn hU).contDiffAt (hU.mem_nhds hz)
  exact hc.real_of_complex

/-- The literal Gamma coefficient is C1 on the original open alpha range. -/
theorem rieszConstant_contDiffAt {N : ℕ} {alpha : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) : ContDiffAt ℝ 1 (rieszConstant N) alpha := by
  have hnum : ContDiffAt ℝ 1 (fun t : ℝ => Real.Gamma (((N : ℝ) - t) / 2)) alpha := by
    simpa only [Function.comp_def] using
      ContDiffAt.comp (𝕜 := ℝ) (g := Real.Gamma)
        (f := fun t : ℝ => ((N : ℝ) - t) / 2) alpha
        (gamma_contDiffAt_pos (by linarith : 0 < ((N : ℝ) - alpha) / 2))
        (by fun_prop : ContDiffAt ℝ 1 (fun t : ℝ => ((N : ℝ) - t) / 2) alpha)
  have hgam : ContDiffAt ℝ 1 (fun t : ℝ => Real.Gamma (t / 2)) alpha := by
    simpa only [Function.comp_def] using
      ContDiffAt.comp (𝕜 := ℝ) (g := Real.Gamma) (f := fun t : ℝ => t / 2) alpha
        (gamma_contDiffAt_pos (half_pos ha))
        (by fun_prop : ContDiffAt ℝ 1 (fun t : ℝ => t / 2) alpha)
  have hpow : ContDiffAt ℝ 1 (fun t : ℝ => (2 : ℝ) ^ t) alpha := by
    simp_rw [Real.rpow_def_of_pos two_pos]
    fun_prop
  have hden : ContDiffAt ℝ 1
      (fun t : ℝ => Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ t * Real.Gamma (t / 2)) alpha :=
    ((contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℝ => Real.pi ^ ((N : ℝ) / 2)) alpha).mul hpow).mul hgam
  exact hnum.div hden (mul_ne_zero (mul_ne_zero
    (Real.rpow_pos_of_pos Real.pi_pos _).ne' (Real.rpow_pos_of_pos two_pos alpha).ne')
    (Real.Gamma_pos_of_pos (half_pos ha)).ne')

/-- Continuity of the actual coefficient derivative, including all endpoints
of compact alpha intervals strictly contained in (0,N). -/
theorem rieszConstant_deriv_continuousOn (N : ℕ) :
    ContinuousOn (deriv (rieszConstant N)) (Ioo (0 : ℝ) (N : ℝ)) := by
  intro alpha halpha
  exact ((rieszConstant_contDiffAt halpha.1 halpha.2).derivWithin
    (m := 0) (by norm_num)).continuousAt.continuousWithinAt

private theorem coefficient_uniform_bound {N : ℕ} {c e : ℝ}
    (hc : 0 < c) (heN : e < (N : ℝ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ alpha ∈ Icc c e,
      |rieszConstant N alpha| ≤ B ∧ |deriv (rieszConstant N) alpha| ≤ B := by
  have hsub : Icc c e ⊆ Ioo (0 : ℝ) (N : ℝ) := fun t ht =>
    ⟨hc.trans_le ht.1, ht.2.trans_lt heN⟩
  have hcont : ContinuousOn (rieszConstant N) (Icc c e) := by
    intro t ht
    exact (rieszConstant_contDiffAt (hsub ht).1 (hsub ht).2).continuousAt.continuousWithinAt
  obtain ⟨B0, hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((rieszConstant_deriv_continuousOn N).mono hsub)
  refine ⟨max (max B0 B1) 0, le_max_right _ _, fun t ht => ⟨?_, ?_⟩⟩
  · have hb0 : |rieszConstant N t| ≤ B0 := by simpa only [Real.norm_eq_abs] using hB0 t ht
    exact hb0.trans
      ((le_max_left B0 B1).trans (le_max_left _ _))
  · have hb1 : |deriv (rieszConstant N) t| ≤ B1 := by simpa only [Real.norm_eq_abs] using hB1 t ht
    exact hb1.trans
      ((le_max_right B0 B1).trans (le_max_left _ _))

/-- Strict exponent margins absorb both the near-zero and large-radius log.
This is the source logarithmic domination used before the row integration. -/
private theorem power_log_bound {r a alpha b delta n : ℝ} (hr : 0 < r)
    (hdelta : 0 < delta) (hlo : a ≤ alpha - delta) (hhi : alpha + delta ≤ b) :
    r ^ (alpha - n) * (1 + |Real.log r|) ≤
      (1 + 1 / delta) * (r ^ (a - n) + r ^ (b - n)) := by
  have hfactor : 0 ≤ 1 + 1 / delta := by positivity
  by_cases hr1 : 1 ≤ r
  · have hbase : r ^ (alpha - n) ≤ r ^ (b - n) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
    have hlog : |Real.log r| ≤ r ^ delta / delta := by
      rw [abs_of_nonneg (Real.log_nonneg hr1)]
      exact Real.log_le_rpow_div hr.le hdelta
    have hlogpower : r ^ (alpha - n) * |Real.log r| ≤ r ^ (b - n) / delta := by
      calc
        _ ≤ r ^ (alpha - n) * (r ^ delta / delta) :=
          mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hr.le _)
        _ = r ^ (alpha - n + delta) / delta := by
          rw [← mul_div_assoc, ← Real.rpow_add hr]
        _ ≤ _ := div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)) hdelta.le
    calc
      _ = r ^ (alpha - n) + r ^ (alpha - n) * |Real.log r| := by ring
      _ ≤ r ^ (b - n) + r ^ (b - n) / delta := add_le_add hbase hlogpower
      _ = (1 + 1 / delta) * r ^ (b - n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Real.rpow_nonneg hr.le _)) hfactor
  · have hr1' : r ≤ 1 := (not_le.mp hr1).le
    have hbase : r ^ (alpha - n) ≤ r ^ (a - n) :=
      Real.rpow_le_rpow_of_exponent_ge hr hr1' (by linarith)
    have hlog : |Real.log r| * r ^ delta ≤ 1 / delta := by
      simpa only [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr delta)] using
        (Real.abs_log_mul_self_rpow_lt r delta hr hr1' hdelta).le
    have hlogpower : r ^ (alpha - n) * |Real.log r| ≤ r ^ (a - n) / delta := by
      calc
        _ = r ^ (alpha - n - delta) * (|Real.log r| * r ^ delta) := by
          calc
            _ = (r ^ (alpha - n - delta) * r ^ delta) * |Real.log r| := by
              rw [← Real.rpow_add hr, sub_add_cancel]
            _ = _ := by ring
        _ ≤ r ^ (alpha - n - delta) * (1 / delta) :=
          mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hr.le _)
        _ = r ^ (alpha - n - delta) / delta := by ring
        _ ≤ _ := div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge hr hr1' (by linarith)) hdelta.le
    calc
      _ = r ^ (alpha - n) + r ^ (alpha - n) * |Real.log r| := by ring
      _ ≤ r ^ (a - n) + r ^ (a - n) / delta := add_le_add hbase hlogpower
      _ = (1 + 1 / delta) * r ^ (a - n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (Real.rpow_nonneg hr.le _)) hfactor

/-- A derived uniform pointwise parameter bound for the unchanged kernel.
The zero-origin representative is included literally. -/
theorem rieszKernel_parameter_lipschitz {N : ℕ} {a c e b : ℝ}
    (ha : 0 < a) (hac : a < c) (hce : c ≤ e) (heb : e < b)
    (hbN : b < (N : ℝ)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ alpha ∈ Icc c e, ∀ beta ∈ Icc c e, ∀ z : Space N,
      |rieszKernel N alpha z - rieszKernel N beta z| ≤
        A * |alpha - beta| * (rieszKernel N a z + rieszKernel N b z) := by
  have hc : 0 < c := ha.trans hac
  have heN : e < (N : ℝ) := heb.trans hbN
  have haN : a < (N : ℝ) := (hac.trans_le hce).trans heN
  have hb : 0 < b := (hc.trans_le hce).trans heb
  obtain ⟨B, hB, hcoef⟩ := coefficient_uniform_bound hc heN
  let delta : ℝ := min (c - a) (b - e)
  have hdelta : 0 < delta := lt_min (sub_pos.mpr hac) (sub_pos.mpr heb)
  let L : ℝ := 1 + 1 / delta
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  let J : ℝ := max (rieszConstant N a)⁻¹ (rieszConstant N b)⁻¹
  have hJ : 0 ≤ J := (inv_nonneg.mpr (rieszConstant_pos ha haN).le).trans (le_max_left _ _)
  let A : ℝ := B * L * J
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hB hL) hJ
  refine ⟨A, hA, fun alpha halpha beta hbeta z => ?_⟩
  by_cases hz : z = 0
  · subst z
    simp only [rieszKernel_zero, sub_self, abs_zero, zero_add, mul_zero, le_refl]
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hderiv : ∀ t ∈ Icc c e,
      HasDerivAt (fun v : ℝ => rieszConstant N v * ‖z‖ ^ (v - (N : ℝ)))
        (deriv (rieszConstant N) t * ‖z‖ ^ (t - (N : ℝ)) +
          rieszConstant N t * (‖z‖ ^ (t - (N : ℝ)) * Real.log ‖z‖)) t := by
    intro t ht
    have hp : HasDerivAt (fun v : ℝ => ‖z‖ ^ (v - (N : ℝ)))
        (‖z‖ ^ (t - (N : ℝ)) * Real.log ‖z‖) t := by
      have hcomp := (Real.hasStrictDerivAt_const_rpow hr (t - (N : ℝ))).hasDerivAt.comp t
        ((hasDerivAt_id t).sub_const (N : ℝ))
      have hp' := hcomp.congr_of_eventuallyEq (f₁ := fun v : ℝ => ‖z‖ ^ (v - (N : ℝ)))
        (Eventually.of_forall (fun _ => rfl))
      simpa only [mul_one] using hp'
    exact ((rieszConstant_differentiableAt (hc.trans_le ht.1)
      (ht.2.trans_lt heN)).hasDerivAt.mul hp).congr_of_eventuallyEq
        (Eventually.of_forall (fun _ => rfl))
  have hpowers : ‖z‖ ^ (a - (N : ℝ)) + ‖z‖ ^ (b - (N : ℝ)) ≤
      J * (rieszKernel N a z + rieszKernel N b z) := by
    have hka : ‖z‖ ^ (a - (N : ℝ)) = (rieszConstant N a)⁻¹ * rieszKernel N a z := by
      rw [rieszKernel_eq_of_ne_zero N a hz, ← mul_assoc,
        inv_mul_cancel₀ (rieszConstant_pos ha haN).ne', one_mul]
    have hkb : ‖z‖ ^ (b - (N : ℝ)) = (rieszConstant N b)⁻¹ * rieszKernel N b z := by
      rw [rieszKernel_eq_of_ne_zero N b hz, ← mul_assoc,
        inv_mul_cancel₀ (rieszConstant_pos hb hbN).ne', one_mul]
    rw [hka, hkb, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (rieszKernel_nonneg ha haN z)) (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (rieszKernel_nonneg hb hbN z))
  have hbound : ∀ t ∈ Icc c e,
      ‖deriv (rieszConstant N) t * ‖z‖ ^ (t - (N : ℝ)) +
        rieszConstant N t * (‖z‖ ^ (t - (N : ℝ)) * Real.log ‖z‖)‖ ≤
      A * (rieszKernel N a z + rieszKernel N b z) := by
    intro t ht
    have hlow : a ≤ t - delta := by
      have hd := min_le_left (c - a) (b - e)
      change delta ≤ c - a at hd
      linarith [ht.1]
    have hhigh : t + delta ≤ b := by
      have hd := min_le_right (c - a) (b - e)
      change delta ≤ b - e at hd
      linarith [ht.2]
    obtain ⟨hc0, hc1⟩ := hcoef t ht
    rw [Real.norm_eq_abs]
    calc
      _ ≤ |deriv (rieszConstant N) t| * ‖z‖ ^ (t - (N : ℝ)) +
          |rieszConstant N t| * (‖z‖ ^ (t - (N : ℝ)) * |Real.log ‖z‖|) := by
        simpa only [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _)] using
          abs_add_le (deriv (rieszConstant N) t * ‖z‖ ^ (t - (N : ℝ)))
            (rieszConstant N t * (‖z‖ ^ (t - (N : ℝ)) * Real.log ‖z‖))
      _ ≤ B * ‖z‖ ^ (t - (N : ℝ)) + B * (‖z‖ ^ (t - (N : ℝ)) * |Real.log ‖z‖|) := add_le_add (mul_le_mul_of_nonneg_right hc1 (Real.rpow_nonneg hr.le _))
          (mul_le_mul_of_nonneg_right hc0 (mul_nonneg (Real.rpow_nonneg hr.le _) (abs_nonneg _)))
      _ = B * (‖z‖ ^ (t - (N : ℝ)) * (1 + |Real.log ‖z‖|)) := by ring
      _ ≤ B * (L * (‖z‖ ^ (a - (N : ℝ)) + ‖z‖ ^ (b - (N : ℝ)))) :=
        mul_le_mul_of_nonneg_left (power_log_bound hr hdelta hlow hhigh) hB
      _ ≤ B * (L * (J * (rieszKernel N a z + rieszKernel N b z))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpowers hL) hB
      _ = _ := by dsimp only [A]; ring
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hderiv t ht).hasDerivWithinAt) hbound (convex_Icc c e) hbeta halpha
  rw [rieszKernel_eq_of_ne_zero N alpha hz, rieszKernel_eq_of_ne_zero N beta hz]
  simpa only [Real.norm_eq_abs, mul_assoc, mul_left_comm, mul_comm] using hm

private theorem weighted_envelope_potential {N : ℕ} (hN : 1 ≤ N)
    {alpha d sigma M : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hd : (N : ℝ) < d) (hσ : sigma + alpha ≤ (N : ℝ)) (hM : 0 ≤ M)
    {rho : Profile N} (hrho : AEStronglyMeasurable rho (lebesgue N))
    (hb : ∀ y, ‖rho y‖ ≤ M * decay d y) (x : Space N) :
    weight sigma x * densityPotential N alpha rho x ≤ decayConstant N alpha d * M := by
  have hdecay := (densityPotential_decay hN ha haN hd hM hrho hb x).2
  have hscale : weight sigma x * (1 + ‖x‖) ^ (alpha - (N : ℝ)) ≤ 1 := by
    unfold weight
    rw [← Real.rpow_add (by positivity : 0 < (1 : ℝ) + ‖x‖)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith)
  calc
    _ ≤ weight sigma x * ‖densityPotential N alpha rho x‖ :=
      mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using
        (le_abs_self (densityPotential N alpha rho x))) (weight_pos sigma x).le
    _ ≤ weight sigma x * (M * decayConstant N alpha d * (1 + ‖x‖) ^ (alpha - (N : ℝ))) :=
      mul_le_mul_of_nonneg_left hdecay (weight_pos sigma x).le
    _ = (decayConstant N alpha d * M) *
        (weight sigma x * (1 + ‖x‖) ^ (alpha - (N : ℝ))) := by ring
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hscale
        (mul_nonneg (decayConstant_nonneg ha haN) hM)

/-- The source interval family is exactly the frozen actual Gamma convolution;
all proof arguments are obtained from the displayed interval. -/
def intervalRieszMap {N : ℕ} (hN : 1 ≤ N) {a b d sigma : ℝ}
    (ha : 0 < a) (hbN : b < (N : ℝ)) (hd : (N : ℝ) < d)
    (hσ : sigma + b ≤ (N : ℝ)) (alpha : ℝ) (halpha : alpha ∈ Icc a b) :
    WeightedRadial N d →L[ℝ] WeightedRadial N sigma :=
  rieszMap (sigma := sigma) hN (ha.trans_le halpha.1) (halpha.2.trans_lt hbN) hd
    (by linarith [halpha.2])

/-- Original (2.3) in the bounded-operator norm, uniform before all inputs.
The strict outer margins are chosen from the original strict sigma range. -/
theorem rieszMap_parameter_lipschitz {N : ℕ} (hN : 1 ≤ N)
    {a c e b d sigma : ℝ} (ha : 0 < a) (hac : a < c) (hce : c ≤ e)
    (heb : e < b) (hbN : b < (N : ℝ)) (hd : (N : ℝ) < d)
    (hσ : sigma + b ≤ (N : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ alpha (halpha : alpha ∈ Icc c e),
      ∀ beta (hbeta : beta ∈ Icc c e),
        ‖intervalRieszMap hN ha hbN hd hσ alpha
            ⟨hac.le.trans halpha.1, halpha.2.trans heb.le⟩ -
          intervalRieszMap hN ha hbN hd hσ beta
            ⟨hac.le.trans hbeta.1, hbeta.2.trans heb.le⟩‖ ≤ C * |alpha - beta| := by
  have hc : 0 < c := ha.trans hac
  have heN : e < (N : ℝ) := heb.trans hbN
  have haN : a < (N : ℝ) := (hac.trans_le hce).trans heN
  have hb : 0 < b := (hc.trans_le hce).trans heb
  obtain ⟨A, hA, hkernel⟩ := rieszKernel_parameter_lipschitz ha hac hce heb hbN
  let C : ℝ := A * (decayConstant N a d + decayConstant N b d)
  have hC : 0 ≤ C := mul_nonneg hA
    (add_nonneg (decayConstant_nonneg ha haN) (decayConstant_nonneg hb hbN))
  refine ⟨C, hC, fun alpha halpha beta hbeta => ?_⟩
  have halpha0 : 0 < alpha := hc.trans_le halpha.1
  have halphaN : alpha < (N : ℝ) := halpha.2.trans_lt heN
  have hbeta0 : 0 < beta := hc.trans_le hbeta.1
  have hbetaN : beta < (N : ℝ) := hbeta.2.trans_lt heN
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (abs_nonneg _))
  intro H
  apply (norm_le_iff_weighted sigma _
    (mul_nonneg (mul_nonneg hC (abs_nonneg _)) (norm_nonneg H))).mpr
  intro x
  let rho : Profile N := fun y => |physical d H y|
  have hrho : AEStronglyMeasurable rho (lebesgue N) :=
    (continuous_abs.comp (physical_continuous d H)).aestronglyMeasurable
  have henv : ∀ y, ‖rho y‖ ≤ ‖H‖ * decay d y := by
    intro y
    simpa only [rho, Real.norm_eq_abs, abs_abs, decay] using physical_abs_le_rpow d H y
  have hia := (densityPotential_decay hN ha haN hd (norm_nonneg H) hrho henv x).1
  have hib := (densityPotential_decay hN hb hbN hd (norm_nonneg H) hrho henv x).1
  have hmaj : ∀ᵐ y ∂lebesgue N,
      ‖(rieszKernel N alpha (x - y) - rieszKernel N beta (x - y)) * physical d H y‖ ≤
        (A * |alpha - beta|) * (rieszKernel N a (x - y) * rho y + rieszKernel N b (x - y) * rho y) := by
    exact Eventually.of_forall (fun y => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc
        _ ≤ (A * |alpha - beta| * (rieszKernel N a (x - y) + rieszKernel N b (x - y))) *
            |physical d H y| := mul_le_mul_of_nonneg_right
              (hkernel alpha halpha beta hbeta (x - y)) (abs_nonneg _)
        _ = _ := by dsimp only [rho]; ring)
  have hint := norm_integral_le_of_norm_le ((hia.add hib).const_mul (A * |alpha - beta|)) hmaj
  rw [show (fun y => (rieszKernel N alpha (x - y) - rieszKernel N beta (x - y)) * physical d H y) =
      (fun y => rieszKernel N alpha (x - y) * physical d H y) -
        (fun y => rieszKernel N beta (x - y) * physical d H y) from by
    funext y
    exact sub_mul _ _ _, integral_sub' (row_integrable hN halpha0 halphaN hd H x)
      (row_integrable hN hbeta0 hbetaN hd H x), integral_const_mul, integral_add' hia hib] at hint
  change ‖densityPotential N alpha (physical d H) x - densityPotential N beta (physical d H) x‖ ≤
    (A * |alpha - beta|) * (densityPotential N a rho x + densityPotential N b rho x) at hint
  have hwa := weighted_envelope_potential (sigma := sigma) hN ha haN hd
    (by linarith)
    (norm_nonneg H) hrho henv x
  have hwb := weighted_envelope_potential hN hb hbN hd hσ (norm_nonneg H) hrho henv x
  have hweighted : weight sigma x *
      |densityPotential N alpha (physical d H) x - densityPotential N beta (physical d H) x| ≤
      (C * |alpha - beta|) * ‖H‖ := by
    calc
      _ ≤ weight sigma x * ((A * |alpha - beta|) *
          (densityPotential N a rho x + densityPotential N b rho x)) :=
        mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hint) (weight_pos sigma x).le
      _ = (A * |alpha - beta|) * (weight sigma x * densityPotential N a rho x +
          weight sigma x * densityPotential N b rho x) := by ring
      _ ≤ (A * |alpha - beta|) * (decayConstant N a d * ‖H‖ + decayConstant N b d * ‖H‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hwa hwb) (mul_nonneg hA (abs_nonneg _))
      _ = _ := by dsimp only [C]; ring
  have hsubphysical : ∀ V W : WeightedRadial N sigma,
      physical sigma (V - W) = physical sigma V - physical sigma W := by
    intro V W
    funext y
    change ((V : Space N →ᵇ ℝ) y - (W : Space N →ᵇ ℝ) y) / weight sigma y =
      (V : Space N →ᵇ ℝ) y / weight sigma y - (W : Space N →ᵇ ℝ) y / weight sigma y
    exact sub_div _ _ _
  simpa only [ContinuousLinearMap.sub_apply, hsubphysical, Pi.sub_apply,
    intervalRieszMap, physical_rieszMap] using hweighted

end TfcTf000.NearNewtonRieszParameter
end S01

section S02
/-!
# Exact interior value of the original Newton shell integral

F027, G1.1. The actual radial shell ODE makes r^(N-1) w' constant on
(0,s). The actual shell's C2 regularity at its center makes this flux tend
to zero there. Thus its derivative vanishes and its interior value equals
its already proved literal Gamma origin value. No finite-origin premise
about a ground-state profile, desired shell law, or ODE solution uniqueness
is assumed. The equal-radius singular shell remains a separate obligation.
-/



open Set Filter MeasureTheory InnerProductSpace Metric
open scoped Topology

namespace TfcTf000.NewtonShellInterior

open TfcTf000.NewtonRepresentation TfcTf000.NewtonShellHarmonic TfcTf000.NewtonRadialHarmonic

private theorem flux_hasDerivAt_zero {n : ℕ} (hn : 0 < n) {w : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hw : ContDiffAt ℝ 2 w r)
    (hode : deriv (deriv w) r + (n : ℝ) / r * deriv w r = 0) :
    HasDerivAt (fun t : ℝ => t ^ n * deriv w t) 0 r := by
  have hwd : ContDiffAt ℝ 1 (deriv w) r := hw.derivWithin (by norm_num)
  have hp : r ^ n = r ^ (n - 1) * r := by
    calc
      r ^ n = r ^ ((n - 1) + 1) := by congr 1; omega
      _ = r ^ (n - 1) * r := pow_succ r (n - 1)
  have hode' : r * deriv (deriv w) r + (n : ℝ) * deriv w r = 0 := by
    calc
      _ = r * (deriv (deriv w) r + (n : ℝ) / r * deriv w r) := by
        field_simp [hr.ne'] <;> ring
      _ = 0 := by rw [hode, mul_zero]
  apply ((hasDerivAt_pow n r).mul (hwd.differentiableAt one_ne_zero).hasDerivAt).congr_deriv
  calc
    _ = r ^ (n - 1) * (r * deriv (deriv w) r + (n : ℝ) * deriv w r) := by
      rw [hp]
      ring
    _ = 0 := by rw [hode', mul_zero]

/-- This classification lemma's analytic premises are explicitly paid for
the genuine shell profile in the public consumer below. -/
private theorem constant_of_radialODE {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s)
    {w : ℝ → ℝ} (hw0 : ContDiffAt ℝ 2 w 0)
    (hw : ∀ r ∈ Ioo (0 : ℝ) s, ContDiffAt ℝ 2 w r)
    (hode : ∀ r ∈ Ioo (0 : ℝ) s,
      deriv (deriv w) r + (n : ℝ) / r * deriv w r = 0) :
    ∀ r ∈ Ioo (0 : ℝ) s, w r = w 0 := by
  let flux : ℝ → ℝ := fun r => r ^ n * deriv w r
  have hflux : ∀ r ∈ Ioo (0 : ℝ) s, HasDerivAt flux 0 r :=
    fun r hr => flux_hasDerivAt_zero hn hr.1 (hw r hr) (hode r hr)
  have hfDiff : DifferentiableOn ℝ flux (Ioo (0 : ℝ) s) :=
    fun r hr => (hflux r hr).differentiableAt.differentiableWithinAt
  have hfZero : (Ioo (0 : ℝ) s).EqOn (deriv flux) 0 :=
    fun r hr => (hflux r hr).deriv
  obtain ⟨A, hA⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (𝕜 := ℝ) (0 : ℝ) s).isPreconnected hfDiff hfZero
  have hp0 : Tendsto (fun r : ℝ => r ^ n) (𝓝[>] 0) (𝓝 0) := by
    have hp : Continuous (fun r : ℝ => r ^ n) := by fun_prop
    simpa only [zero_pow hn.ne'] using
      (hp.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hwd0 : ContDiffAt ℝ 1 (deriv w) 0 := hw0.derivWithin (by norm_num)
  have hd0 : Tendsto (deriv w) (𝓝[>] 0) (𝓝 (deriv w 0)) :=
    hwd0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hflux0 : Tendsto flux (𝓝[>] 0) (𝓝 0) := by
    simpa only [flux, zero_mul] using hp0.mul hd0
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hlt : ∀ᶠ r : ℝ in 𝓝[>] 0, r < s :=
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0) (Iio_mem_nhds hs)
  have hfluxA : flux =ᶠ[𝓝[>] 0] (fun _ => A) := by
    filter_upwards [hpos, hlt] with r hr hrs
    exact hA r ⟨hr, hrs⟩
  have hA0 : A = 0 := tendsto_nhds_unique
    ((tendsto_const_nhds : Tendsto (fun _ : ℝ => A) (𝓝[>] 0) (𝓝 A)).congr' hfluxA.symm) hflux0
  have hwZero : (Ioo (0 : ℝ) s).EqOn (deriv w) 0 := by
    intro r hr
    have h : r ^ n * deriv w r = 0 := (hA r hr).trans hA0
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero n hr.1.ne')
  have hwDiff : DifferentiableOn ℝ w (Ioo (0 : ℝ) s) :=
    fun r hr => ((hw r hr).differentiableAt two_ne_zero).differentiableWithinAt
  obtain ⟨B, hB⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (𝕜 := ℝ) (0 : ℝ) s).isPreconnected hwDiff hwZero
  have hwB : w =ᶠ[𝓝[>] 0] (fun _ => B) := by
    filter_upwards [hpos, hlt] with r hr hrs
    exact hB r ⟨hr, hrs⟩
  have hB0 : B = w 0 := tendsto_nhds_unique
    ((tendsto_const_nhds : Tendsto (fun _ : ℝ => B) (𝓝[>] 0) (𝓝 B)).congr' hwB.symm)
    (hw0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  intro r hr
  exact (hB r hr).trans hB0

/-- The genuine shell profile is smooth at its center because its integration
sphere is a positive distance away. No profile-origin bound is used. -/
theorem shellProfile_contDiffAt_zero {N : ℕ} (hN : 3 ≤ N) {s : ℝ}
    (hs : 0 < s) (θ : UnitSphere N) : ContDiffAt ℝ 2 (shellProfile s θ) 0 := by
  have hnot : ‖(0 : ℝ) • θ.1‖ ≠ s := by
    simpa only [zero_smul, norm_zero] using hs.ne
  have hspace : ContDiffAt ℝ 2 (fun x : Space N => kernelShell N x s) ((0 : ℝ) • θ.1) :=
    (kernelShell_harmonicAt hN hs hnot).1
  have hline : ContDiffAt ℝ 2 (fun t : ℝ => t • θ.1) 0 := by
    exact (contDiffAt_id : ContDiffAt ℝ 2 (fun t : ℝ => t) 0).smul_const θ.1
  have hcomp := hspace.comp (0 : ℝ) hline
  change ContDiffAt ℝ 2 (shellProfile s θ) 0 at hcomp
  exact hcomp

/-- Full original interior formula at every 0 < r < s and every N >= 3.
The Gamma normalization is reused from the actual origin calculation. -/
theorem shellProfile_eq_origin_of_lt {N : ℕ} (hN : 3 ≤ N) {s r : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hrs : r < s) (θ : UnitSphere N) :
    shellProfile s θ r = s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  have hn : 0 < N - 1 := by omega
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hconst := constant_of_radialODE hn hs (shellProfile_contDiffAt_zero hN hs θ)
    (fun t ht => shellProfile_contDiffAt hN hs ht.1 (ne_of_lt ht.2) θ)
    (fun t ht => by rw [hcast]; exact shellProfile_ode hN hs ht.1 (ne_of_lt ht.2) θ)
    r ⟨hr, hrs⟩
  calc
    shellProfile s θ r = shellProfile s θ 0 := hconst
    _ = kernelShell N 0 s := by simp only [shellProfile, zero_smul]
    _ = _ := kernelShell_origin hN hs

/-- The actual interior shell law in the original spatial variables. -/
theorem kernelShell_eq_origin_of_norm_lt {N : ℕ} (hN : 3 ≤ N) {s : ℝ}
    (hs : 0 < s) {x : Space N} (hxs : ‖x‖ < s) :
    kernelShell N x s = s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  by_cases hx : x = 0
  · subst x
    exact kernelShell_origin hN hs
  · let θ : UnitSphere N := ⟨‖x‖⁻¹ • x, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
    rw [kernelShell_eq_shellProfile hN s θ x]
    exact shellProfile_eq_origin_of_lt hN hs (norm_pos_iff.mpr hx) hxs θ

end TfcTf000.NewtonShellInterior
end S02

section S03
/-!
# Kernel bounds actually consumed by finite weighted extension energy

F044 / TF006. The same Gamma kernel is bounded by its full radial-gradient
power. A derived auxiliary order between alpha/2 and min(alpha,1) supplies
a unit-mass Poisson majorant at the boundary. Its weighted squares have
genuine finite height integrals. These are inputs to the actual energy
proof, not an assumed energy class or a completed Hamiltonian result.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

def energyNearExponent (alpha : ℝ) : ℝ := 2 * alpha / (alpha + 2)

def rieszGradientEnvelope (N : ℕ) (alpha : ℝ) (x : Space N) (y : ℝ) : ℝ :=
  rieszConstant N alpha * ((N : ℝ) - alpha) *
    (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ) - 1) / 2)

def energyKernelPoissonCoefficient (N : ℕ) (alpha nu : ℝ) : ℝ :=
  rieszConstant N alpha * ((N : ℝ) - alpha) * 2 ^ ((alpha - nu) / 2) /
    poissonConstant N ((1 - nu) / 2)

theorem energyNearExponent_bounds {alpha : ℝ} (ha : 0 < alpha) (ha2 : alpha < 2) :
    0 < energyNearExponent alpha ∧ alpha / 2 < energyNearExponent alpha ∧
      energyNearExponent alpha < alpha ∧ energyNearExponent alpha < 1 := by
  have hden : 0 < alpha + 2 := by linarith
  dsimp only [energyNearExponent]
  refine ⟨div_pos (by linarith) hden, ?_, ?_, ?_⟩
  · apply (lt_div_iff₀ hden).2
    nlinarith [mul_pos ha (sub_pos.mpr ha2)]
  · apply (div_lt_iff₀ hden).2
    nlinarith [sq_pos_of_pos ha]
  · apply (div_lt_iff₀ hden).2
    linarith

private theorem gradient_power_half_step {B : ℝ} (hB : 0 < B) (p : ℝ) :
    B ^ (p - 1) * Real.sqrt B = B ^ (p - 1 / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hB]
  congr 1
  ring

theorem extendedRieszSpatialGradient_energy_bound {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖extendedRieszSpatialGradient N alpha x y‖ ≤ rieszGradientEnvelope N alpha x y := by
  have hB : 0 < ‖x‖ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  have hx : ‖x‖ ≤ Real.sqrt (‖x‖ ^ 2 + y ^ 2) :=
    (Real.le_sqrt (norm_nonneg x) hB.le).2 (by nlinarith [sq_nonneg y])
  have hc : 0 ≤ rieszConstant N alpha * ((N : ℝ) - alpha) :=
    mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  rw [extendedRieszSpatialGradient_norm ha haN x hy]
  calc
    _ ≤ rieszConstant N alpha * ((N : ℝ) - alpha) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) *
          Real.sqrt (‖x‖ ^ 2 + y ^ 2) :=
      mul_le_mul_of_nonneg_left hx (mul_nonneg hc (Real.rpow_nonneg hB.le _))
    _ = rieszGradientEnvelope N alpha x y := by
      rw [mul_assoc, gradient_power_half_step hB]
      unfold rieszGradientEnvelope
      congr 2
      ring

theorem extendedRieszHeightDerivative_energy_bound {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖extendedRieszHeightDerivative N alpha x y‖ ≤ rieszGradientEnvelope N alpha x y := by
  have hB : 0 < ‖x‖ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  have hyB : y ≤ Real.sqrt (‖x‖ ^ 2 + y ^ 2) :=
    (Real.le_sqrt hy.le hB.le).2 (by nlinarith [sq_nonneg ‖x‖])
  have hc : 0 ≤ rieszConstant N alpha * ((N : ℝ) - alpha) :=
    mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  rw [extendedRieszHeightDerivative_norm ha haN x hy]
  calc
    _ = rieszConstant N alpha * ((N : ℝ) - alpha) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) * y := by ring
    _ ≤ rieszConstant N alpha * ((N : ℝ) - alpha) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) *
          Real.sqrt (‖x‖ ^ 2 + y ^ 2) :=
      mul_le_mul_of_nonneg_left hyB (mul_nonneg hc (Real.rpow_nonneg hB.le _))
    _ = rieszGradientEnvelope N alpha x y := by
      rw [mul_assoc, gradient_power_half_step hB]
      unfold rieszGradientEnvelope
      congr 2
      ring

/-- Actual positive-height Poisson factor, with its proved nonzero coefficient. -/
theorem energyPower_poisson_factorization (N : ℕ) {nu : ℝ} (hnu1 : nu < 1)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    (‖x‖ ^ 2 + y ^ 2) ^ ((nu - (N : ℝ) - 1) / 2) =
      y ^ (nu - 1) / poissonConstant N ((1 - nu) / 2) *
        poissonKernel N ((1 - nu) / 2) x y := by
  have hc : poissonConstant N ((1 - nu) / 2) ≠ 0 :=
    (poissonConstant_pos (N := N) (by linarith : 0 < (1 - nu) / 2)).ne'
  have he : -((N : ℝ) + 2 * ((1 - nu) / 2)) / 2 =
      (nu - (N : ℝ) - 1) / 2 := by ring
  have hpy : y ^ (nu - 1) * y ^ (2 * ((1 - nu) / 2)) = 1 := by
    rw [← Real.rpow_add hy, show nu - 1 + 2 * ((1 - nu) / 2) = 0 by ring,
      Real.rpow_zero]
  unfold poissonKernel
  rw [he]
  calc
    _ = (y ^ (nu - 1) * y ^ (2 * ((1 - nu) / 2))) *
        (poissonConstant N ((1 - nu) / 2) / poissonConstant N ((1 - nu) / 2)) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((nu - (N : ℝ) - 1) / 2) := by
      rw [hpy, div_self hc]
      ring
    _ = _ := by
      simp only [div_eq_mul_inv]
      ring

theorem energyKernelPoissonCoefficient_pos {N : ℕ} {alpha nu : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hnu1 : nu < 1) :
    0 < energyKernelPoissonCoefficient N alpha nu := by
  unfold energyKernelPoissonCoefficient
  exact div_pos (mul_pos (mul_pos (rieszConstant_pos ha haN) (sub_pos.mpr haN))
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _))
    (poissonConstant_pos (N := N) (by linarith : 0 < (1 - nu) / 2))

/-- The auxiliary order is later discharged by energyNearExponent_bounds. -/
theorem rieszGradientEnvelope_poisson_bound {N : ℕ} {alpha nu : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hnu : nu ≤ alpha) (hnu1 : nu < 1)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    rieszGradientEnvelope N alpha x y ≤ rieszConstant N alpha * ((N : ℝ) - alpha) +
      energyKernelPoissonCoefficient N alpha nu * y ^ (nu - 1) *
        poissonKernel N ((1 - nu) / 2) x y := by
  let B : ℝ := ‖x‖ ^ 2 + y ^ 2
  have hB : 0 < B := by dsimp [B]; nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  have hdelta : 0 ≤ (alpha - nu) / 2 := by linarith
  have hpow : B ^ ((alpha - (N : ℝ) - 1) / 2) ≤
      1 + 2 ^ ((alpha - nu) / 2) * B ^ ((nu - (N : ℝ) - 1) / 2) := by
    by_cases hb : B ≤ 2
    · have he : B ^ ((alpha - (N : ℝ) - 1) / 2) =
          B ^ ((alpha - nu) / 2) * B ^ ((nu - (N : ℝ) - 1) / 2) := by
        rw [← Real.rpow_add hB]
        congr 1
        ring
      rw [he]
      exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hB.le hb hdelta)
        (Real.rpow_nonneg hB.le _)).trans (by linarith)
    · have hb1 : 1 ≤ B := by linarith
      have hsmall : B ^ ((alpha - (N : ℝ) - 1) / 2) ≤ 1 := by
        simpa only [Real.rpow_zero] using
          Real.rpow_le_rpow_of_exponent_le hb1
            (show (alpha - (N : ℝ) - 1) / 2 ≤ 0 by linarith)
      have hpos : 0 ≤ 2 ^ ((alpha - nu) / 2) * B ^ ((nu - (N : ℝ) - 1) / 2) :=
        mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hB.le _)
      linarith
  have hc : 0 ≤ rieszConstant N alpha * ((N : ℝ) - alpha) :=
    mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  change rieszConstant N alpha * ((N : ℝ) - alpha) * B ^ ((alpha - (N : ℝ) - 1) / 2) ≤ _
  calc
    _ ≤ rieszConstant N alpha * ((N : ℝ) - alpha) *
        (1 + 2 ^ ((alpha - nu) / 2) * B ^ ((nu - (N : ℝ) - 1) / 2)) :=
      mul_le_mul_of_nonneg_left hpow hc
    _ = _ := by
      dsimp only [B]
      rw [energyPower_poisson_factorization N hnu1 x hy]
      simp only [energyKernelPoissonCoefficient, div_eq_mul_inv]
      ring

/-- Both near-boundary square weights have actual finite improper integrals. -/
theorem energyNear_square_weights_integrable {alpha : ℝ} (ha : 0 < alpha) (ha2 : alpha < 2) :
    IntegrableOn (fun y : ℝ => y ^ (1 - alpha) *
      (1 + y ^ (energyNearExponent alpha - 1)) ^ 2) (Ioc 0 1) ∧
    IntegrableOn (fun y : ℝ => y ^ (1 - alpha) * (y ^ (alpha - 1)) ^ 2) (Ioc 0 1) := by
  have hnu := (energyNearExponent_bounds ha ha2).2.1
  have h1 : IntegrableOn (fun y : ℝ => y ^ (1 - alpha)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1
  have h2 : IntegrableOn (fun y : ℝ => y ^ (energyNearExponent alpha - alpha)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1
  have h3 : IntegrableOn (fun y : ℝ => y ^ (2 * energyNearExponent alpha - alpha - 1)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1
  constructor
  · apply (h1.add ((h2.const_mul 2).add h3)).congr_fun _ measurableSet_Ioc
    intro y hy
    change y ^ (1 - alpha) + (2 * y ^ (energyNearExponent alpha - alpha) +
      y ^ (2 * energyNearExponent alpha - alpha - 1)) =
        y ^ (1 - alpha) * (1 + y ^ (energyNearExponent alpha - 1)) ^ 2
    have hypos : 0 < y := (mem_Ioc.mp hy).1
    have hp1 : y ^ (1 - alpha) * y ^ (energyNearExponent alpha - 1) =
        y ^ (energyNearExponent alpha - alpha) := by
      rw [← Real.rpow_add hypos]
      congr 1
      ring
    have hp2 : y ^ (1 - alpha) * (y ^ (energyNearExponent alpha - 1)) ^ 2 =
        y ^ (2 * energyNearExponent alpha - alpha - 1) := by
      rw [pow_two, ← mul_assoc, ← Real.rpow_add hypos, ← Real.rpow_add hypos]
      congr 1
      ring
    calc
      _ = y ^ (1 - alpha) + (2 * (y ^ (1 - alpha) *
          y ^ (energyNearExponent alpha - 1)) + y ^ (1 - alpha) *
          (y ^ (energyNearExponent alpha - 1)) ^ 2) := by rw [hp1, hp2]
      _ = _ := by ring
  · have h : IntegrableOn (fun y : ℝ => y ^ (alpha - 1)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1
    apply h.congr_fun _ measurableSet_Ioc
    intro y hy
    change y ^ (alpha - 1) = y ^ (1 - alpha) * (y ^ (alpha - 1)) ^ 2
    have hypos : 0 < y := (mem_Ioc.mp hy).1
    rw [pow_two, ← mul_assoc, ← Real.rpow_add hypos, ← Real.rpow_add hypos]
    congr 1
    ring

theorem energyFar_height_weight_integrable {N : ℕ} {alpha : ℝ}
    (haN : alpha < (N : ℝ)) :
    IntegrableOn (fun y : ℝ => y ^ (alpha - (N : ℝ) - 1)) (Ioi 1) :=
  integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one

end TfcTf000.P2Fractional
end S03

section S04
/-!
# Genuine spatial derivatives and Laplacian of the original extension

F044 / TF006. Actual positive-height kernel bounds pay every Bochner
integrability and differentiation premise for signed L1 densities. The
literal fderiv is differentiated again; finite Hessian rows pay both
continuous-linear-map evaluation and finite orthonormal trace exchange.
No differentiability or PDE of the convolution is an input.
-/

open MeasureTheory Set Filter InnerProductSpace Laplacian
open scoped Topology RealInnerProductSpace

namespace TfcTf000.P2Fractional

/-- The same real operator enorm and its existing bounded-convergence topology.
Only its missing continuity instance is exposed before the Hessian L1 header;
no new norm, spatial topology, scalar action or integrability premise is chosen. -/
local instance (N : ℕ) : ContinuousENorm (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) := by
  letI : NormedAddCommGroup (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : TopologicalSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    (inferInstance : PseudoMetricSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ))).toUniformSpace.toTopologicalSpace
  infer_instance

private theorem density_smul_row_integrable {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) {g : Space N → F} (hg : Continuous g)
    {C : ℝ} (hC : ∀ z, ‖g z‖ ≤ C) (x : Space N) :
    Integrable (fun z => rho z • g (x - z)) (lebesgue N) := by
  have hshift : Continuous (fun z : Space N => x - z) := continuous_const.sub continuous_id
  have hm : AEStronglyMeasurable (fun z : Space N => rho z • g (x - z)) (lebesgue N) :=
    hrho.aestronglyMeasurable.smul (hg.comp hshift).aestronglyMeasurable
  apply (hrho.norm.const_mul C).mono' hm
  apply Eventually.of_forall
  intro z
  change ‖rho z • g (x - z)‖ ≤ C * ‖rho z‖
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (hC (x - z)) (norm_nonneg _)).trans_eq (mul_comm _ _)

/-- Used twice below, always with the actual paid fundamental-kernel derivatives. -/
private theorem density_convolution_hasFDerivAt {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) {g : Space N → F}
    {g' : Space N → (Space N →L[ℝ] F)} (hg : Continuous g) (hg' : Continuous g')
    (hd : ∀ z, HasFDerivAt g (g' z) z) {C D : ℝ}
    (hC : ∀ z, ‖g z‖ ≤ C) (hD : ∀ z, ‖g' z‖ ≤ D) (x : Space N) :
    HasFDerivAt (fun x : Space N => ∫ z, rho z • g (x - z) ∂lebesgue N)
      (∫ z, rho z • g' (x - z) ∂lebesgue N) x := by
  let A : Space N → Space N → F := fun x z => rho z • g (x - z)
  let A' : Space N → Space N → (Space N →L[ℝ] F) := fun x z => rho z • g' (x - z)
  have hm : ∀ᶠ x : Space N in 𝓝 x, AEStronglyMeasurable (A x) (lebesgue N) :=
    Eventually.of_forall fun x => (density_smul_row_integrable hrho hg hC x).aestronglyMeasurable
  have hI : Integrable (A x) (lebesgue N) := density_smul_row_integrable hrho hg hC x
  have hDmeas : AEStronglyMeasurable (A' x) (lebesgue N) :=
    (density_smul_row_integrable hrho hg' hD x).aestronglyMeasurable
  have hbound : ∀ᵐ z ∂lebesgue N, ∀ w ∈ (univ : Set (Space N)),
      ‖A' w z‖ ≤ D * ‖rho z‖ := by
    apply Eventually.of_forall
    intro z w hw
    change ‖rho z • g' (w - z)‖ ≤ D * ‖rho z‖
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (hD (w - z)) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hdiff : ∀ᵐ z ∂lebesgue N, ∀ w ∈ (univ : Set (Space N)),
      HasFDerivAt (fun v : Space N => A v z) (A' w z) w := by
    apply Eventually.of_forall
    intro z w hw
    apply HasFDerivAt.of_isLittleOTVS
    have hshift : Tendsto (fun v : Space N => v - z) (𝓝 w) (𝓝 (w - z)) :=
      (continuous_id.sub continuous_const).tendsto w
    have hrem := (hd (w - z)).isLittleOTVS.comp_tendsto hshift
    have hrem' : (fun v : Space N =>
        g (v - z) - g (w - z) - g' (w - z) (v - w)) =o[ℝ; 𝓝 w]
          (fun v : Space N => v - w) := by
      refine hrem.congr (fun v => ?_) (fun v => ?_)
      · dsimp only [Function.comp_def]
        rw [show (v - z) - (w - z) = v - w by abel]
      · dsimp only [Function.comp_def]
        abel
    have hmap := (rho z • ContinuousLinearMap.id ℝ F).isBigOTVS_comp
      (f := fun v : Space N => g (v - z) - g (w - z) - g' (w - z) (v - w)) (l := 𝓝 w)
    exact (hmap.trans_isLittleOTVS hrem').congr_left fun v => by
      simp only [Function.comp_def, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply, smul_sub, A, A']
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := A) (F' := A')
    (μ := lebesgue N) (x₀ := x) (s := univ)
    (bound := fun z => D * ‖rho z‖) (by simp) hm hI hDmeas hbound (hrho.norm.const_mul D) hdiff

theorem extendedRieszSpatialGradient_row_integrable {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => rho z • extendedRieszSpatialGradient N alpha (x - z) y)
      (lebesgue N) :=
  density_smul_row_integrable hrho (extendedRieszSpatialGradient_continuous N alpha hy)
    (fun z => extendedRieszSpatialGradient_uniform_norm_bound ha haN z hy) x

theorem extendedRieszSpatialHessian_row_integrable {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => rho z • extendedRieszSpatialHessian N alpha (x - z) y)
      (lebesgue N) := by
  letI : NormedAddCommGroup (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : TopologicalSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    (inferInstance : PseudoMetricSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ))).toUniformSpace.toTopologicalSpace
  exact density_smul_row_integrable (F := Space N →L[ℝ] (Space N →L[ℝ] ℝ))
    (g := fun z : Space N => extendedRieszSpatialHessian N alpha z y)
    hrho (extendedRieszSpatialHessian_continuous N alpha hy)
    (fun z => extendedRieszSpatialHessian_uniform_norm_bound ha haN z hy) x

/-- First Frechet derivative of the actual original Riesz convolution. -/
theorem rieszExtension_hasFDerivAt_spatial {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    HasFDerivAt (fun w : Space N => rieszExtension alpha rho w y)
      (∫ z, rho z • extendedRieszSpatialGradient N alpha (x - z) y ∂lebesgue N) x := by
  have hg : Continuous (fun w : Space N => extendedRieszKernel N alpha w y) := by
    apply continuous_iff_continuousAt.mpr
    intro w
    exact (extendedRieszKernel_hasFDerivAt_spatial N alpha w hy).continuousAt
  have hC : ∀ z : Space N, ‖extendedRieszKernel N alpha z y‖ ≤
      rieszConstant N alpha * (y ^ 2) ^ ((alpha - (N : ℝ)) / 2) := by
    intro z
    rw [Real.norm_of_nonneg (extendedRieszKernel_pos ha haN z hy).le]
    exact extendedRieszKernel_uniform_bound ha haN z hy
  have h := density_convolution_hasFDerivAt hrho hg
    (extendedRieszSpatialGradient_continuous N alpha hy)
    (fun z => extendedRieszKernel_hasFDerivAt_spatial N alpha z hy) hC
    (fun z => extendedRieszSpatialGradient_uniform_norm_bound ha haN z hy) x
  have he : (fun w : Space N => ∫ z, rho z • extendedRieszKernel N alpha (w - z) y ∂lebesgue N) =
      fun w : Space N => rieszExtension alpha rho w y := by
    funext w
    unfold rieszExtension
    simp only [smul_eq_mul, mul_comm]
  rwa [he] at h

theorem rieszExtension_fderiv_spatial {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    fderiv ℝ (fun w : Space N => rieszExtension alpha rho w y) x =
      ∫ z, rho z • extendedRieszSpatialGradient N alpha (x - z) y ∂lebesgue N :=
  (rieszExtension_hasFDerivAt_spatial ha haN hrho x hy).fderiv

/-- Actual second Frechet derivative, after first derivative identification. -/
theorem rieszExtension_fderiv_hasFDerivAt_spatial {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    HasFDerivAt (fderiv ℝ (fun w : Space N => rieszExtension alpha rho w y))
      (∫ z, rho z • extendedRieszSpatialHessian N alpha (x - z) y ∂lebesgue N) x := by
  letI : NormedAddCommGroup (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : TopologicalSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    (inferInstance : PseudoMetricSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ))).toUniformSpace.toTopologicalSpace
  have h := density_convolution_hasFDerivAt (F := Space N →L[ℝ] ℝ) hrho
    (extendedRieszSpatialGradient_continuous N alpha hy)
    (extendedRieszSpatialHessian_continuous N alpha hy)
    (fun z => extendedRieszSpatialGradient_hasFDerivAt N alpha z hy)
    (fun z => extendedRieszSpatialGradient_uniform_norm_bound ha haN z hy)
    (fun z => extendedRieszSpatialHessian_uniform_norm_bound ha haN z hy) x
  apply h.congr_of_eventuallyEq
  exact Eventually.of_forall fun w => rieszExtension_fderiv_spatial ha haN hrho w hy

private theorem spatialHessian_trace (N : ℕ) (alpha : ℝ)
    (x : Space N) {y : ℝ} (hy : 0 < y)
    (b : OrthonormalBasis (Fin N) ℝ (Space N)) :
    (∑ i : Fin N, extendedRieszSpatialHessian N alpha x y (b i) (b i)) =
      Δ (fun w : Space N => extendedRieszKernel N alpha w y) x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_apply, (extendedRieszKernel_fderiv_hasFDerivAt N alpha x hy).fderiv,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Genuine finite Laplacian row and legitimate Hessian trace exchange. -/
theorem rieszExtension_laplacian_spatial {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => Δ (fun w : Space N => extendedRieszKernel N alpha w y) (x - z) * rho z)
      (lebesgue N) ∧
    Δ (fun w : Space N => rieszExtension alpha rho w y) x =
      ∫ z, Δ (fun w : Space N => extendedRieszKernel N alpha w y) (x - z) * rho z ∂lebesgue N := by
  classical
  letI : NormedAddCommGroup (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : TopologicalSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    (inferInstance : PseudoMetricSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ))).toUniformSpace.toTopologicalSpace
  let b : OrthonormalBasis (Fin N) ℝ (Space N) := EuclideanSpace.basisFun (Fin N) ℝ
  let H : Space N → (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    fun z => rho z • extendedRieszSpatialHessian N alpha (x - z) y
  have hint : Integrable H (lebesgue N) := extendedRieszSpatialHessian_row_integrable ha haN hrho x hy
  have hint1 : ∀ i : Fin N, Integrable (fun z => H z (b i)) (lebesgue N) := fun i =>
    (ContinuousLinearMap.apply ℝ (Space N →L[ℝ] ℝ) (b i)).integrable_comp hint
  have hint2 : ∀ i : Fin N, Integrable (fun z => H z (b i) (b i)) (lebesgue N) := fun i =>
    (ContinuousLinearMap.apply ℝ ℝ (b i)).integrable_comp (hint1 i)
  have htrace : ∀ z : Space N, (∑ i : Fin N, H z (b i) (b i)) =
      Δ (fun w : Space N => extendedRieszKernel N alpha w y) (x - z) * rho z := by
    intro z
    simp only [H, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, spatialHessian_trace N alpha (x - z) hy b]
    ring
  have hI : Integrable (fun z => ∑ i : Fin N, H z (b i) (b i)) (lebesgue N) :=
    integrable_finsetSum Finset.univ (fun i _ => hint2 i)
  refine ⟨hI.congr (Eventually.of_forall htrace), ?_⟩
  have hsecond := rieszExtension_fderiv_hasFDerivAt_spatial ha haN hrho x hy
  have happly : ∀ i : Fin N, (∫ z, H z ∂lebesgue N) (b i) (b i) =
      ∫ z, H z (b i) (b i) ∂lebesgue N := by
    intro i
    rw [ContinuousLinearMap.integral_apply hint (b i),
      ContinuousLinearMap.integral_apply (hint1 i) (b i)]
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_apply, hsecond.fderiv, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change (∑ i : Fin N, (∫ z, H z ∂lebesgue N) (b i) (b i)) = _
  simp only [happly]
  rw [← integral_finsetSum Finset.univ (fun i _ => hint2 i)]
  exact integral_congr_ae (Eventually.of_forall htrace)

end TfcTf000.P2Fractional
end S04

section S05
/-!
# The actual DYY clipped-mass height inverse

The first part of DYY Lemma 2.1, specialized to continuous probability
densities with their maximum at zero.  The clipping integral and inverse
are actual functions.  This file supplies neither the layer reconstruction
nor a convexity or uniqueness assumption.
-/

open MeasureTheory Set
open scoped Topology

namespace TfcTf000.P2Mass

def clippedDensity {N : ℕ} (sigma : Profile N) (h : ℝ) : Profile N :=
  fun x => min (sigma x) h

def heightMass {N : ℕ} (sigma : Profile N) (h : ℝ) : ℝ :=
  ∫ x, clippedDensity sigma h x ∂lebesgue N

/-- The inverse is chosen only on the actual physical height interval. -/
def height {N : ℕ} (sigma : Profile N) (s : ℝ) : ℝ :=
  Function.invFunOn (heightMass sigma) (Icc 0 (sigma 0)) s

theorem norm_min_le {a h : ℝ} (hh : 0 ≤ h) : ‖min a h‖ ≤ ‖a‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases hah : a ≤ h
  · rw [min_eq_left hah]
  · have hha : h ≤ a := le_of_lt (lt_of_not_ge hah)
    rw [min_eq_right hha, abs_of_nonneg hh, abs_of_nonneg (hh.trans hha)]
    exact hha

theorem clippedDensity_measurable {N : ℕ} {sigma : Profile N}
    (hsigma : AEStronglyMeasurable sigma (lebesgue N)) (h : ℝ) :
    AEStronglyMeasurable (clippedDensity sigma h) (lebesgue N) :=
  (continuous_id.min continuous_const).comp_aestronglyMeasurable hsigma

theorem clippedDensity_integrable {N : ℕ} {sigma : Profile N}
    (hsigma : Integrable sigma (lebesgue N)) {h : ℝ} (hh : 0 ≤ h) :
    Integrable (clippedDensity sigma h) (lebesgue N) :=
  hsigma.mono (clippedDensity_measurable hsigma.1 h)
    (Filter.Eventually.of_forall (fun _ => norm_min_le hh))

theorem heightMass_continuousOn {N : ℕ} {sigma : Profile N}
    (hsigma : Integrable sigma (lebesgue N)) :
    ContinuousOn (heightMass sigma) (Ici 0) := by
  unfold heightMass
  apply continuousOn_of_dominated
    (bound := fun x => ‖sigma x‖)
  · intro h _
    exact clippedDensity_measurable hsigma.1 h
  · intro h hh
    exact Filter.Eventually.of_forall (fun _ => norm_min_le hh)
  · exact hsigma.norm
  · exact Filter.Eventually.of_forall (fun x =>
      (continuous_const.min continuous_id).continuousOn)

theorem heightMass_zero {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) : heightMass sigma 0 = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [hsigma.1] with x hx
  exact min_eq_right hx

theorem heightMass_at_upper_bound {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) {M : ℝ}
    (hM : ∀ᵐ x ∂lebesgue params.N, sigma x ≤ M) : heightMass sigma M = 1 := by
  calc
    heightMass sigma M = ∫ x, sigma x ∂lebesgue params.N := by
      apply integral_congr_ae
      filter_upwards [hM] with x hx
      exact min_eq_left hx
    _ = 1 := hsigma.2.2.1

theorem heightMass_monoOn {N : ℕ} {sigma : Profile N}
    (hsigma : Integrable sigma (lebesgue N)) : MonotoneOn (heightMass sigma) (Ici 0) := by
  intro a ha b hb hab
  apply integral_mono (clippedDensity_integrable hsigma ha) (clippedDensity_integrable hsigma hb)
  intro x
  exact min_le_min_left (sigma x) hab

theorem heightMass_nonnegative {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) {h : ℝ} (hh : 0 ≤ h) : 0 ≤ heightMass sigma h := by
  apply integral_nonneg_of_ae
  filter_upwards [hsigma.1] with x hx
  exact le_min hx hh

theorem heightMass_le_one {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) {h : ℝ} (hh : 0 ≤ h) : heightMass sigma h ≤ 1 := by
  rw [← hsigma.2.2.1]
  apply integral_mono (clippedDensity_integrable hsigma.2.1 hh) hsigma.2.1
  intro x
  exact min_le_left _ _

/-- Strict increase follows from an actual positive clipping difference on
an open neighborhood of zero, using continuity and positive Lebesgue measure. -/
theorem heightMass_strictMonoOn {N : ℕ} {sigma : Profile N}
    (hsigma : Integrable sigma (lebesgue N)) (hcont : Continuous sigma) :
    StrictMonoOn (heightMass sigma) (Icc 0 (sigma 0)) := by
  letI : (lebesgue N).IsOpenPosMeasure := by unfold lebesgue; infer_instance
  intro a ha b hb hab
  have hint := (clippedDensity_integrable hsigma hb.1).sub (clippedDensity_integrable hsigma ha.1)
  have hdiffcont : Continuous (fun x => min (sigma x) b - min (sigma x) a) :=
    (hcont.min continuous_const).sub (hcont.min continuous_const)
  have hdiffnn : 0 ≤ (fun x => min (sigma x) b - min (sigma x) a) := by
    intro x
    exact sub_nonneg.mpr (min_le_min_left (sigma x) hab.le)
  have hdiff0 : min (sigma 0) b - min (sigma 0) a ≠ 0 := by
    rw [min_eq_right hb.2, min_eq_right ha.2]
    exact (sub_pos.mpr hab).ne'
  have hpos := integral_pos_of_integrable_nonneg_nonzero hdiffcont hint hdiffnn hdiff0
  change 0 < ∫ x, clippedDensity sigma b x - clippedDensity sigma a x ∂lebesgue N at hpos
  rw [integral_sub (clippedDensity_integrable hsigma hb.1)
    (clippedDensity_integrable hsigma ha.1)] at hpos
  exact sub_pos.mp hpos

theorem heightMass_surjOn {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) :
    SurjOn (heightMass sigma) (Icc 0 (sigma 0)) (Icc 0 1) := by
  have hc : ContinuousOn (heightMass sigma) (Icc 0 (sigma 0)) :=
    (heightMass_continuousOn hsigma.2.1).mono (fun _ hx => hx.1)
  have hiv := intermediate_value_Icc hzero hc
  rw [heightMass_zero hsigma, heightMass_at_upper_bound hsigma
    (Filter.Eventually.of_forall hmax)] at hiv
  exact hiv

theorem height_mem {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) {s : ℝ} (hs : s ∈ Icc 0 1) :
    height sigma s ∈ Icc 0 (sigma 0) :=
  Function.invFunOn_mem (heightMass_surjOn hsigma hcont hzero hmax hs)

theorem heightMass_height {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) {s : ℝ} (hs : s ∈ Icc 0 1) :
    heightMass sigma (height sigma s) = s :=
  Function.invFunOn_eq (heightMass_surjOn hsigma hcont hzero hmax hs)

theorem height_heightMass {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    {h : ℝ} (hh : h ∈ Icc 0 (sigma 0)) : height sigma (heightMass sigma h) = h :=
  (heightMass_strictMonoOn hsigma.2.1 hcont).injOn.leftInvOn_invFunOn hh

theorem height_strictMonoOn {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) :
    StrictMonoOn (height sigma) (Icc 0 1) := by
  intro s hs t ht hst
  by_contra! hrev
  have h := (heightMass_strictMonoOn hsigma.2.1 hcont).monotoneOn
    (height_mem hsigma hcont hzero hmax ht) (height_mem hsigma hcont hzero hmax hs) hrev
  rw [heightMass_height hsigma hcont hzero hmax ht,
    heightMass_height hsigma hcont hzero hmax hs] at h
  exact (not_le_of_gt hst) h

end TfcTf000.P2Mass
end S05
