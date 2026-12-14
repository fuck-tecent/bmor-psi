import Conjectures.Tfc.Tf028.AlphaZeroInteractionBounds
import Conjectures.Tfc.Tf028.AlphaZeroYoung
import Conjectures.Tfc.Tf028.NearNewtonParameters
import Conjectures.Tfc.Tf028.NearNewtonRieszMap
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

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

noncomputable section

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
      _ ≤ B * ‖z‖ ^ (t - (N : ℝ)) + B * (‖z‖ ^ (t - (N : ℝ)) * |Real.log ‖z‖|) := by
        exact add_le_add (mul_le_mul_of_nonneg_right hc1 (Real.rpow_nonneg hr.le _))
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
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# The actual mixed quantitative Young bound for finite density moments

F043 / TF008, all-ground-state-compactness Section 2, mixed form of (2.4).
The complete already proved finite-three-product Holder bridge is reused
transparently because its prior declaration is private; no new mathematical
credit is attached to that unchanged helper or the Haar shear facts. The
delta permits two different arbitrary real densities and retains all three
unnormalized moments, including zero. Frozen YoungEnergy pays qualitative
product integrability. No HLS, kernel symmetry or sign input is added.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace TfcTf000.NearNewtonYoung

open TfcTf000.AlphaZero

private theorem integral_weighted_product_three {X : Type*} [MeasurableSpace X]
    {mu : Measure X} {F G H : X → ℝ} {a b c : ℝ}
    (hF : Integrable F mu) (hG : Integrable G mu) (hH : Integrable H mu)
    (hFn : ∀ x, 0 ≤ F x) (hGn : ∀ x, 0 ≤ G x) (hHn : ∀ x, 0 ≤ H x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1) :
    (∫ x, F x ^ a * G x ^ b * H x ^ c ∂mu) ≤
      (∫ x, F x ∂mu) ^ a * (∫ x, G x ∂mu) ^ b * (∫ x, H x ∂mu) ^ c := by
  let v : Fin 3 → X → ℝ≥0∞ :=
    ![fun x => ENNReal.ofReal (F x), fun x => ENNReal.ofReal (G x), fun x => ENNReal.ofReal (H x)]
  let w : Fin 3 → ℝ := ![a, b, c]
  have hv : ∀ i ∈ (Finset.univ : Finset (Fin 3)), AEMeasurable (v i) mu := by
    intro i hi
    fin_cases i
    · exact hF.aemeasurable.ennreal_ofReal
    · exact hG.aemeasurable.ennreal_ofReal
    · exact hH.aemeasurable.ennreal_ofReal
  have hw : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
    simpa [Fin.sum_univ_three, w] using hsum
  have hwn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
    intro i hi
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have h := ENNReal.lintegral_prod_norm_pow_le (Finset.univ : Finset (Fin 3)) hv hw hwn
  simp only [Fin.prod_univ_three, v, w, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at h
  have hFn' : 0 ≤ᵐ[mu] F := Filter.Eventually.of_forall hFn
  have hGn' : 0 ≤ᵐ[mu] G := Filter.Eventually.of_forall hGn
  have hHn' : 0 ≤ᵐ[mu] H := Filter.Eventually.of_forall hHn
  have hFt : (∫⁻ x, ENNReal.ofReal (F x) ∂mu) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hF.aestronglyMeasurable hFn').2 hF
  have hGt : (∫⁻ x, ENNReal.ofReal (G x) ∂mu) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hG.aestronglyMeasurable hGn').2 hG
  have hHt : (∫⁻ x, ENNReal.ofReal (H x) ∂mu) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hH.aestronglyMeasurable hHn').2 hH
  have htop := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ha hFt)
      (ENNReal.rpow_ne_top_of_nonneg hb hGt)) (ENNReal.rpow_ne_top_of_nonneg hc hHt)
  have hreal := ENNReal.toReal_mono htop h
  have hm : AEStronglyMeasurable (fun x => F x ^ a * G x ^ b * H x ^ c) mu :=
    (((hF.aemeasurable.pow_const a).mul (hG.aemeasurable.pow_const b)).mul
      (hH.aemeasurable.pow_const c)).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[mu] (fun x => F x ^ a * G x ^ b * H x ^ c) :=
    Filter.Eventually.of_forall fun x =>
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (hFn x) a) (Real.rpow_nonneg (hGn x) b))
        (Real.rpow_nonneg (hHn x) c)
  have hprod : (∫⁻ x, ENNReal.ofReal (F x ^ a * G x ^ b * H x ^ c) ∂mu) =
      ∫⁻ x, ENNReal.ofReal (F x) ^ a * ENNReal.ofReal (G x) ^ b * ENNReal.ofReal (H x) ^ c ∂mu := by
    apply lintegral_congr
    intro x
    rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (hFn x) a) (Real.rpow_nonneg (hGn x) b)),
      ENNReal.ofReal_mul (Real.rpow_nonneg (hFn x) a),
      ENNReal.ofReal_rpow_of_nonneg (hFn x) ha,
      ENNReal.ofReal_rpow_of_nonneg (hGn x) hb,
      ENNReal.ofReal_rpow_of_nonneg (hHn x) hc]
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm, hprod]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ← integral_eq_lintegral_of_nonneg_ae hFn' hF.aestronglyMeasurable,
    ← integral_eq_lintegral_of_nonneg_ae hGn' hG.aestronglyMeasurable,
    ← integral_eq_lintegral_of_nonneg_ae hHn' hH.aestronglyMeasurable] at hreal
  exact hreal

/-- Exact mixed Young bound with both independent finite density moments. -/
theorem mixed_pair_norm_integral_bound {N : ℕ} {f g K : Profile N} {r t : ℝ}
    (hr : 0 < r) (ht : 1 < t) (hbalance : 2 / r + 1 / t = 2)
    (hf : MemLp f (ENNReal.ofReal r) (lebesgue N))
    (hg : MemLp g (ENNReal.ofReal r) (lebesgue N))
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N)) :
    (∫ z, ‖pairIntegrand K f g z‖ ∂((lebesgue N).prod (lebesgue N))) ≤
      (∫ x, |f x| ^ r ∂lebesgue N) ^ (1 / r) *
      (∫ x, |g x| ^ r ∂lebesgue N) ^ (1 / r) *
      (∫ x, |K x| ^ t ∂lebesgue N) ^ (1 / t) := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let a : ℝ := 1 - 1 / t
  let b : ℝ := 1 / (2 * t)
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hrel : 2 * t + r = 2 * r * t := by
    have h := hbalance
    field_simp [hr.ne', ht0.ne'] at h
    nlinarith
  have ha : 0 ≤ a := by
    have hi : 1 / t ≤ 1 := (div_le_iff₀ ht0).2 (by simpa only [one_mul] using ht.le)
    dsimp [a]
    linarith
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hsum : a + b + b = 1 := by dsimp [a, b]; field_simp [ht0.ne'] <;> ring
  have hexp : r * a + r * b = 1 := by
    dsimp [a, b]
    field_simp [ht0.ne'] <;> nlinarith [hrel]
  have htexp : t * b + t * b = 1 := by
    dsimp [b]
    field_simp [ht0.ne'] <;> ring
  have hab : a + b = 1 / r := by
    dsimp [a, b]
    field_simp [hr.ne', ht0.ne'] <;> nlinarith [hrel]
  have hbb : b + b = 1 / t := by dsimp [b]; field_simp [ht0.ne'] <;> ring
  have hfI : Integrable (fun x => |f x| ^ r) (lebesgue N) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using
      hf.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top
  have hgI : Integrable (fun x => |g x| ^ r) (lebesgue N) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using
      hg.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top
  have hKI : Integrable (fun x => |K x| ^ t) (lebesgue N) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal ht0.le] using
      hK.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top
  let F : Space N × Space N → ℝ := fun z => |f z.1| ^ r * |g z.2| ^ r
  let G : Space N × Space N → ℝ := fun z => |f z.1| ^ r * |K (z.1 - z.2)| ^ t
  let H : Space N × Space N → ℝ := fun z => |g z.2| ^ r * |K (z.1 - z.2)| ^ t
  have hFI : Integrable F ((lebesgue N).prod (lebesgue N)) := hfI.mul_prod hgI
  have hGI : Integrable G ((lebesgue N).prod (lebesgue N)) := by
    dsimp only [lebesgue] at hfI hKI ⊢
    have h := (measurePreserving_prod_sub (volume : Measure (Space N)) volume).integrable_comp_of_integrable
      (hfI.mul_prod hKI.comp_neg)
    simpa only [Function.comp_def, G, neg_sub] using h
  have hHI : Integrable H ((lebesgue N).prod (lebesgue N)) := by
    dsimp only [lebesgue] at hgI hKI ⊢
    have h := (measurePreserving_sub_prod (volume : Measure (Space N)) volume).integrable_comp_of_integrable
      (hKI.mul_prod hgI)
    simpa only [Function.comp_def, H, mul_comm] using h
  have hFn : ∀ z, 0 ≤ F z := fun _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (abs_nonneg _) _)
  have hGn : ∀ z, 0 ≤ G z := fun _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (abs_nonneg _) _)
  have hHn : ∀ z, 0 ≤ H z := fun _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (abs_nonneg _) _)
  have hFint : (∫ z, F z ∂((lebesgue N).prod (lebesgue N))) =
      (∫ x, |f x| ^ r ∂lebesgue N) * (∫ x, |g x| ^ r ∂lebesgue N) :=
    integral_prod_mul (fun x : Space N => |f x| ^ r) (fun x : Space N => |g x| ^ r)
  have hGint : (∫ z, G z ∂((lebesgue N).prod (lebesgue N))) =
      (∫ x, |f x| ^ r ∂lebesgue N) * (∫ x, |K x| ^ t ∂lebesgue N) := by
    rw [integral_prod _ hGI]
    simp only [G]
    simp_rw [integral_const_mul, integral_sub_left_eq_self (fun x => |K x| ^ t) (lebesgue N)]
    rw [integral_mul_const]
  have hHint : (∫ z, H z ∂((lebesgue N).prod (lebesgue N))) =
      (∫ x, |g x| ^ r ∂lebesgue N) * (∫ x, |K x| ^ t ∂lebesgue N) := by
    rw [integral_prod_symm _ hHI]
    simp only [H]
    simp_rw [integral_const_mul, integral_sub_right_eq_self (fun x => |K x| ^ t)]
    rw [integral_mul_const]
  have hfactor : ∀ z : Space N × Space N,
      ‖pairIntegrand K f g z‖ = F z ^ a * G z ^ b * H z ^ b := by
    intro z
    symm
    dsimp only [F, G, H]
    rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _),
      Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _),
      Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)]
    simp_rw [← Real.rpow_mul (abs_nonneg (f z.1)), ← Real.rpow_mul (abs_nonneg (g z.2)),
      ← Real.rpow_mul (abs_nonneg (K (z.1 - z.2)))]
    calc
      _ = (|f z.1| ^ (r * a) * |f z.1| ^ (r * b)) *
          (|g z.2| ^ (r * a) * |g z.2| ^ (r * b)) *
          (|K (z.1 - z.2)| ^ (t * b) * |K (z.1 - z.2)| ^ (t * b)) := by
        ring
      _ = _ := by
        rw [← Real.rpow_add_of_nonneg (abs_nonneg (f z.1)) (mul_nonneg hr.le ha) (mul_nonneg hr.le hb),
          ← Real.rpow_add_of_nonneg (abs_nonneg (g z.2)) (mul_nonneg hr.le ha) (mul_nonneg hr.le hb),
          ← Real.rpow_add_of_nonneg (abs_nonneg (K (z.1 - z.2))) (mul_nonneg ht0.le hb) (mul_nonneg ht0.le hb),
          hexp, htexp, Real.rpow_one, Real.rpow_one, Real.rpow_one]
        simp only [pairIntegrand, Real.norm_eq_abs, abs_mul]
        ring
  have hfnonneg : 0 ≤ (∫ x, |f x| ^ r ∂lebesgue N) :=
    integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hgnonneg : 0 ≤ (∫ x, |g x| ^ r ∂lebesgue N) :=
    integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hKnonneg : 0 ≤ (∫ x, |K x| ^ t ∂lebesgue N) :=
    integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hgm := integral_weighted_product_three hFI hGI hHI hFn hGn hHn ha hb hb hsum
  rw [hFint, hGint, hHint] at hgm
  calc
    _ = ∫ z, F z ^ a * G z ^ b * H z ^ b ∂((lebesgue N).prod (lebesgue N)) :=
      integral_congr_ae (Filter.Eventually.of_forall hfactor)
    _ ≤ _ := hgm
    _ = ((∫ x, |f x| ^ r ∂lebesgue N) ^ a * (∫ x, |f x| ^ r ∂lebesgue N) ^ b) *
        ((∫ x, |g x| ^ r ∂lebesgue N) ^ a * (∫ x, |g x| ^ r ∂lebesgue N) ^ b) *
        ((∫ x, |K x| ^ t ∂lebesgue N) ^ b * (∫ x, |K x| ^ t ∂lebesgue N) ^ b) := by
      rw [Real.mul_rpow hfnonneg hgnonneg, Real.mul_rpow hfnonneg hKnonneg,
        Real.mul_rpow hgnonneg hKnonneg]
      ring
    _ = _ := by
      rw [← Real.rpow_add_of_nonneg hfnonneg ha hb,
        ← Real.rpow_add_of_nonneg hgnonneg ha hb,
        ← Real.rpow_add_of_nonneg hKnonneg hb hb, hab, hbb]

theorem mixed_pairEnergy_abs_bound {N : ℕ} {f g K : Profile N} {r t : ℝ}
    (hr : 0 < r) (ht : 1 < t) (hbalance : 2 / r + 1 / t = 2)
    (hf : MemLp f (ENNReal.ofReal r) (lebesgue N))
    (hg : MemLp g (ENNReal.ofReal r) (lebesgue N))
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N)) :
    |pairEnergy K f g| ≤
      (∫ x, |f x| ^ r ∂lebesgue N) ^ (1 / r) *
      (∫ x, |g x| ^ r ∂lebesgue N) ^ (1 / r) *
      (∫ x, |K x| ^ t ∂lebesgue N) ^ (1 / t) := by
  calc
    _ ≤ ∫ z, ‖pairIntegrand K f g z‖ ∂((lebesgue N).prod (lebesgue N)) := by
      simpa only [pairEnergy, Real.norm_eq_abs] using
        norm_integral_le_integral_norm (pairIntegrand K f g)
    _ ≤ _ := mixed_pair_norm_integral_bound hr ht hbalance hf hg hK

/-- The frozen mixed integrability theorem and the new exact norm bound. -/
theorem mixed_pair_data {N : ℕ} {f g K : Profile N} {r t : ℝ}
    (hr : 0 < r) (ht : 1 < t) (hbalance : 2 / r + 1 / t = 2)
    (hf : MemLp f (ENNReal.ofReal r) (lebesgue N))
    (hg : MemLp g (ENNReal.ofReal r) (lebesgue N))
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N)) :
    Integrable (pairIntegrand K f g) ((lebesgue N).prod (lebesgue N)) ∧
      |pairEnergy K f g| ≤
        (∫ x, |f x| ^ r ∂lebesgue N) ^ (1 / r) *
        (∫ x, |g x| ^ r ∂lebesgue N) ^ (1 / r) *
        (∫ x, |K x| ^ t ∂lebesgue N) ^ (1 / t) :=
  ⟨YoungEnergy.trilinear_integrable_of_one_lt_t hr ht hbalance hf hg hK,
    mixed_pairEnergy_abs_bound hr ht hbalance hf hg hK⟩

end TfcTf000.NearNewtonYoung
end
end


section

/-!
# One uniform original interaction window near the Newton parameter

F043 / TF008, all-ground-state compactness Section 2. The already checked
strict-margin Gamma parameter bound is integrated against the original
endpoint near/far kernels. Their MemLp inputs and the actual mixed Young
estimate give uniform continuity on every normalized original L2/Lq profile.
The final window depends only on N,p,q and precedes all parameter/profile
choices. No norm of an HLS operator, quotient constant, ground-state bound,
compactness or branch-entry conclusion is supplied as a premise.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TfcTf000.NearNewtonInteraction

open TfcTf000.AlphaZero TfcTf000.NearNewtonParameters

def momentNorm {N : ℕ} (r : ℝ) (f : Profile N) : ℝ :=
  (∫ x, |f x| ^ r ∂lebesgue N) ^ (1 / r)

def nearEnvelope (N : ℕ) (a b : ℝ) : Profile N :=
  rieszNearKernel N a + rieszNearKernel N b

def farEnvelope (N : ℕ) (a b : ℝ) : Profile N :=
  rieszFarKernel N a + rieszFarKernel N b

def splitPairCost {N : ℕ} (rn rf tn tf a b : ℝ) (f g : Profile N) : ℝ :=
  momentNorm rn f * momentNorm rn g * momentNorm tn (nearEnvelope N a b) +
    momentNorm rf f * momentNorm rf g * momentNorm tf (farEnvelope N a b)

theorem momentNorm_nonneg {N : ℕ} (r : ℝ) (f : Profile N) :
    0 ≤ momentNorm r f :=
  Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg (f x)) r) _

/-- The actual original domain holds between its two admitted endpoint tuples. -/
theorem nearParameters_admissible_between {N : ℕ} {p q a b alpha : ℝ}
    (hpa : (nearParameters N p q a).IsAdmissible)
    (hpb : (nearParameters N p q b).IsAdmissible)
    (ha : a ≤ alpha) (hb : alpha ≤ b) :
    (nearParameters N p q alpha).IsAdmissible := by
  have hN0 : 0 < (N : ℝ) := hpa.N_pos_real
  have ha0 : 0 < alpha := hpa.alpha_pos.trans_le ha
  have haN : alpha < (N : ℝ) := hb.trans_lt hpb.alpha_lt_N
  have hpbound : (N : ℝ) + b < p * (N : ℝ) :=
    (div_lt_iff₀ hN0).1 hpb.2.2.2.1
  have hqbound : 2 * (N : ℝ) * p < q * ((N : ℝ) + a) :=
    (div_lt_iff₀ hpa.N_add_alpha_pos).1 hpa.2.2.2.2
  have hq0 : 0 < q := hpa.q_pos
  change 1 ≤ N ∧ 0 < alpha ∧ alpha < (N : ℝ) ∧
    ((N : ℝ) + alpha) / (N : ℝ) < p ∧
    2 * (N : ℝ) * p / ((N : ℝ) + alpha) < q
  refine ⟨hpa.1, ha0, haN, ?_, ?_⟩
  · exact (div_lt_iff₀ hN0).2 (by linarith)
  · apply (div_lt_iff₀ (by linarith : 0 < (N : ℝ) + alpha)).2
    nlinarith [mul_nonneg hq0.le (sub_nonneg.mpr ha)]

/-- The unit Lr density norm is paid by the original two unit moments. -/
theorem normalized_density_momentNorm_le_one {params : Parameters}
    (hp : params.IsAdmissible) {u : Profile params.N}
    (hu : AdmissibleFunction params u) {r : ℝ} (hr : 0 < r)
    (hlo : 2 ≤ params.p * r) (hhi : params.p * r ≤ params.q)
    (hA : massL2 u = 1) (hB : localLq params.q u = 1) :
    momentNorm r (absPow params.p u) ≤ 1 := by
  have hI : (∫ x, |absPow params.p u x| ^ r ∂lebesgue params.N) =
      localLq (params.p * r) u := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change |(|u x| ^ params.p)| ^ r = |u x| ^ (params.p * r)
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (u x)) params.p),
        ← Real.rpow_mul (abs_nonneg (u x))]
  have hunit : localLq (params.p * r) u ≤ 1 :=
    normalized_power_moment_le_one hp hu hlo hhi hA hB
  unfold momentNorm
  rw [hI]
  simpa only [Real.one_rpow] using Real.rpow_le_rpow
    (localLq_nonneg (params.p * r) u) hunit (one_div_nonneg.mpr hr.le)

/-- Both endpoint envelopes are actual finite Lp functions on the full space. -/
theorem endpoint_envelopes_memLp {N : ℕ} (hN : 1 ≤ N)
    {a b tn tf : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbN : b < (N : ℝ))
    (htn : 0 < tn) (htf : 0 < tf)
    (hn : ((N : ℝ) - a) * tn < (N : ℝ))
    (hf : (N : ℝ) < ((N : ℝ) - b) * tf) :
    MemLp (nearEnvelope N a b) (ENNReal.ofReal tn) (lebesgue N) ∧
      MemLp (farEnvelope N a b) (ENNReal.ofReal tf) (lebesgue N) := by
  have haN : a < (N : ℝ) := hab.trans_lt hbN
  have hb : 0 < b := ha.trans_le hab
  have hnb : ((N : ℝ) - b) * tn < (N : ℝ) :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hab _) htn.le).trans_lt hn
  have hfa : (N : ℝ) < ((N : ℝ) - a) * tf :=
    hf.trans_le (mul_le_mul_of_nonneg_right (sub_le_sub_left hab _) htf.le)
  exact ⟨(rieszNearKernel_memLp hN ha haN htn hn).add
      (rieszNearKernel_memLp hN hb hbN htn hnb),
    (rieszFarKernel_memLp hN ha haN htf hfa).add
      (rieszFarKernel_memLp hN hb hbN htf hf)⟩

/-- A genuine mixed finite-moment estimate, with one coefficient before every
parameter/density choice and product integrability proved before integration. -/
theorem riesz_pairEnergy_parameter_lipschitz {N : ℕ} (hN : 1 ≤ N)
    {a c e b rn rf tn tf : ℝ} (ha : 0 < a) (hac : a < c)
    (hce : c ≤ e) (heb : e < b) (hbN : b < (N : ℝ))
    (hrn : 0 < rn) (htn : 1 < tn) (hbn : 2 / rn + 1 / tn = 2)
    (hn : ((N : ℝ) - a) * tn < (N : ℝ))
    (hrf : 0 < rf) (htf : 1 < tf) (hbf : 2 / rf + 1 / tf = 2)
    (hf : (N : ℝ) < ((N : ℝ) - b) * tf) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ alpha ∈ Icc c e, ∀ beta ∈ Icc c e,
      ∀ f g : Profile N,
      MemLp f (ENNReal.ofReal rn) (lebesgue N) →
      MemLp g (ENNReal.ofReal rn) (lebesgue N) →
      MemLp f (ENNReal.ofReal rf) (lebesgue N) →
      MemLp g (ENNReal.ofReal rf) (lebesgue N) →
      Integrable (pairIntegrand (rieszKernel N alpha) f g)
        ((lebesgue N).prod (lebesgue N)) ∧
      Integrable (pairIntegrand (rieszKernel N beta) f g)
        ((lebesgue N).prod (lebesgue N)) ∧
      |pairEnergy (rieszKernel N alpha) f g - pairEnergy (rieszKernel N beta) f g| ≤
        A * |alpha - beta| * splitPairCost rn rf tn tf a b f g := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  have hab : a ≤ b := ((hac.trans_le hce).trans heb).le
  obtain ⟨hnear, hfar⟩ := endpoint_envelopes_memLp hN ha hab hbN
    (zero_lt_one.trans htn) (zero_lt_one.trans htf) hn hf
  obtain ⟨A, hA, hkernel⟩ :=
    NearNewtonRieszParameter.rieszKernel_parameter_lipschitz ha hac hce heb hbN
  refine ⟨A, hA, ?_⟩
  intro alpha halpha beta hbeta f g hfn hgn hff hgf
  have hiNear : Integrable (pairIntegrand (nearEnvelope N a b) f g)
      ((lebesgue N).prod (lebesgue N)) :=
    YoungEnergy.trilinear_integrable_of_one_lt_t hrn htn hbn hfn hgn hnear
  have hiFar : Integrable (pairIntegrand (farEnvelope N a b) f g)
      ((lebesgue N).prod (lebesgue N)) :=
    YoungEnergy.trilinear_integrable_of_one_lt_t hrf htf hbf hff hgf hfar
  have hiKernel : ∀ gamma ∈ Icc c e,
      Integrable (pairIntegrand (rieszKernel N gamma) f g)
        ((lebesgue N).prod (lebesgue N)) := by
    intro gamma hgamma
    have hag : a ≤ gamma := hac.le.trans hgamma.1
    have hgb : gamma ≤ b := hgamma.2.trans heb.le
    have hg0 : 0 < gamma := ha.trans_le hag
    have hgN : gamma < (N : ℝ) := hgb.trans_lt hbN
    have hng : ((N : ℝ) - gamma) * tn < (N : ℝ) :=
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hag _)
        (zero_lt_one.trans htn).le).trans_lt hn
    have hfg : (N : ℝ) < ((N : ℝ) - gamma) * tf :=
      hf.trans_le (mul_le_mul_of_nonneg_right (sub_le_sub_left hgb _)
        (zero_lt_one.trans htf).le)
    have hiN := YoungEnergy.trilinear_integrable_of_one_lt_t hrn htn hbn hfn hgn
      (rieszNearKernel_memLp hN hg0 hgN (zero_lt_one.trans htn) hng)
    have hiF := YoungEnergy.trilinear_integrable_of_one_lt_t hrf htf hbf hff hgf
      (rieszFarKernel_memLp hN hg0 hgN (zero_lt_one.trans htf) hfg)
    apply (hiN.add hiF).congr
    exact Filter.Eventually.of_forall fun z => by
      simp only [Pi.add_apply, pairIntegrand]
      rw [congrFun (rieszKernel_eq_near_add_far N gamma) (z.1 - z.2)]
      ring
  have hiAlpha := hiKernel alpha halpha
  have hiBeta := hiKernel beta hbeta
  refine ⟨hiAlpha, hiBeta, ?_⟩
  let B : ℝ := A * |alpha - beta|
  have hB : 0 ≤ B := mul_nonneg hA (abs_nonneg _)
  have hbound : ∀ z : Space N × Space N,
      ‖pairIntegrand (rieszKernel N alpha) f g z -
          pairIntegrand (rieszKernel N beta) f g z‖ ≤
        B * (‖pairIntegrand (nearEnvelope N a b) f g z‖ +
          ‖pairIntegrand (farEnvelope N a b) f g z‖) := by
    intro z
    have henv : rieszKernel N a (z.1 - z.2) + rieszKernel N b (z.1 - z.2) ≤
        |nearEnvelope N a b (z.1 - z.2)| + |farEnvelope N a b (z.1 - z.2)| := by
      have heq : rieszKernel N a (z.1 - z.2) + rieszKernel N b (z.1 - z.2) =
          nearEnvelope N a b (z.1 - z.2) + farEnvelope N a b (z.1 - z.2) := by
        simp only [nearEnvelope, farEnvelope, Pi.add_apply]
        rw [congrFun (rieszKernel_eq_near_add_far N a) (z.1 - z.2),
          congrFun (rieszKernel_eq_near_add_far N b) (z.1 - z.2)]
        ring
      rw [heq]
      exact add_le_add (le_abs_self _) (le_abs_self _)
    have hk : |rieszKernel N alpha (z.1 - z.2) - rieszKernel N beta (z.1 - z.2)| ≤
        B * (|nearEnvelope N a b (z.1 - z.2)| + |farEnvelope N a b (z.1 - z.2)|) :=
      (hkernel alpha halpha beta hbeta (z.1 - z.2)).trans
        (mul_le_mul_of_nonneg_left henv hB)
    have heq : pairIntegrand (rieszKernel N alpha) f g z -
        pairIntegrand (rieszKernel N beta) f g z =
        f z.1 * (rieszKernel N alpha (z.1 - z.2) -
          rieszKernel N beta (z.1 - z.2)) * g z.2 := by
      simp only [pairIntegrand]
      ring
    calc
      _ = |f z.1| * |rieszKernel N alpha (z.1 - z.2) -
          rieszKernel N beta (z.1 - z.2)| * |g z.2| := by
        rw [heq, Real.norm_eq_abs, abs_mul, abs_mul]
      _ ≤ |f z.1| * (B * (|nearEnvelope N a b (z.1 - z.2)| +
          |farEnvelope N a b (z.1 - z.2)|)) * |g z.2| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (abs_nonneg _))
          (abs_nonneg _)
      _ = _ := by simp only [pairIntegrand, Real.norm_eq_abs, abs_mul]; ring
  have hYoungN := NearNewtonYoung.mixed_pair_norm_integral_bound hrn htn hbn hfn hgn hnear
  have hYoungF := NearNewtonYoung.mixed_pair_norm_integral_bound hrf htf hbf hff hgf hfar
  calc
    _ = ‖∫ z, pairIntegrand (rieszKernel N alpha) f g z -
        pairIntegrand (rieszKernel N beta) f g z
        ∂((lebesgue N).prod (lebesgue N))‖ := by
      rw [integral_sub hiAlpha hiBeta]
      rfl
    _ ≤ ∫ z, ‖pairIntegrand (rieszKernel N alpha) f g z -
        pairIntegrand (rieszKernel N beta) f g z‖
        ∂((lebesgue N).prod (lebesgue N)) := norm_integral_le_integral_norm _
    _ ≤ ∫ z, B * (‖pairIntegrand (nearEnvelope N a b) f g z‖ +
        ‖pairIntegrand (farEnvelope N a b) f g z‖)
        ∂((lebesgue N).prod (lebesgue N)) :=
      integral_mono_ae (hiAlpha.sub hiBeta).norm
        ((hiNear.norm.add hiFar.norm).const_mul B) (Filter.Eventually.of_forall hbound)
    _ = B * ((∫ z, ‖pairIntegrand (nearEnvelope N a b) f g z‖
        ∂((lebesgue N).prod (lebesgue N))) +
        (∫ z, ‖pairIntegrand (farEnvelope N a b) f g z‖
        ∂((lebesgue N).prod (lebesgue N)))) := by
      rw [integral_const_mul, integral_add hiNear.norm hiFar.norm]
    _ ≤ B * splitPairCost rn rf tn tf a b f g :=
      mul_le_mul_of_nonneg_left (add_le_add hYoungN hYoungF) hB
    _ = _ := rfl

/-- Source (2.7), uniformly over the full original normalized profile class. -/
theorem normalized_interaction_parameter_lipschitz {N : ℕ} {p q a c e b : ℝ}
    (hpa : (nearParameters N p q a).IsAdmissible)
    (hpb : (nearParameters N p q b).IsAdmissible)
    (hac : a < c) (hce : c ≤ e) (heb : e < b) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ alpha ∈ Icc c e, ∀ beta ∈ Icc c e,
      ∀ u : Profile N, AdmissibleFunction (nearParameters N p q a) u →
      massL2 u = 1 → localLq q u = 1 →
      |interaction (nearParameters N p q alpha) u -
          interaction (nearParameters N p q beta) u| ≤ L * |alpha - beta| := by
  obtain ⟨rn, rfa, tn, tfa, hn, hfa⟩ := hpa.exists_split_exponents
  obtain ⟨rnb, rf, tnb, tf, hnb, hf⟩ := hpb.exists_split_exponents
  rcases hn with ⟨hrn1, hrn2, htn, hbn, hnlo, hnhi, hnker⟩
  rcases hf with ⟨hrf1, hrf2, htf, hbf, hflo, hfhi, hfker⟩
  obtain ⟨A, hA, hpair⟩ := riesz_pairEnergy_parameter_lipschitz hpa.1
    hpa.alpha_pos hac hce heb hpb.alpha_lt_N (zero_lt_one.trans hrn1) htn hbn hnker
    (zero_lt_one.trans hrf1) htf hbf hfker
  let Cn : ℝ := momentNorm tn (nearEnvelope N a b)
  let Cf : ℝ := momentNorm tf (farEnvelope N a b)
  have hCn : 0 ≤ Cn := momentNorm_nonneg _ _
  have hCf : 0 ≤ Cf := momentNorm_nonneg _ _
  let L : ℝ := A * (Cn + Cf)
  refine ⟨L, mul_nonneg hA (add_nonneg hCn hCf), ?_⟩
  intro alpha halpha beta hbeta u hu hU2 hUq
  have hpal : (nearParameters N p q alpha).IsAdmissible :=
    nearParameters_admissible_between hpa hpb (hac.le.trans halpha.1) (halpha.2.trans heb.le)
  have hpbe : (nearParameters N p q beta).IsAdmissible :=
    nearParameters_admissible_between hpa hpb (hac.le.trans hbeta.1) (hbeta.2.trans heb.le)
  have hun : MemLp (absPow p u) (ENNReal.ofReal rn) (lebesgue N) :=
    hu.density_memLp hpa (zero_lt_one.trans hrn1) hnlo hnhi
  have huf : MemLp (absPow p u) (ENNReal.ofReal rf) (lebesgue N) :=
    hu.density_memLp hpa (zero_lt_one.trans hrf1) hflo hfhi
  have hmn : momentNorm rn (absPow p u) ≤ 1 :=
    normalized_density_momentNorm_le_one hpa hu (zero_lt_one.trans hrn1) hnlo hnhi hU2 hUq
  have hmf : momentNorm rf (absPow p u) ≤ 1 :=
    normalized_density_momentNorm_le_one hpa hu (zero_lt_one.trans hrf1) hflo hfhi hU2 hUq
  have hmn2 : momentNorm rn (absPow p u) * momentNorm rn (absPow p u) ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hmn hmn (momentNorm_nonneg _ _) zero_le_one
  have hmf2 : momentNorm rf (absPow p u) * momentNorm rf (absPow p u) ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hmf hmf (momentNorm_nonneg _ _) zero_le_one
  have hcost : splitPairCost rn rf tn tf a b (absPow p u) (absPow p u) ≤ Cn + Cf := by
    exact add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hmn2 hCn)
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hmf2 hCf)
  obtain ⟨hiAlpha, hiBeta, hbound⟩ :=
    hpair alpha halpha beta hbeta (absPow p u) (absPow p u) hun hun huf huf
  rw [interaction_eq_pairEnergy hpal (show AdmissibleFunction (nearParameters N p q alpha) u from hu),
    interaction_eq_pairEnergy hpbe (show AdmissibleFunction (nearParameters N p q beta) u from hu)]
  calc
    _ ≤ A * |alpha - beta| * splitPairCost rn rf tn tf a b (absPow p u) (absPow p u) := hbound
    _ ≤ A * |alpha - beta| * (Cn + Cf) :=
      mul_le_mul_of_nonneg_left hcost (mul_nonneg hA (abs_nonneg _))
    _ = L * |alpha - beta| := by dsimp only [L]; ring

/-- One two-sided N,p,q-only window, before every alpha and every original
normalized profile. Both endpoint admissibility and all analytic inputs are derived. -/
theorem exists_normalized_interaction_lipschitz_window {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1 + 2 / (N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ∃ epsilon L : ℝ, 0 < epsilon ∧ 0 ≤ L ∧
      (∀ alpha : ℝ, |alpha - 2| < epsilon →
        (nearParameters N p q alpha).IsAdmissible) ∧
      ∀ alpha beta : ℝ, |alpha - 2| < epsilon → |beta - 2| < epsilon →
      ∀ u : Profile N, AdmissibleFunction (nearParameters N p q 2) u →
      massL2 u = 1 → localLq q u = 1 →
      |interaction (nearParameters N p q alpha) u -
          interaction (nearParameters N p q beta) u| ≤ L * |alpha - beta| := by
  obtain ⟨eta, heta, hadm⟩ := exists_admissible_window hN hpLower hq
  let d : ℝ := eta / 4
  have hd : 0 < d := by dsimp only [d]; positivity
  have hdeta : d < eta := by dsimp only [d]; linarith
  have h3deta : 3 * d < eta := by dsimp only [d]; linarith
  have hpa : (nearParameters N p q (2 - 3 * d)).IsAdmissible := by
    apply hadm
    have heq : |(2 - 3 * d) - 2| = 3 * d := by
      rw [abs_of_nonpos (by linarith : (2 - 3 * d) - 2 ≤ 0)]
      ring
    rw [heq]
    exact h3deta
  have hpb : (nearParameters N p q (2 + 3 * d)).IsAdmissible := by
    apply hadm
    have heq : |(2 + 3 * d) - 2| = 3 * d := by
      rw [abs_of_nonneg (by linarith : 0 ≤ (2 + 3 * d) - 2)]
      ring
    rw [heq]
    exact h3deta
  obtain ⟨L, hL, hbound⟩ := normalized_interaction_parameter_lipschitz hpa hpb
    (by linarith : 2 - 3 * d < 2 - d)
    (by linarith : 2 - d ≤ 2 + d) (by linarith : 2 + d < 2 + 3 * d)
  refine ⟨d, L, hd, hL, fun alpha halpha => hadm alpha (halpha.trans hdeta), ?_⟩
  intro alpha beta halpha hbeta u hu hA hB
  have hmem : ∀ z : ℝ, |z - 2| < d → z ∈ Icc (2 - d) (2 + d) := by
    intro z hz
    have hab := abs_lt.mp hz
    exact ⟨by linarith [hab.1], by linarith [hab.2]⟩
  exact hbound alpha (hmem alpha halpha) beta (hmem beta hbeta) u
    (show AdmissibleFunction (nearParameters N p q (2 - 3 * d)) u from hu) hA hB

end TfcTf000.NearNewtonInteraction
end
end
end
