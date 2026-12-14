import Conjectures.Tfc.Tf010.NearNewtonRieszMap
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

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
