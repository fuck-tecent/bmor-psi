import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic
import Conjectures.Tfc.Tf008.Pack10
import Conjectures.Tfc.Tf008.Pack36
import Conjectures.Tfc.Tf008.Pack44

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Actual original strong-density and weighted-potential convergence

F043 / TF008, all-ground-state-compactness Section8 and the AE equation
part of (9.1). The original consumer pays both the common integrable density
envelope and the all-point potential tails. The same arbitrary-ground
subsequence works before every fixed weaker weight. Literal Gamma kernels,
null-origin representatives and the full original equation are retained.
Newton minimum, identification and final all-ground capture remain separate.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace TfcTf000.NearNewtonPotentialConvergence
open TfcTf000.NearNewtonParameters TfcTf000.NearNewtonGroundMoments TfcTf000.RadialBoundary
  TfcTf000.NearNewtonRieszDecay TfcTf000.PotentialRegularity TfcTf000.SmallSetInteraction
  TfcTf000.AlphaZero

private theorem ae_eventually_of_eventually_ae {N : ℕ}
    {P : ℕ → Space N → Prop}
    (h : ∀ᶠ n in atTop, ∀ᵐ x ∂lebesgue N, P n x) :
    ∀ᵐ x ∂lebesgue N, ∀ᶠ n in atTop, P n x := by
  classical
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp h
  have hall : ∀ᵐ x ∂lebesgue N, ∀ n : ℕ, n0 ≤ n → P n x := by
    apply ae_all_iff.mpr
    intro n
    by_cases hn : n0 ≤ n
    · exact (hn0 n hn).mono (fun x hx _ => hx)
    · exact Eventually.of_forall (fun _ hx => (hn hx).elim)
  filter_upwards [hall] with x hx
  exact eventually_atTop.mpr ⟨n0, fun n hn => hx n hn⟩

-- Exact private-body reuse from frozen NearNewtonPowerConvolution3,
-- including its unchanged N>=1 and interval endpoint scope.
private theorem coefficient_and_mass_bounds {N : ℕ} (hN : 1 ≤ N) {a b : ℝ}
    (ha : 0 < a) (hbN : b < (N : ℝ)) :
    ∃ G K : ℝ, 0 ≤ G ∧ 0 ≤ K ∧ ∀ alpha ∈ Icc a b,
      rieszConstant N alpha ≤ G ∧ kernelMassOne N alpha ≤ K := by
  have hcont : ContinuousOn (rieszConstant N) (Icc a b) := by
    intro alpha halpha
    exact (rieszConstant_differentiableAt (ha.trans_le halpha.1)
      (halpha.2.trans_lt hbN)).continuousAt.continuousWithinAt
  obtain ⟨G0, hG0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let G : ℝ := max G0 0
  have hG : 0 ≤ G := le_max_right _ _
  let K : ℝ := G*sphereCoefficient N/a
  have hK : 0 ≤ K := div_nonneg (mul_nonneg hG (sphereCoefficient_pos hN).le) ha.le
  refine ⟨G, K, hG, hK, ?_⟩
  intro alpha halpha
  have halpha0 : 0 < alpha := ha.trans_le halpha.1
  have halphaN : alpha < (N : ℝ) := halpha.2.trans_lt hbN
  have hc : rieszConstant N alpha ≤ G :=
    (le_abs_self _).trans ((show |rieszConstant N alpha| ≤ G0 from
      (by simpa only [Real.norm_eq_abs] using hG0 alpha halpha)).trans (le_max_left _ _))
  have heq : kernelMassOne N alpha = rieszConstant N alpha*sphereCoefficient N/alpha := by
    calc
      _ = ∫ z, rieszNearKernel N alpha z ∂lebesgue N := by
        rw [rieszNearKernel, integral_indicator measurableSet_ball]
        rfl
      _ = kernelMassFactor N alpha := rieszNear_integral hN halpha0 halphaN
      _ = _ := kernelMassFactor_eq_rieszConstant hN halpha0
  refine ⟨hc, ?_⟩
  rw [heq]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (sphereCoefficient_pos hN).le) halpha0.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hG (sphereCoefficient_pos hN).le) ha halpha.1)

private theorem clippedKernel_parameter_bound {N : ℕ} (hN : 1 ≤ N)
    {a c e b delta : ℝ} (ha : 0 < a) (hac : a < c) (hce : c ≤ e)
    (heb : e < b) (hbN : b < (N : ℝ)) (hdelta : 0 < delta) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ alpha ∈ Icc c e, ∀ beta ∈ Icc c e,
      ∀ z : Space N,
        ‖clippedKernel N alpha delta z - clippedKernel N beta delta z‖ ≤
          L * |alpha-beta| := by
  letI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have haN : a < (N : ℝ) := (hac.trans_le hce).trans (heb.trans hbN)
  have hb : 0 < b := (ha.trans hac).trans_le (hce.trans heb.le)
  obtain ⟨A, hA, hkernel⟩ :=
    NearNewtonRieszParameter.rieszKernel_parameter_lipschitz ha hac hce heb hbN
  let B : ℝ := rieszConstant N a*delta^(a-(N : ℝ)) +
    rieszConstant N b*delta^(b-(N : ℝ))
  have hB : 0 ≤ B := add_nonneg
    (mul_nonneg (rieszConstant_pos ha haN).le (Real.rpow_nonneg hdelta.le _))
    (mul_nonneg (rieszConstant_pos hb hbN).le (Real.rpow_nonneg hdelta.le _))
  refine ⟨A*B, mul_nonneg hA hB, ?_⟩
  intro alpha halpha beta hbeta z
  obtain ⟨z', hz'⟩ := exists_norm_eq (Space N)
    (hdelta.le.trans (le_max_left delta ‖z‖))
  have hz'0 : z' ≠ 0 := norm_pos_iff.mp (by rw [hz']; exact hdelta.trans_le (le_max_left _ _))
  have hrep (t : ℝ) : rieszKernel N t z' = clippedKernel N t delta z := by
    rw [rieszKernel_eq_of_ne_zero N t hz'0, hz']
    rfl
  have hnear : rieszKernel N a z' ≤ rieszConstant N a*delta^(a-(N : ℝ)) := by
    rw [rieszKernel_eq_of_ne_zero N a hz'0, hz']
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hdelta (le_max_left _ _) (sub_nonpos.mpr haN.le))
      (rieszConstant_pos ha haN).le
  have hfar : rieszKernel N b z' ≤ rieszConstant N b*delta^(b-(N : ℝ)) := by
    rw [rieszKernel_eq_of_ne_zero N b hz'0, hz']
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hdelta (le_max_left _ _) (sub_nonpos.mpr hbN.le))
      (rieszConstant_pos hb hbN).le
  rw [Real.norm_eq_abs, ← hrep alpha, ← hrep beta]
  calc
    _ ≤ A*|alpha-beta| *(rieszKernel N a z'+rieszKernel N b z') :=
      hkernel alpha halpha beta hbeta z'
    _ ≤ A*|alpha-beta| *B := mul_le_mul_of_nonneg_left (add_le_add hnear hfar)
      (mul_nonneg hA (abs_nonneg _))
    _ = (A*B)*|alpha-beta| := by ring

private theorem clippedPotential_density_error {N : ℕ} {alpha delta B : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hdelta : 0 < delta)
    {rho v : Profile N} (hrho : Integrable rho (lebesgue N))
    (hv : Integrable v (lebesgue N))
    (hB : ∀ z : Space N, ‖clippedKernel N alpha delta z‖ ≤ B)
    (x : Space N) :
    ‖clippedPotential N alpha delta rho x - clippedPotential N alpha delta v x‖ ≤
      B * ∫ y, ‖rho y-v y‖ ∂lebesgue N := by
  have hri := clippedPotential_row_integrable ha haN hdelta hrho x
  have hvi := clippedPotential_row_integrable ha haN hdelta hv x
  have hid : clippedPotential N alpha delta rho x - clippedPotential N alpha delta v x =
      ∫ y, clippedKernel N alpha delta (x-y)*(rho y-v y) ∂lebesgue N := by
    calc
      _ = ∫ y, (clippedKernel N alpha delta (x-y)*rho y -
          clippedKernel N alpha delta (x-y)*v y) ∂lebesgue N := (integral_sub hri hvi).symm
      _ = _ := integral_congr_ae (Eventually.of_forall (fun y => by ring))
  rw [hid]
  calc
    _ ≤ ∫ y, B*‖rho y-v y‖ ∂lebesgue N :=
      norm_integral_le_of_norm_le ((hrho.sub hv).norm.const_mul B)
        (Eventually.of_forall (fun y => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hB (x-y)) (norm_nonneg _)))
    _ = _ := integral_const_mul _ _

private theorem clippedPotential_parameter_error {N : ℕ}
    {alpha beta delta L : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hb : 0 < beta) (hbN : beta < (N : ℝ)) (hdelta : 0 < delta)
    {rho : Profile N} (hrho : Integrable rho (lebesgue N))
    (hL : ∀ z : Space N,
      ‖clippedKernel N alpha delta z - clippedKernel N beta delta z‖ ≤ L)
    (x : Space N) :
    ‖clippedPotential N alpha delta rho x - clippedPotential N beta delta rho x‖ ≤
      L * ∫ y, ‖rho y‖ ∂lebesgue N := by
  have hri := clippedPotential_row_integrable ha haN hdelta hrho x
  have hvi := clippedPotential_row_integrable hb hbN hdelta hrho x
  have hid : clippedPotential N alpha delta rho x - clippedPotential N beta delta rho x =
      ∫ y, (clippedKernel N alpha delta (x-y)-clippedKernel N beta delta (x-y))*rho y
        ∂lebesgue N := by
    calc
      _ = ∫ y, (clippedKernel N alpha delta (x-y)*rho y -
          clippedKernel N beta delta (x-y)*rho y) ∂lebesgue N := (integral_sub hri hvi).symm
      _ = _ := integral_congr_ae (Eventually.of_forall (fun y => by ring))
  rw [hid]
  calc
    _ ≤ ∫ y, L*‖rho y‖ ∂lebesgue N := norm_integral_le_of_norm_le (hrho.norm.const_mul L)
      (Eventually.of_forall (fun y => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hL (x-y)) (norm_nonneg _)))
    _ = _ := integral_const_mul _ _

private theorem density_measurable {N : ℕ} (p : ℝ) {u : Profile N}
    (hu : AEStronglyMeasurable u (lebesgue N)) :
    AEStronglyMeasurable (absPow p u) (lebesgue N) := by
  change AEStronglyMeasurable (fun x => |u x| ^ p) (lebesgue N)
  simpa only [Real.norm_eq_abs] using (hu.norm.aemeasurable.pow_const p).aestronglyMeasurable

private theorem density_pointwise_limit {N : ℕ} {p : ℝ} (hp : 0 < p)
    {u : ℕ → Profile N} {v : Profile N}
    (hpoint : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => absPow p (u n) x) atTop (𝓝 (absPow p v x)) := by
  filter_upwards [hpoint] with x hx
  exact hx.abs.rpow_const (Or.inr hp.le)

/-- An eventual common integrable envelope pays the strong L1 error. -/
theorem l1_error_tendsto_of_common_decay {N : ℕ} (hN : 1 ≤ N)
    {gamma M : ℝ} (hgamma : (N : ℝ) < gamma) (hM : 0 ≤ M)
    {rho : ℕ → Profile N} {v : Profile N}
    (hrho : ∀ n, AEStronglyMeasurable (rho n) (lebesgue N))
    (hv : AEStronglyMeasurable v (lebesgue N))
    (hpoint : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => rho n x) atTop (𝓝 (v x)))
    (hbound : ∀ᶠ n in atTop, ∀ᵐ x ∂lebesgue N,
      ‖rho n x‖ ≤ M * decay gamma x) :
    (∀ᵐ x ∂lebesgue N, ‖v x‖ ≤ M * decay gamma x) ∧
      Integrable v (lebesgue N) ∧
      Tendsto (fun n => ∫ x, ‖rho n x-v x‖ ∂lebesgue N)
        atTop (𝓝 (0 : ℝ)) := by
  have hvBound : ∀ᵐ x ∂lebesgue N, ‖v x‖ ≤ M*decay gamma x := by
    filter_upwards [hpoint, ae_eventually_of_eventually_ae hbound] with x hx hb
    exact le_of_tendsto hx.norm hb
  have henv := (decay_integrable hN hgamma).const_mul M
  have hvi : Integrable v (lebesgue N) := henv.mono' hv hvBound
  refine ⟨hvBound, hvi, ?_⟩
  have heMeas : ∀ᶠ n in atTop,
      AEStronglyMeasurable (fun x => ‖rho n x-v x‖) (lebesgue N) :=
    Eventually.of_forall (fun n => ((hrho n).sub hv).norm)
  have heBound : ∀ᶠ n in atTop, ∀ᵐ x ∂lebesgue N,
      ‖‖rho n x-v x‖‖ ≤ 2*M*decay gamma x := by
    filter_upwards [hbound] with n hn
    filter_upwards [hn, hvBound] with x hx hvx
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have htri := norm_sub_le (rho n x) (v x)
    nlinarith only [htri, hx, hvx]
  have heLim : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => ‖rho n x-v x‖) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hpoint] with x hx
    simpa only [sub_self, norm_zero] using (hx.sub (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => v x) atTop (𝓝 (v x)))).norm
  simpa only [integral_zero] using
    tendsto_integral_filter_of_dominated_convergence (fun x => 2*M*decay gamma x)
      heMeas heBound ((decay_integrable hN hgamma).const_mul (2*M)) heLim

/-- Uniform convergence of the actual Gamma potentials on the whole space. -/
theorem densityPotential_uniform_convergence {N : ℕ} (hN : 1 ≤ N)
    {a c e b alpha0 M : ℝ} (ha : 0 < a) (hac : a < c) (hce : c ≤ e)
    (heb : e < b) (hbN : b < (N : ℝ)) (halpha0 : alpha0 ∈ Icc c e)
    (hM : 0 ≤ M) {alpha : ℕ → ℝ} {rho : ℕ → Profile N} {v : Profile N}
    (halpha : Tendsto alpha atTop (𝓝 alpha0))
    (hwindow : ∀ᶠ n in atTop, alpha n ∈ Icc c e)
    (hrho : ∀ n, Integrable (rho n) (lebesgue N))
    (hv : Integrable v (lebesgue N))
    (hrhoBound : ∀ᶠ n in atTop, ∀ᵐ x ∂lebesgue N, ‖rho n x‖ ≤ M)
    (hvBound : ∀ᵐ x ∂lebesgue N, ‖v x‖ ≤ M)
    (hL1 : Tendsto (fun n => ∫ x, ‖rho n x-v x‖ ∂lebesgue N)
      atTop (𝓝 (0 : ℝ))) :
    ∀ eta > 0, ∀ᶠ n in atTop, ∀ x : Space N,
      |densityPotential N (alpha n) (rho n) x - densityPotential N alpha0 v x| < eta := by
  have hc : 0 < c := ha.trans hac
  have heN : e < (N : ℝ) := heb.trans hbN
  have ha0 : 0 < alpha0 := hc.trans_le halpha0.1
  have ha0N : alpha0 < (N : ℝ) := halpha0.2.trans_lt heN
  obtain ⟨G, K, hG, hK, hcoef⟩ := coefficient_and_mass_bounds hN hc heN
  intro eta heta
  have hecont : ContinuousAt (fun delta : ℝ => 2*M*K*delta^c) 0 :=
    ((Real.continuous_rpow_const hc.le).const_mul (2*M*K)).continuousAt
  obtain ⟨d0, hd0, hed0⟩ := Metric.continuousAt_iff.mp hecont (eta/2) (by linarith)
  let delta : ℝ := min (1/4) (d0/2)
  have hd : 0 < delta := lt_min (by norm_num) (by linarith)
  have hdHalf : delta ≤ 1/2 := (min_le_left _ _).trans (by norm_num)
  have hd1 : delta ≤ 1 := hdHalf.trans (by norm_num)
  have hdd0 : delta < d0 := (min_le_right _ _).trans_lt (by linarith)
  have hsmall : 2*M*K*delta^c < eta/2 := by
    have hnonneg : 0 ≤ 2*M*K*delta^c :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM) hK) (Real.rpow_nonneg hd.le c)
    have hdist : dist delta (0 : ℝ) < d0 := by
      simpa only [dist_zero_right, Real.norm_of_nonneg hd.le] using hdd0
    simpa only [Real.zero_rpow hc.ne', mul_zero, dist_zero_right,
      Real.norm_of_nonneg hnonneg] using hed0 hdist
  obtain ⟨L, hL, hclip⟩ := clippedKernel_parameter_bound hN ha hac hce heb hbN hd
  let B : ℝ := G*delta^(c-(N : ℝ))
  have hB : 0 ≤ B := mul_nonneg hG (Real.rpow_nonneg hd.le _)
  have hBbound (t : ℝ) (ht : t ∈ Icc c e) (z : Space N) :
      ‖clippedKernel N t delta z‖ ≤ B := by
    have ht0 : 0 < t := hc.trans_le ht.1
    have htN : t < (N : ℝ) := ht.2.trans_lt heN
    calc
      _ ≤ rieszConstant N t*delta^(t-(N : ℝ)) := clippedKernel_norm_le ht0 htN hd z
      _ ≤ G*delta^(c-(N : ℝ)) := mul_le_mul (hcoef t ht).1
        (Real.rpow_le_rpow_of_exponent_ge hd hd1 (sub_le_sub_right ht.1 _))
        (Real.rpow_nonneg hd.le _) hG
  have hnear (t : ℝ) (ht : t ∈ Icc c e) {f : Profile N}
      (hfi : Integrable f (lebesgue N))
      (hfb : ∀ᵐ y ∂lebesgue N, ‖f y‖ ≤ M) (x : Space N) :
      ‖densityPotential N t f x-clippedPotential N t delta f x‖ ≤ M*K*delta^c := by
    have ht0 : 0 < t := hc.trans_le ht.1
    have htN : t < (N : ℝ) := ht.2.trans_lt heN
    have hlocal : ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball x 1 → ‖f y‖ ≤ M :=
      hfb.mono (fun _ hy _ => hy)
    have herr := (densityPotential_clipped_error hN ht0 htN hfi (by norm_num : (0 : ℝ)<1)
      hM hlocal hd hdHalf (x := x) (by simp)).2
    calc
      _ ≤ M*delta^t*kernelMassOne N t := herr
      _ ≤ M*delta^c*K := mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd1 ht.1) hM)
        (hcoef t ht).2 (kernelMassOne_nonneg ht0 htN)
        (mul_nonneg hM (Real.rpow_nonneg hd.le _))
      _ = M*K*delta^c := by ring
  have hFarLim : Tendsto (fun n => B*(∫ y, ‖rho n y-v y‖ ∂lebesgue N) +
      L*|alpha n-alpha0| *(∫ y, ‖v y‖ ∂lebesgue N)) atTop (𝓝 (0 : ℝ)) := by
    have hPar := ((halpha.sub (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => alpha0) atTop (𝓝 alpha0))).abs.const_mul L).mul_const
      (∫ y, ‖v y‖ ∂lebesgue N)
    simpa only [sub_self, abs_zero, mul_zero, zero_mul, add_zero] using
      (hL1.const_mul B).add hPar
  have hFarSmall := hFarLim.eventually (gt_mem_nhds (by linarith : (0 : ℝ)<eta/2))
  filter_upwards [hwindow, hrhoBound, hFarSmall] with n hn hcap hfar
  intro x
  have hn0 : 0 < alpha n := hc.trans_le hn.1
  have hnN : alpha n < (N : ℝ) := hn.2.trans_lt heN
  have hfirst := hnear (alpha n) hn (hrho n) hcap x
  have hlast := hnear alpha0 halpha0 hv hvBound x
  have hden := clippedPotential_density_error hn0 hnN hd (hrho n) hv
    (hBbound (alpha n) hn) x
  have hpar := clippedPotential_parameter_error hn0 hnN ha0 ha0N hd hv
    (hclip (alpha n) hn alpha0 halpha0) x
  let A0 : ℝ := densityPotential N (alpha n) (rho n) x
  let A1 : ℝ := clippedPotential N (alpha n) delta (rho n) x
  let A2 : ℝ := clippedPotential N (alpha n) delta v x
  let A3 : ℝ := clippedPotential N alpha0 delta v x
  let A4 : ℝ := densityPotential N alpha0 v x
  have htri : dist A0 A4 ≤ dist A0 A1 +
      (dist A1 A2 + (dist A2 A3 + dist A3 A4)) := by
    have h14 : dist A1 A4 ≤ dist A1 A2 + (dist A2 A3 + dist A3 A4) :=
      (dist_triangle A1 A2 A4).trans (add_le_add le_rfl (dist_triangle A2 A3 A4))
    exact (dist_triangle A0 A1 A4).trans (add_le_add le_rfl h14)
  have htri' : |A0-A4| ≤ ‖A0-A1‖+(‖A1-A2‖+(‖A2-A3‖+‖A4-A3‖)) := by
    have hlastSym : dist A3 A4 = ‖A4-A3‖ := by
      rw [dist_comm, dist_eq_norm]
    rw [hlastSym] at htri
    simpa only [dist_eq_norm, Real.norm_eq_abs] using htri
  change |A0-A4| < eta
  change ‖A0-A1‖ ≤ M*K*delta^c at hfirst
  change ‖A4-A3‖ ≤ M*K*delta^c at hlast
  change ‖A1-A2‖ ≤ B*(∫ y, ‖rho n y-v y‖ ∂lebesgue N) at hden
  change ‖A2-A3‖ ≤ L*|alpha n-alpha0| *(∫ y, ‖v y‖ ∂lebesgue N) at hpar
  nlinarith only [htri', hfirst, hlast, hden, hpar, hsmall, hfar]

/-- Common vanishing tails upgrade all-point uniform convergence. -/
theorem weighted_uniform_convergence_of_power_tails {N : ℕ}
    {sigma d M : ℝ} (hsigma : 0 ≤ sigma) (hsd : sigma < d) (hM : 0 ≤ M)
    {V : ℕ → Profile N} {W : Profile N}
    (hV : ∀ᶠ n in atTop, ∀ x : Space N, |V n x| ≤ M * decay d x)
    (hW : ∀ x : Space N, |W x| ≤ M * decay d x)
    (hlim : ∀ eta > 0, ∀ᶠ n in atTop, ∀ x : Space N, |V n x-W x| < eta) :
    ∀ eta > 0, ∀ᶠ n in atTop, ∀ x : Space N,
      NearNewtonSpace.weight sigma x * |V n x-W x| < eta := by
  intro eta heta
  have hpower : Tendsto (fun r : ℝ => r^(sigma-d)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.mpr hsd))
  have hshift : Tendsto (fun r : ℝ => 1+r) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 tendsto_id
  have htail : Tendsto (fun r : ℝ => 2*M*(1+r)^(sigma-d)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, mul_zero] using (hpower.comp hshift).const_mul (2*M)
  obtain ⟨R0, hR0⟩ := eventually_atTop.mp
    (htail.eventually (gt_mem_nhds (by linarith : (0 : ℝ)<eta/2)))
  let R : ℝ := max R0 1
  have hR : 1 ≤ R := le_max_right _ _
  have htailR : 2*M*(1+R)^(sigma-d) < eta/2 := hR0 R (le_max_left _ _)
  let B : ℝ := (1+R)^sigma
  have hBp : 0 < B := Real.rpow_pos_of_pos (by linarith) _
  have hsmall : 0 < eta/(2*B) := div_pos heta (by positivity)
  filter_upwards [hV, hlim (eta/(2*B)) hsmall] with n hn hinside
  intro x
  have hbase : 0 < (1 : ℝ)+‖x‖ := by positivity
  by_cases hx : ‖x‖ ≤ R
  · have hw : NearNewtonSpace.weight sigma x ≤ B :=
      Real.rpow_le_rpow (by positivity) (by linarith) hsigma
    calc
      _ ≤ B*|V n x-W x| := mul_le_mul_of_nonneg_right hw (abs_nonneg _)
      _ < B*(eta/(2*B)) := mul_lt_mul_of_pos_left (hinside x) hBp
      _ = eta/2 := by field_simp [hBp.ne'] <;> ring
      _ < eta := by linarith
  · have hRx : R ≤ ‖x‖ := le_of_not_ge hx
    have hnorm : |V n x-W x| ≤ 2*M*decay d x := by
      have ht : |V n x-W x| ≤ |V n x|+|W x| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (V n x) (W x)
      nlinarith only [ht, hn x, hW x]
    calc
      _ ≤ NearNewtonSpace.weight sigma x*(2*M*decay d x) :=
        mul_le_mul_of_nonneg_left hnorm (NearNewtonSpace.weight_pos sigma x).le
      _ = 2*M*(1+‖x‖)^(sigma-d) := by
        unfold NearNewtonSpace.weight decay
        rw [mul_left_comm, ← Real.rpow_add hbase]
        ring
      _ ≤ 2*M*(1+R)^(sigma-d) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (sub_nonpos.mpr hsd.le))
        (mul_nonneg (by norm_num) hM)
      _ < eta/2 := htailR
      _ < eta := by linarith

/-- The same original subsequence pays the actual Newton solution and every weaker weight. -/
theorem original_ground_potential_convergence_subsequence {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1+2/(N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2*(N : ℝ)*p/((N : ℝ)+2) < q)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n))
    (w : ∀ n, WeakRadialWitness (u n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ v : Profile N,
      ∃ wv : WeakRadialWitness v,
        IsSolution (nearParameters N p q 2) v ∧
        (∀ᵐ x ∂lebesgue N,
          Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x))) ∧
        massL2 v = commonMass N p q 2 ∧ localLq q v = commonLocal N p q 2 ∧
        interaction (nearParameters N p q 2) v = commonInteraction N p q 2 ∧
        Tendsto (fun n => massL2 (u (sigma n)-v)) atTop (𝓝 (0 : ℝ)) ∧
        Tendsto (fun n => localLq q (u (sigma n)-v)) atTop (𝓝 (0 : ℝ)) ∧
        Tendsto (fun n => eLpNorm (u (sigma n)-v) 2 (lebesgue N))
          atTop (𝓝 (0 : ℝ≥0∞)) ∧
        Tendsto (fun n => eLpNorm (u (sigma n)-v) (ENNReal.ofReal q) (lebesgue N))
          atTop (𝓝 (0 : ℝ≥0∞)) ∧
        Integrable (absPow p v) (lebesgue N) ∧
        Tendsto (fun n => ∫ x, ‖absPow p (u (sigma n)) x-absPow p v x‖ ∂lebesgue N)
          atTop (𝓝 (0 : ℝ)) ∧
        (∀ eta > 0, ∀ᶠ n in atTop, ∀ x : Space N,
          |potential (nearParameters N p q (alpha (sigma n))) (u (sigma n)) x -
            potential (nearParameters N p q 2) v x| < eta) ∧
        (∃ MV : ℝ, 0 ≤ MV ∧ ∀ x : Space N,
          |potential (nearParameters N p q 2) v x| ≤ MV*(1+‖x‖)^((2 : ℝ)-(N : ℝ))) ∧
        (∀ s : ℝ, 0 ≤ s → s < (N : ℝ)-2 →
          NearNewtonSpace.PhysicalClass s (potential (nearParameters N p q 2) v) ∧
          ∀ eta > 0, ∀ᶠ n in atTop, ∀ x : Space N,
            NearNewtonSpace.weight s x *
              |potential (nearParameters N p q (alpha (sigma n))) (u (sigma n)) x -
                potential (nearParameters N p q 2) v x| < eta) := by
  have hp0 := newton_admissible hN hpLower hq
  have hp : 0 < p := hp0.p_pos
  have hp1 : 1 < p := hp0.p_gt_one
  have hq1 : 1 < q := (by norm_num : (1 : ℝ)<2).trans hp0.q_gt_two
  have hN1 : 1 ≤ N := by omega
  obtain ⟨sigma, hsigma, v, wv, hvnn, hvnz, hvmeas, hpoint, hvad,
    hA, hB, hD, herr2, herrq, hLp2, hLpq⟩ :=
    NearNewtonNoLoss.original_ground_no_loss_subsequence hN hpLower hpUpper hq halpha hu w
  have haSub : Tendsto (fun n => alpha (sigma n)) atTop (𝓝 (2 : ℝ)) :=
    halpha.comp hsigma.tendsto_atTop
  have hAbs : Tendsto (fun n => |alpha (sigma n)-2|) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, abs_zero] using (haSub.sub (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 (2 : ℝ)))).abs
  obtain ⟨epsilon, Mrho, MV, gamma, hepsilon, hepsilon2, hepsilonN,
    hMrho, hMV, hgamma, hfamily⟩ :=
    NearNewtonGroundDecay.exists_original_ground_uniform_density_and_kernel_decay_window
      hN hpLower hpUpper hq
  have hgamma0 : 0 ≤ gamma := (by positivity : (0 : ℝ)≤N).trans hgamma.le
  have hwindow : ∀ᶠ n in atTop, |alpha (sigma n)-2| < epsilon/2 :=
    hAbs.eventually (gt_mem_nhds (half_pos hepsilon))
  have hrhoBound : ∀ᶠ n in atTop, ∀ᵐ x ∂lebesgue N,
      ‖absPow p (u (sigma n)) x‖ ≤ Mrho*decay gamma x := by
    filter_upwards [hwindow] with n hn
    have hn' : |alpha (sigma n)-2| < epsilon := hn.trans (by linarith)
    exact ((hfamily (alpha (sigma n)) hn').2 (u (sigma n)) (hu (sigma n)) (w (sigma n))).1
  have htail : ∀ᶠ n in atTop, ∀ x : Space N,
      |potential (nearParameters N p q (alpha (sigma n))) (u (sigma n)) x| ≤
        MV*(1+‖x‖)^(alpha (sigma n)-(N : ℝ)) := by
    filter_upwards [hwindow] with n hn
    have hn' : |alpha (sigma n)-2| < epsilon := hn.trans (by linarith)
    exact ((hfamily (alpha (sigma n)) hn').2 (u (sigma n)) (hu (sigma n)) (w (sigma n))).2.2.2
  have hrhoMeas (n : ℕ) : AEStronglyMeasurable (absPow p (u (sigma n))) (lebesgue N) :=
    density_measurable p (hu (sigma n)).isPohozaevCompetitor.1.1.aestronglyMeasurable
  have hrhoInt (n : ℕ) : Integrable (absPow p (u (sigma n))) (lebesgue N) :=
    (hu (sigma n)).isSolution.density_integrable (hu (sigma n)).isAdmissible
  have hvRhoMeas := density_measurable p hvmeas
  have hRhoPoint := density_pointwise_limit hp hpoint
  obtain ⟨hvRhoBound, hvRhoInt, hL1⟩ := l1_error_tendsto_of_common_decay hN1 hgamma hMrho
    hrhoMeas hvRhoMeas hRhoPoint hrhoBound
  have hrhoCap : ∀ᶠ n in atTop, ∀ᵐ x ∂lebesgue N,
      ‖absPow p (u (sigma n)) x‖ ≤ Mrho := by
    filter_upwards [hrhoBound] with n hn
    filter_upwards [hn] with x hx
    exact hx.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (decay_le_one hgamma0 x) hMrho)
  have hvRhoCap : ∀ᵐ x ∂lebesgue N, ‖absPow p v x‖ ≤ Mrho := by
    filter_upwards [hvRhoBound] with x hx
    exact hx.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (decay_le_one hgamma0 x) hMrho)
  let a : ℝ := 2-epsilon
  let c : ℝ := 2-epsilon/2
  let e : ℝ := 2+epsilon/2
  let b : ℝ := 2+epsilon
  have ha : 0 < a := by dsimp only [a]; linarith
  have hac : a < c := by dsimp only [a, c]; linarith
  have hce : c ≤ e := by dsimp only [c, e]; linarith
  have heb : e < b := by dsimp only [e, b]; linarith
  have hbN : b < (N : ℝ) := hepsilonN
  have h2I : (2 : ℝ) ∈ Icc c e := by
    constructor <;> dsimp only [c, e] <;> linarith
  have hI : ∀ᶠ n in atTop, alpha (sigma n) ∈ Icc c e := by
    filter_upwards [hwindow] with n hn
    obtain ⟨hl, hr⟩ := abs_lt.mp hn
    constructor <;> dsimp only [c, e] <;> linarith
  have hUni : ∀ eta > 0, ∀ᶠ n in atTop, ∀ x : Space N,
      |potential (nearParameters N p q (alpha (sigma n))) (u (sigma n)) x -
        potential (nearParameters N p q 2) v x| < eta :=
    densityPotential_uniform_convergence hN1 ha hac hce heb hbN h2I hMrho
      haSub hI hrhoInt hvRhoInt hrhoCap hvRhoCap hL1
  have hPotPoint (x : Space N) :
      Tendsto (fun n => potential (nearParameters N p q (alpha (sigma n))) (u (sigma n)) x)
        atTop (𝓝 (potential (nearParameters N p q 2) v x)) := by
    apply Metric.tendsto_nhds.mpr
    intro eta heta
    filter_upwards [hUni eta heta] with n hn
    simpa only [Real.dist_eq] using hn x
  have hEqAll : ∀ᵐ x ∂lebesgue N, ∀ n : ℕ,
      u (sigma n) x + u (sigma n) x^(q-1) =
        potential (nearParameters N p q (alpha (sigma n))) (u (sigma n)) x *
          u (sigma n) x^(p-1) := by
    apply ae_all_iff.mpr
    intro n
    exact (hu (sigma n)).isSolution.2.2.2
  have hvEq : SatisfiesEquation (nearParameters N p q 2) v := by
    filter_upwards [hpoint, hEqAll] with x hx heqx
    have hleft := hx.add (hx.rpow_const (Or.inr (sub_nonneg.mpr hq1.le)))
    have hright := (hPotPoint x).mul (hx.rpow_const (Or.inr (sub_nonneg.mpr hp1.le)))
    have hid : (fun n => u (sigma n) x+u (sigma n) x^(q-1)) =ᶠ[atTop]
        (fun n => potential (nearParameters N p q (alpha (sigma n))) (u (sigma n)) x *
          u (sigma n) x^(p-1)) := Eventually.of_forall heqx
    exact tendsto_nhds_unique hleft (hright.congr' hid.symm)
  have hvSol : IsSolution (nearParameters N p q 2) v := ⟨hvad, hvnn, hvnz, hvEq⟩
  have hvTail (x : Space N) :
      |potential (nearParameters N p q 2) v x| ≤ MV*(1+‖x‖)^((2 : ℝ)-(N : ℝ)) := by
    have hbase : Tendsto (fun _ : ℕ => (1 : ℝ)+‖x‖) atTop (𝓝 ((1 : ℝ)+‖x‖)) :=
      tendsto_const_nhds
    have hExponent : Tendsto (fun n => alpha (sigma n)-(N : ℝ))
        atTop (𝓝 ((2 : ℝ)-(N : ℝ))) :=
      haSub.sub (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (N : ℝ)) atTop (𝓝 (N : ℝ)))
    have hPower : Tendsto (fun n => ((1 : ℝ)+‖x‖)^(alpha (sigma n)-(N : ℝ)))
        atTop (𝓝 (((1 : ℝ)+‖x‖)^((2 : ℝ)-(N : ℝ)))) :=
      hbase.rpow hExponent (Or.inl (by positivity : (1 : ℝ)+‖x‖ ≠ 0))
    exact le_of_tendsto_of_tendsto (hPotPoint x).abs (hPower.const_mul MV)
      (htail.mono (fun n hn => hn x))
  refine ⟨sigma, hsigma, v, wv, hvSol, hpoint, hA, hB, hD, herr2, herrq,
    hLp2, hLpq, hvRhoInt, hL1, hUni, ⟨MV, hMV, hvTail⟩, ?_⟩
  intro s hs hsN
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  let d : ℝ := ((N : ℝ)-2+s)/2
  let bs : ℝ := (N : ℝ)-d
  have hsd : s < d := by dsimp only [d]; linarith
  have hd0 : 0 < d := hs.trans_lt hsd
  have hbs : (2 : ℝ) < bs := by dsimp only [bs, d]; linarith
  have hpow0 : (2 : ℝ)-(N : ℝ) ≤ -d := by dsimp only [d]; linarith
  have hW : ∀ x : Space N, |potential (nearParameters N p q 2) v x| ≤ MV*decay d x := by
    intro x
    exact (hvTail x).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by simp) hpow0) hMV)
  have hV : ∀ᶠ n in atTop, ∀ x : Space N,
      |potential (nearParameters N p q (alpha (sigma n))) (u (sigma n)) x| ≤ MV*decay d x := by
    have hAlphaUpper : ∀ᶠ n in atTop, alpha (sigma n) < bs :=
      haSub.eventually (gt_mem_nhds hbs)
    filter_upwards [htail, hAlphaUpper] with n hn hna
    intro x
    have hexp : alpha (sigma n)-(N : ℝ) ≤ -d := by dsimp only [bs] at hna; linarith
    exact (hn x).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by simp) hexp) hMV)
  have hWeight := weighted_uniform_convergence_of_power_tails hs hsd hMV hV hW hUni
  have hPhysical : NearNewtonSpace.PhysicalClass s (potential (nearParameters N p q 2) v) := by
    refine ⟨hvSol.potential_continuous hp0,
      fun x y hxy => NearNewtonAnchor.solution_potential_radial hvSol hp0 wv hxy,
      MV, hMV, ?_⟩
    intro x
    have hbase : 0 < (1 : ℝ)+‖x‖ := by positivity
    calc
      _ ≤ NearNewtonSpace.weight s x*(MV*(1+‖x‖)^((2 : ℝ)-(N : ℝ))) :=
        mul_le_mul_of_nonneg_left (hvTail x) (NearNewtonSpace.weight_pos s x).le
      _ = MV*(1+‖x‖)^(s+2-(N : ℝ)) := by
        unfold NearNewtonSpace.weight
        rw [mul_left_comm, ← Real.rpow_add hbase]
        congr 1
        ring
      _ ≤ MV := by
        have hpow : (1+‖x‖)^(s+2-(N : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hMV
  exact ⟨hPhysical, hWeight⟩

end TfcTf000.NearNewtonPotentialConvergence
end S01
