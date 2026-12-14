import Conjectures.Tfc.Tf000.ReflectionCenter
import Conjectures.Tfc.Tf009.NearNewtonPotentialConvergence
import Conjectures.Tfc.Tf009.NearNewtonPowerConvolution
import Conjectures.Tfc.Tf009.NearNewtonRadialExtraction
import Conjectures.Tfc.Tf009.NearNewtonUniformRegularity
import Conjectures.Tfc.Tf009.P2FractionalDensity
import Conjectures.Tfc.Tf009.P2NearNewtonCompactness
import Conjectures.Tfc.Tf009.P2NearNewtonMoments
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# One actual support radius for every original nearby p2 ground

F046 / TF009, all-ground Section4 (4.2)-(4.3). The literal original
Gamma potential has its mass rate at every positive radius. The true
boundary value1 and the already proved common original mass bound pay
one support radius before all alpha/ground/witnesses. No sup cap,
common-radius, Newton exterior law at fractional alpha, or logarithmic
borderline density estimate is supplied as a premise.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.P2NearNewtonSupport

open TfcTf000.RadialBoundary TfcTf000.SmallSetInteraction TfcTf000.CriticalProfile
open TfcTf000.AlphaZero TfcTf000.NearNewtonRieszDecay
open TfcTf000.P2Fractional TfcTf000.OriginalPositiveInverse TfcTf000.NearNewtonParameters

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : (lebesgue N).IsAddLeftInvariant := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : (lebesgue N).IsNegInvariant := by
  unfold lebesgue
  infer_instance

/-- A literal mass-rate coefficient, with the unchanged Gamma kernel. -/
def radialMassConstant (N : ℕ) (alpha : ℝ) : ℝ :=
  (2 : ℝ)^N * (kernelMassOne N alpha / unitVolume N + rieszConstant N alpha)

/-- Complete unchanged generic coefficient declaration from the accepted provider. -/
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

/-- Only this new row inequality uses the local radial cap: the far piece
uses the actual whole L1 mass and the genuine previously paid row. -/
private theorem row_mass_bound {N : ℕ} (hN : 1 ≤ N) {alpha K r : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hK : 0 ≤ K) (hr : 0 < r)
    {rho : Profile N} (hrho : Integrable rho (lebesgue N)) (x : Space N)
    (hrow : Integrable (fun y => rieszKernel N alpha (x-y)*rho y) (lebesgue N))
    (hnear : ∀ᵐ y ∂lebesgue N, ‖x-y‖ < r → ‖rho y‖ ≤ K) :
    ‖densityPotential N alpha rho x‖ ≤
      K*r^alpha*kernelMassOne N alpha +
        rieszConstant N alpha*r^(alpha-(N : ℝ))*(∫ y, ‖rho y‖ ∂lebesgue N) := by
  let near : Profile N := fun y => K*kernelCutoff N alpha r (x-y)
  let far : Profile N := fun y =>
    (rieszConstant N alpha*r^(alpha-(N : ℝ)))*‖rho y‖
  have hn : Integrable near (lebesgue N) :=
    ((kernelCutoff_integrable hN ha haN r).comp_sub_left x).const_mul K
  have hf : Integrable far (lebesgue N) := hrho.norm.const_mul _
  have hmajor : ∀ᵐ y ∂lebesgue N,
      ‖rieszKernel N alpha (x-y)*rho y‖ ≤ near y+far y := by
    filter_upwards [hnear] with y hy
    rw [norm_mul]
    have hfar0 : 0 ≤ far y :=
      mul_nonneg (mul_nonneg (rieszConstant_pos ha haN).le
        (Real.rpow_nonneg hr.le _)) (norm_nonneg _)
    by_cases hxy : x-y ∈ Metric.ball (0 : Space N) r
    · have hxy' : ‖x-y‖ < r := by
        simpa only [Metric.mem_ball, dist_zero_right] using hxy
      have hkn : ‖rieszKernel N alpha (x-y)‖ = rieszKernel N alpha (x-y) :=
        Real.norm_of_nonneg (rieszKernel_nonneg ha haN _)
      have hb : ‖rieszKernel N alpha (x-y)‖*‖rho y‖ ≤ near y := by
        simpa only [near, kernelCutoff, indicator_of_mem hxy, hkn, mul_comm] using
          mul_le_mul_of_nonneg_left (hy hxy') (rieszKernel_nonneg ha haN (x-y))
      exact hb.trans (le_add_of_nonneg_right hfar0)
    · have hxy' : r ≤ ‖x-y‖ := by
        have hnot : ¬ ‖x-y‖ < r := by
          simpa only [Metric.mem_ball, dist_zero_right] using hxy
        exact le_of_not_gt hnot
      have hk : ‖rieszKernel N alpha (x-y)‖ ≤
          rieszConstant N alpha*r^(alpha-(N : ℝ)) := by
        rw [norm_rieszKernel ha haN]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hr hxy' (sub_nonpos.mpr haN.le))
          (rieszConstant_pos ha haN).le
      simpa only [near, kernelCutoff, indicator_of_notMem hxy, mul_zero,
        zero_add, far] using mul_le_mul_of_nonneg_right hk (norm_nonneg (rho y))
  have hbound : ‖densityPotential N alpha rho x‖ ≤ ∫ y, near y+far y ∂lebesgue N := by
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono_ae hrow.norm (hn.add hf) hmajor)
  have hnval : (∫ y, near y ∂lebesgue N) = K*r^alpha*kernelMassOne N alpha := by
    rw [show near = fun y => K*kernelCutoff N alpha r (x-y) from rfl,
      integral_const_mul, integral_sub_left_eq_self (kernelCutoff N alpha r) (lebesgue N) x,
      kernelCutoff, integral_indicator measurableSet_ball, kernel_ball_integral_scale hr]
    ring
  have hfval : (∫ y, far y ∂lebesgue N) =
      rieszConstant N alpha*r^(alpha-(N : ℝ))*(∫ y, ‖rho y‖ ∂lebesgue N) := by
    rw [show far = fun y => (rieszConstant N alpha*r^(alpha-(N : ℝ)))*‖rho y‖ from rfl,
      integral_const_mul]
  rw [integral_add hn hf, hnval, hfval] at hbound
  exact hbound

/-- The original nonunit ball moment pays a true AE density tail cap. -/
theorem ground_radial_mass_tail_bound {params : Parameters} {u : Profile params.N}
    (hN : 1 ≤ params.N) (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (hp2 : params.p = 2) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ y ∂lebesgue params.N, r ≤ ‖y‖ →
      ‖absPow params.p u y‖ ≤ massL2 u / (r^params.N*unitVolume params.N) := by
  have hmem : MemLp u (ENNReal.ofReal (2 : ℝ)) (lebesgue params.N) := by
    simpa using hu.isSolution.1.1
  have hp := radial_power_integral_bound hN (by norm_num : 0 < (2 : ℝ)) hr hmem
    w.antitone w.nonnegative (OriginalRearrangement.weakRadialWitness_ae_radialRepresentative hN w)
  have hvol : 0 < r^params.N*unitVolume params.N :=
    mul_pos (pow_pos hr _) (unitVolume_pos params.N)
  have hpower : w.radial r ^ (2 : ℝ) ≤ massL2 u/(r^params.N*unitVolume params.N) := by
    apply (le_div_iff₀ hvol).mpr
    simpa only [ball_real_eq hr, localLq, absPow, Real.rpow_two, sq_abs, massL2] using hp
  have hp2nonneg : 0 ≤ params.p := by rw [hp2]; norm_num
  have htail := w.density_bound_tail hp2nonneg hr
  filter_upwards [htail] with y hy hyr
  have hpower' : w.radial r ^ params.p ≤ massL2 u/(r^params.N*unitVolume params.N) := by
    simpa only [hp2] using hpower
  exact (hy hyr).trans hpower'

/-- The literal sharp mass rate, paid on the unchanged original ground. -/
theorem ground_potential_mass_bound {params : Parameters} {u : Profile params.N}
    (hN : 1 ≤ params.N) (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (hp2 : params.p = 2)
    (x : Space params.N) (hx : x ≠ 0) :
    ‖potential params u x‖ ≤
      radialMassConstant params.N params.alpha * massL2 u * ‖x‖^(params.alpha-(params.N : ℝ)) := by
  have hp := hu.isAdmissible
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let r : ℝ := ‖x‖/2
  let K : ℝ := massL2 u/(r^params.N*unitVolume params.N)
  have hr : 0 < r := half_pos hxpos
  have hM : 0 ≤ massL2 u := integral_nonneg (fun y => sq_nonneg |u y|)
  have hK : 0 ≤ K :=
    div_nonneg hM (mul_nonneg (pow_nonneg hr.le _) (unitVolume_pos params.N).le)
  have hnear : ∀ᵐ y ∂lebesgue params.N, ‖x-y‖ < r → ‖absPow params.p u y‖ ≤ K := by
    filter_upwards [ground_radial_mass_tail_bound hN w hu hp2 hr] with y hy hxy
    apply hy
    have htri : ‖x‖ ≤ ‖x-y‖+‖y‖ := by
      calc
        ‖x‖ = ‖(x-y)+y‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    dsimp only [r] at hxy ⊢
    linarith
  have hrho : Integrable (absPow params.p u) (lebesgue params.N) :=
    hu.isSolution.density_integrable hp
  have hrow := hu.isSolution.potential_row_integrable hp x
  have hb := row_mass_bound hN hp.alpha_pos hp.alpha_lt_N hK hr hrho x hrow hnear
  have hmass : (∫ y, ‖absPow params.p u y‖ ∂lebesgue params.N) = massL2 u := by
    change (∫ y, ‖absPow params.p u y‖ ∂lebesgue params.N) =
      ∫ y, |u y|^2 ∂lebesgue params.N
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    change ‖|u y| ^ params.p‖ = |u y|^2
    rw [hp2, Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg |u y|)]
  rw [hmass] at hb
  change ‖potential params u x‖ ≤
    K*r^params.alpha*kernelMassOne params.N params.alpha +
      rieszConstant params.N params.alpha*r^(params.alpha-(params.N : ℝ))*massL2 u at hb
  have hratio : r^params.alpha = r^params.N*r^(params.alpha-(params.N : ℝ)) := by
    rw [← Real.rpow_natCast r params.N, ← Real.rpow_add hr]
    congr 1
    ring
  have hKpow : K*r^params.alpha =
      massL2 u/unitVolume params.N*r^(params.alpha-(params.N : ℝ)) := by
    dsimp only [K]
    rw [hratio]
    field_simp [(pow_pos hr params.N).ne', (unitVolume_pos params.N).ne']
    <;> ring
  have hcost : K*r^params.alpha*kernelMassOne params.N params.alpha +
      rieszConstant params.N params.alpha*r^(params.alpha-(params.N : ℝ))*massL2 u =
      (kernelMassOne params.N params.alpha/unitVolume params.N+rieszConstant params.N params.alpha)*
        massL2 u*r^(params.alpha-(params.N : ℝ)) := by
    rw [hKpow]
    ring
  rw [hcost] at hb
  have hhalf : r^(params.alpha-(params.N : ℝ)) =
      (2 : ℝ)^((params.N : ℝ)-params.alpha)*‖x‖^(params.alpha-(params.N : ℝ)) := by
    dsimp only [r]
    rw [Real.div_rpow hxpos.le (by norm_num), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      show -(params.alpha-(params.N : ℝ))=(params.N : ℝ)-params.alpha by ring]
    ring
  have h2 : (2 : ℝ)^((params.N : ℝ)-params.alpha) ≤ (2 : ℝ)^params.N := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show (params.N : ℝ)-params.alpha ≤ params.N by linarith [hp.alpha_pos])
    simpa only [Real.rpow_natCast] using h
  have hscale : r^(params.alpha-(params.N : ℝ)) ≤
      (2 : ℝ)^params.N*‖x‖^(params.alpha-(params.N : ℝ)) := by
    rw [hhalf]
    exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hxpos.le _)
  have hc : 0 ≤ (kernelMassOne params.N params.alpha/unitVolume params.N+
      rieszConstant params.N params.alpha)*massL2 u :=
    mul_nonneg (add_nonneg (div_nonneg (kernelMassOne_nonneg hp.alpha_pos hp.alpha_lt_N)
      (unitVolume_pos params.N).le) (rieszConstant_pos hp.alpha_pos hp.alpha_lt_N).le) hM
  calc
    _ ≤ (kernelMassOne params.N params.alpha/unitVolume params.N+
      rieszConstant params.N params.alpha)*massL2 u*r^(params.alpha-(params.N : ℝ)) := hb
    _ ≤ (kernelMassOne params.N params.alpha/unitVolume params.N+
      rieszConstant params.N params.alpha)*massL2 u*
        ((2 : ℝ)^params.N*‖x‖^(params.alpha-(params.N : ℝ))) :=
      mul_le_mul_of_nonneg_left hscale hc
    _ = _ := by unfold radialMassConstant; ring

/-- The actual Gamma coefficient and actual kernel mass have one interval bound. -/
private theorem radialMassConstant_uniform_bound {N : ℕ} (hN : 1 ≤ N) {a b : ℝ}
    (ha : 0 < a) (hbN : b < (N : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ alpha ∈ Icc a b, radialMassConstant N alpha ≤ C := by
  obtain ⟨G, K, hG, hK, hbound⟩ := coefficient_and_mass_bounds hN ha hbN
  let C : ℝ := (2 : ℝ)^N*(K/unitVolume N+G)+1
  have hbase : 0 ≤ (2 : ℝ)^N*(K/unitVolume N+G) :=
    mul_nonneg (pow_nonneg (by norm_num) _)
      (add_nonneg (div_nonneg hK (unitVolume_pos N).le) hG)
  refine ⟨C, by dsimp only [C]; linarith, ?_⟩
  intro alpha halpha
  have hgk := hbound alpha halpha
  have hcoef : kernelMassOne N alpha/unitVolume N+rieszConstant N alpha ≤ K/unitVolume N+G := by
    exact add_le_add (div_le_div_of_nonneg_right hgk.2 (unitVolume_pos N).le) hgk.1
  have hmul := mul_le_mul_of_nonneg_left hcoef (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) N)
  exact hmul.trans (by dsimp only [C]; linarith)

/-- Constants precede every two-sided parameter, original own-P ground and witness. -/
theorem exists_ground_support_radius_bound_window {N : ℕ} {q : ℝ}
    (hN : 3 ≤ N) (hqLower : 4*(N : ℝ)/((N : ℝ)+2) < q) (hqUpper : q < 4) :
    ∃ epsilon C R : ℝ, 0 < epsilon ∧ 0 < C ∧ 1 ≤ R ∧
      ∀ alpha : ℝ, |alpha-2| < epsilon →
        (nearParameters N 2 q alpha).IsAdmissible ∧
        ∀ u : Profile N, IsGroundState (nearParameters N 2 q alpha) u →
        ∀ w : WeakRadialWitness u,
          (∀ x : Space N, x ≠ 0 →
            ‖potential (nearParameters N 2 q alpha) u x‖ ≤
              C*massL2 u*‖x‖^(alpha-(N : ℝ))) ∧
          w.supportRadius ≤ R ∧
          (∀ᵐ x ∂lebesgue N, R ≤ ‖x‖ → u x = 0) ∧
          (∀ x : Space N, R ≤ ‖x‖ →
            plasmaDensity (params := nearParameters N 2 q alpha) w x = 0) ∧
          (∀ x : Space N, 1 < potential (nearParameters N 2 q alpha) u x → ‖x‖ < R) := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨eta, lower, upper, heta, hlower, hupper, hbounds⟩ :=
    TfcTf000.P2NearNewtonMoments.exists_ground_moment_bounds_window hN hqLower hqUpper
  let a : ℝ := 2-eta/2
  let b : ℝ := 2+eta/2
  have haNear : |a-2| < eta := by
    dsimp only [a]
    rw [abs_of_nonpos (by linarith : (2-eta/2)-2 ≤ 0)]
    linarith
  have hbNear : |b-2| < eta := by
    dsimp only [b]
    rw [abs_of_nonneg (by linarith : 0 ≤ (2+eta/2)-2)]
    linarith
  have ha : 0 < a := by
    simpa only [nearParameters] using (hbounds a haNear).1.alpha_pos
  have hbN : b < (N : ℝ) := by
    simpa only [nearParameters] using (hbounds b hbNear).1.alpha_lt_N
  obtain ⟨C, hC, hCbound⟩ := radialMassConstant_uniform_bound hN1 ha hbN
  let nu : ℝ := (N : ℝ)-b
  have hnu : 0 < nu := sub_pos.mpr hbN
  let R : ℝ := max 1 ((C*upper)^(1/nu))
  refine ⟨eta/4, C, R, by positivity, hC, le_max_left _ _, ?_⟩
  intro alpha halpha
  have halphaEta : |alpha-2| < eta := halpha.trans (by linarith)
  have halphaIcc : alpha ∈ Icc a b := by
    have hab := abs_lt.mp halpha
    dsimp only [a, b]
    exact ⟨by linarith [hab.1], by linarith [hab.2]⟩
  have hparam := hbounds alpha halphaEta
  refine ⟨hparam.1, ?_⟩
  intro u hu w
  have hmass : 0 ≤ massL2 u := integral_nonneg (fun y => sq_nonneg |u y|)
  have hmassUpper : massL2 u ≤ upper := (hparam.2 u hu).2.1
  have hcAlpha : radialMassConstant N alpha ≤ C := hCbound alpha halphaIcc
  have hpot : ∀ x : Space N, x ≠ 0 →
      ‖potential (nearParameters N 2 q alpha) u x‖ ≤ C*massL2 u*‖x‖^(alpha-(N : ℝ)) := by
    intro x hx
    have hpoint := ground_potential_mass_bound (params := nearParameters N 2 q alpha)
      hN1 w hu rfl x hx
    change ‖potential (nearParameters N 2 q alpha) u x‖ ≤
      radialMassConstant N alpha*massL2 u*‖x‖^(alpha-(N : ℝ)) at hpoint
    exact hpoint.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcAlpha hmass) (Real.rpow_nonneg (norm_nonneg x) _))
  have hs := ground_support_p_eq_two w hu (rfl : (nearParameters N 2 q alpha).p = 2)
  have hRs : 0 < w.supportRadius := hs.1
  let i : Fin N := ⟨0, by omega⟩
  let theta : Space N := TfcTf000.ReflectionCenter.axis i
  have htheta : ‖theta‖ = 1 := TfcTf000.ReflectionCenter.axis_norm i
  let xR : Space N := w.supportRadius • theta
  have hxRnorm : ‖xR‖ = w.supportRadius := by
    simp only [xR, norm_smul, htheta, mul_one, Real.norm_eq_abs, abs_of_pos hRs]
  have hxRne : xR ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hxRnorm
    linarith
  have hboundary : potential (nearParameters N 2 q alpha) u xR = 1 :=
    hs.2.2.2.2.2 xR hxRnorm
  have hRmass := hpot xR hxRne
  rw [hboundary, norm_one, hxRnorm] at hRmass
  have hRmassUpper : 1 ≤ C*upper*w.supportRadius^(alpha-(N : ℝ)) :=
    hRmass.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmassUpper hC.le) (Real.rpow_nonneg hRs.le _))
  have hRpower : w.supportRadius^((N : ℝ)-alpha) ≤ C*upper := by
    have hpowpos : 0 < w.supportRadius^((N : ℝ)-alpha) := Real.rpow_pos_of_pos hRs _
    have hdiv : 1 ≤ C*upper/w.supportRadius^((N : ℝ)-alpha) := by
      simpa only [show alpha-(N : ℝ)=-((N : ℝ)-alpha) by ring,
        Real.rpow_neg hRs.le, div_eq_mul_inv] using hRmassUpper
    simpa only [one_mul] using (le_div_iff₀ hpowpos).mp hdiv
  have hRbound : w.supportRadius ≤ R := by
    by_cases hsmall : w.supportRadius ≤ 1
    · exact hsmall.trans (le_max_left _ _)
    · have hlarge : 1 ≤ w.supportRadius := (lt_of_not_ge hsmall).le
      have hpow : w.supportRadius^nu ≤ C*upper :=
        (Real.rpow_le_rpow_of_exponent_le hlarge
          (show nu ≤ (N : ℝ)-alpha by dsimp only [nu]; linarith [halphaIcc.2])).trans hRpower
      have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hRs.le nu) hpow
        (inv_nonneg.mpr hnu.le)
      have hRadius : w.supportRadius ≤ (C*upper)^(1/nu) := by
        simpa only [one_div, Real.rpow_rpow_inv hRs.le hnu.ne'] using hroot
      exact hRadius.trans (le_max_right _ _)
  refine ⟨hpot, hRbound, ?_, ?_, ?_⟩
  · have houtside : ∀ᵐ x ∂lebesgue N,
        x ∉ Metric.ball (0 : Space N) w.supportRadius → u x = 0 := by
      exact hs.2.2.2.1
    filter_upwards [houtside] with x hx hxR
    apply hx
    have hge : w.supportRadius ≤ ‖x‖ := hRbound.trans hxR
    intro hxball
    have hlt : ‖x‖ < w.supportRadius := by
      simpa only [Metric.mem_ball, dist_zero_right] using hxball
    exact (not_lt_of_ge hge) hlt
  · intro x hx
    exact plasmaDensity_zero_exterior (params := nearParameters N 2 q alpha) w (hRbound.trans hx)
  · intro x hx
    exact ((ground_potential_gt_one_iff w hu rfl x).mp hx).trans_le hRbound

end TfcTf000.P2NearNewtonSupport
end
end


section

/-!
# Uniform original p2 potential and square-density caps near Newton

F046 / TF009, original all-ground-state-compactness Section6. The already
proved all-admissible-p high-value equation test and strictly positive
finite power gain pay a parameter-uniform supercritical u moment. Only
the two original neighborhood consumers are adapted to p2. The physical
Gamma near/far row bounds then give the literal uniform potential and
density caps. No selected family, supplied cap, radiality, support,
Newton anchor, existence or capture is assumed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace TfcTf000.P2NearNewtonUniformBounds
open TfcTf000.SolutionRegularity TfcTf000.NearNewtonParameters

/-- One fixed supercritical power and bound precede every parameter and
original full-real own-P ground in the closed two-sided interval. -/
theorem exists_original_ground_supercritical_power_window {N : ℕ} {q : ℝ}
    (hN : 3 ≤ N) (hqLower : 4*(N : ℝ)/((N : ℝ)+2) < q) (hqUpper : q < 4) :
    ∃ epsilon s M : ℝ, 0 < epsilon ∧ epsilon < 2 ∧ 0 ≤ M ∧
      (N : ℝ)*2/(2-epsilon) < s ∧
      ∀ alpha ∈ Icc (2-epsilon) (2+epsilon),
        (nearParameters N 2 q alpha).IsAdmissible ∧
        ∀ u : Profile N, IsGroundState (nearParameters N 2 q alpha) u →
          Integrable (absPow s u) (lebesgue N) ∧ localLq s u ≤ M := by
  obtain ⟨epsilon0, lower, U, hepsilon0, hlower, hU, hcommon⟩ :=
    TfcTf000.P2NearNewtonMoments.exists_ground_moment_bounds_window hN hqLower hqUpper
  let epsilon : ℝ := min (epsilon0/2) 1
  let a : ℝ := 2-epsilon
  let b : ℝ := 2+epsilon
  have hepsilon : 0 < epsilon := lt_min (half_pos hepsilon0) zero_lt_one
  have hepsilon2 : epsilon < 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hepsilon0' : epsilon < epsilon0 :=
    (min_le_left _ _).trans_lt (by linarith)
  have halphaNear : ∀ alpha ∈ Icc a b, |alpha-2| < epsilon0 := by
    intro alpha halpha
    have habs : |alpha-2| ≤ epsilon := abs_le.mpr ⟨by dsimp [a] at halpha; linarith [halpha.1],
      by dsimp [b] at halpha; linarith [halpha.2]⟩
    exact habs.trans_lt hepsilon0'
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hpa : (nearParameters N 2 q a).IsAdmissible :=
    (hcommon a (halphaNear a ⟨le_rfl, hab⟩)).1
  have hpb : (nearParameters N 2 q b).IsAdmissible :=
    (hcommon b (halphaNear b ⟨hab, le_rfl⟩)).1
  have ha0 : 0 < a := hpa.alpha_pos
  have hbN : b < (N : ℝ) := hpb.alpha_lt_N
  have hN1 : 1 ≤ N := by omega
  have hdomain (alpha : ℝ) (halpha : alpha ∈ Icc a b) :
      (nearParameters N 2 q alpha).IsAdmissible := (hcommon alpha (halphaNear alpha halpha)).1
  have hmass (alpha : ℝ) (halpha : alpha ∈ Icc a b) (u : Profile N)
      (hu : IsGroundState (nearParameters N 2 q alpha) u) : massL2 u ≤ U :=
    ((hcommon alpha (halphaNear alpha halpha)).2 u hu).2.1
  have hlocal (alpha : ℝ) (halpha : alpha ∈ Icc a b) (u : Profile N)
      (hu : IsGroundState (nearParameters N 2 q alpha) u) : localLq q u ≤ U :=
    ((hcommon alpha (halphaNear alpha halpha)).2 u hu).2.2.2.1
  obtain ⟨rf, tf, hrf, htf, hbf, hlof, hhif, hfarMargin⟩ := exists_far_exponents hpb
  obtain ⟨Mf, hMf, hfarKernel⟩ := TfcTf000.NearNewtonUniformRegularity.exists_far_kernel_power_bound
    hN1 ha0 hab hbN (zero_lt_one.trans htf) hfarMargin
  let C : ℝ := Mf/tf + 2*U/rf
  have hC : 0 ≤ C := add_nonneg (div_nonneg hMf (zero_lt_one.trans htf).le)
    (div_nonneg (mul_nonneg (by norm_num) hU.le) (zero_lt_one.trans hrf).le)
  have hfar : ∀ alpha ∈ Icc a b, ∀ u : Profile N,
      IsGroundState (nearParameters N 2 q alpha) u →
      ∀ x : Space N, Integrable (fun y => rieszFarKernel N alpha (x-y)*absPow 2 u y) (lebesgue N) ∧
        |kernelPotential (rieszFarKernel N alpha) (absPow 2 u) x| ≤ C := by
    intro alpha halpha u hu x
    have had : AdmissibleFunction (nearParameters N 2 q alpha) u := hu.isPohozaevCompetitor.1
    have hrho : MemLp (absPow 2 u) (ENNReal.ofReal rf) (lebesgue N) :=
      had.density_memLp (hdomain alpha halpha) (zero_lt_one.trans hrf) hlof hhif
    have hpower : localLq (2*rf) u ≤ massL2 u + localLq q u :=
      TfcTf000.NearNewtonUniformRegularity.intermediate_power_le had.1 had.2 hlof hhif
    have hmoment : localLq (2*rf) u ≤ 2*U :=
      hpower.trans (by linarith [hmass alpha halpha u hu, hlocal alpha halpha u hu])
    have hRhoMoment : localLq rf (absPow 2 u) = localLq (2*rf) u :=
      NearNewtonDensityConvergence.density_moment_eq 2 rf u
    obtain ⟨hrow, hbound⟩ := TfcTf000.NearNewtonUniformRegularity.convolution_row_power_bound htf hrf hbf
      (hfarKernel alpha halpha).1 hrho x
    refine ⟨hrow, hbound.trans ?_⟩
    rw [hRhoMoment]
    exact add_le_add
      (div_le_div_of_nonneg_right (hfarKernel alpha halpha).2 (zero_lt_one.trans htf).le)
      (div_le_div_of_nonneg_right hmoment (zero_lt_one.trans hrf).le)
  let P : ℝ → Prop := fun s => ∃ M : ℝ, 0 ≤ M ∧ ∀ alpha ∈ Icc a b,
    ∀ u : Profile N, IsGroundState (nearParameters N 2 q alpha) u →
      Integrable (absPow s u) (lebesgue N) ∧ localLq s u ≤ M
  have hPq : P q := by
    refine ⟨U, hU.le, fun alpha halpha u hu => ?_⟩
    exact ⟨hu.isPohozaevCompetitor.1.localLq_integrable (hdomain alpha halpha).q_pos,
      hlocal alpha halpha u hu⟩
  have hgain (s : ℝ) (hs : q ≤ s) (hsc : s ≤ (N : ℝ)*2/a) (hPs : P s) :
      ∃ snew : ℝ, s + upperIncrement (nearParameters N 2 q a) ≤ snew ∧ P snew := by
    obtain ⟨M, hM, hinput⟩ := hPs
    obtain ⟨test, t, htest, htests, hps, hd, ht, hb, hnear, hinc⟩ := upper_step_exponents hpa hs hsc
    obtain ⟨Mk, hMk, hkernel⟩ := TfcTf000.NearNewtonUniformRegularity.exists_near_kernel_power_bound hN1 ha0 hab hbN (zero_lt_one.trans ht) hnear
    let Mnew : ℝ := M*M + 2*Mk*M + C*M + U
    have hMnew : 0 ≤ Mnew := by dsimp only [Mnew]; positivity
    refine ⟨q-2+test, hinc, Mnew, hMnew, ?_⟩
    intro alpha halpha u hu
    have hI := hinput alpha halpha u hu
    have hmargin : ((N : ℝ)-alpha)*t < (N : ℝ) :=
      (mul_le_mul_of_nonneg_right (sub_le_sub_left halpha.1 _) (zero_lt_one.trans ht).le).trans_lt hnear
    have hstep := TfcTf000.NearNewtonUniformRegularity.high_power_moment_bound (hdomain alpha halpha) hu.isSolution
      htest htests hps hd ht hb hmargin hI.1 hC (hfar alpha halpha u hu)
    dsimp only [nearParameters] at hstep
    refine ⟨hstep.1, hstep.2.trans ?_⟩
    have hMom0 : 0 ≤ localLq s u := TfcTf000.localLq_nonneg _ _
    have hsq := mul_le_mul hI.2 hI.2 hMom0 hM
    have hprod := mul_le_mul (hkernel alpha halpha).2 hI.2 hMom0 hMk
    have hCM := mul_le_mul_of_nonneg_left hI.2 hC
    dsimp only [Mnew]
    nlinarith [hmass alpha halpha u hu]
  have hex : ∃ s : ℝ, (N : ℝ)*2/a < s ∧ P s := by
    by_contra h
    have hbound : ∀ s : ℝ, P s → s ≤ (N : ℝ)*2/a := by
      intro s hPs
      by_contra hs
      exact h ⟨s, lt_of_not_ge hs, hPs⟩
    have hdelta := upperIncrement_pos hpa
    have hseq : ∀ n : ℕ, ∃ s : ℝ, q+(n : ℝ)*upperIncrement (nearParameters N 2 q a) ≤ s ∧ P s := by
      intro n
      induction n with
      | zero => exact ⟨q, by simp, hPq⟩
      | succ n ih =>
        obtain ⟨s, hs, hPs⟩ := ih
        have hqs : q ≤ s := by
          have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith
        obtain ⟨snew, hinc, hPnew⟩ := hgain s hqs (hbound s hPs) hPs
        refine ⟨snew, ?_, hPnew⟩
        push_cast
        nlinarith
    obtain ⟨n, hn⟩ := exists_nat_gt (((N : ℝ)*2/a-q)/upperIncrement (nearParameters N 2 q a))
    obtain ⟨s, hs, hPs⟩ := hseq n
    have hlarge := (div_lt_iff₀ hdelta).1 hn
    linarith [hbound s hPs]
  obtain ⟨s, hs, M, hM, hinput⟩ := hex
  refine ⟨epsilon, s, M, hepsilon, hepsilon2, hM, hs, ?_⟩
  intro alpha halpha
  exact ⟨hdomain alpha halpha, hinput alpha halpha⟩

/-- The actual Section6 uniform potential and square-density cap.
All constants precede every alpha and every original full-real own-P ground. -/
theorem exists_original_ground_uniform_sup_window {N : ℕ} {q : ℝ}
    (hN : 3 ≤ N) (hqLower : 4*(N : ℝ)/((N : ℝ)+2) < q) (hqUpper : q < 4) :
    ∃ epsilon CV Crho : ℝ, 0 < epsilon ∧ 0 ≤ CV ∧ 0 ≤ Crho ∧
      ∀ alpha : ℝ, |alpha-2| < epsilon →
        (nearParameters N 2 q alpha).IsAdmissible ∧
        ∀ u : Profile N, IsGroundState (nearParameters N 2 q alpha) u →
          (∀ x : Space N, |potential (nearParameters N 2 q alpha) u x| ≤ CV) ∧
          (∀ᵐ x ∂lebesgue N, ‖absPow 2 u x‖ ≤ Crho) := by
  obtain ⟨epsilonS, s, Ms, hepsilonS, hepsilonS2, hMs, hs, hinput⟩ :=
    exists_original_ground_supercritical_power_window hN hqLower hqUpper
  obtain ⟨epsilonG, lower, U, hepsilonG, hlower, hU, hcommon⟩ :=
    TfcTf000.P2NearNewtonMoments.exists_ground_moment_bounds_window hN hqLower hqUpper
  let a : ℝ := 2-epsilonS
  let b : ℝ := 2+epsilonS
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hpa : (nearParameters N 2 q a).IsAdmissible := (hinput a ⟨le_rfl, hab⟩).1
  have hpb : (nearParameters N 2 q b).IsAdmissible := (hinput b ⟨hab, le_rfl⟩).1
  have ha0 : 0 < a := hpa.alpha_pos
  have hbN : b < (N : ℝ) := hpb.alpha_lt_N
  have hp0 : 0 < (2 : ℝ) := hpa.p_pos
  have hqmp : 0 < q-2 := sub_pos.mpr hpa.q_gt_p
  have hcritp : 2 < (N : ℝ)*2/a := by
    apply (lt_div_iff₀ ha0).2
    nlinarith [hpa.alpha_lt_N]
  have hsp : 2 < s := hcritp.trans hs
  have hs0 : 0 < s := hp0.trans hsp
  have hden : 0 < s-2 := sub_pos.mpr hsp
  let rn : ℝ := s/2
  let tn : ℝ := s/(s-2)
  have hrn : 1 < rn := by dsimp only [rn]; exact (lt_div_iff₀ hp0).2 (by linarith)
  have htn : 1 < tn := by dsimp only [tn]; exact (lt_div_iff₀ hden).2 (by linarith)
  have hbn : 1/tn+1/rn=1 := by
    dsimp only [tn, rn]
    field_simp [hs0.ne', hp0.ne', hden.ne'] <;> ring
  have hnear : ((N : ℝ)-a)*tn < (N : ℝ) := by
    dsimp only [tn]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hden).2
    have hstrict := (div_lt_iff₀ ha0).1 hs
    nlinarith
  have hN1 : 1 ≤ N := by omega
  obtain ⟨Mn, hMn, hnearKernel⟩ := TfcTf000.NearNewtonUniformRegularity.exists_near_kernel_power_bound
    hN1 ha0 hab hbN (zero_lt_one.trans htn) hnear
  obtain ⟨rf, tf, hrf, htf, hbf, hlof, hhif, hfarMargin⟩ := exists_far_exponents hpb
  obtain ⟨Mf, hMf, hfarKernel⟩ := TfcTf000.NearNewtonUniformRegularity.exists_far_kernel_power_bound
    hN1 ha0 hab hbN (zero_lt_one.trans htf) hfarMargin
  let epsilon : ℝ := min epsilonS epsilonG
  have hepsilon : 0 < epsilon := lt_min hepsilonS hepsilonG
  let CV : ℝ := Mn/tn + Ms/rn + (Mf/tf+2*U/rf)
  have hCV : 0 ≤ CV := add_nonneg
    (add_nonneg (div_nonneg hMn (zero_lt_one.trans htn).le)
      (div_nonneg hMs (zero_lt_one.trans hrn).le))
    (add_nonneg (div_nonneg hMf (zero_lt_one.trans htf).le)
      (div_nonneg (mul_nonneg (by norm_num) hU.le) (zero_lt_one.trans hrf).le))
  let Crho : ℝ := CV ^ (2/(q-2))
  have hCrho : 0 ≤ Crho := Real.rpow_nonneg hCV _
  refine ⟨epsilon, CV, Crho, hepsilon, hCV, hCrho, ?_⟩
  intro alpha halpha
  have hsmallS : |alpha-2| < epsilonS := halpha.trans_le (min_le_left _ _)
  have hsmallG : |alpha-2| < epsilonG := halpha.trans_le (min_le_right _ _)
  have halphaI : alpha ∈ Icc a b := by
    have ha := (abs_lt.mp hsmallS).1
    have hb := (abs_lt.mp hsmallS).2
    dsimp only [a, b]
    exact ⟨by linarith, by linarith⟩
  have had := (hinput alpha halphaI).1
  refine ⟨had, ?_⟩
  intro u hu
  have huad : AdmissibleFunction (nearParameters N 2 q alpha) u := hu.isPohozaevCompetitor.1
  have hI := (hinput alpha halphaI).2 u hu
  have hcommonU := (hcommon alpha hsmallG).2 u hu
  have hAu : massL2 u ≤ U := hcommonU.2.1
  have hBu : localLq q u ≤ U := hcommonU.2.2.2.1
  have heP : 2*rn=s := by dsimp only [rn]; exact mul_div_cancel₀ s hp0.ne'
  have hIn : Integrable (absPow (2*rn) u) (lebesgue N) := by simpa only [heP] using hI.1
  have hRhon := absPow_memLp huad.1.aestronglyMeasurable (zero_lt_one.trans hrn) hIn
  have hRhoN : localLq rn (absPow 2 u)=localLq s u := by
    simpa only [heP] using NearNewtonDensityConvergence.density_moment_eq 2 rn u
  have hRhof : MemLp (absPow 2 u) (ENNReal.ofReal rf) (lebesgue N) :=
    huad.density_memLp had (zero_lt_one.trans hrf) hlof hhif
  have hRhoF : localLq rf (absPow 2 u)=localLq (2*rf) u :=
    NearNewtonDensityConvergence.density_moment_eq 2 rf u
  have hPowerF : localLq (2*rf) u ≤ massL2 u + localLq q u :=
    TfcTf000.NearNewtonUniformRegularity.intermediate_power_le huad.1 huad.2 hlof hhif
  have hMomentF : localLq (2*rf) u ≤ 2*U := hPowerF.trans (by linarith)
  have hVbound : ∀ x : Space N, |potential (nearParameters N 2 q alpha) u x| ≤ CV := by
    intro x
    obtain ⟨hn, hnBound⟩ := TfcTf000.NearNewtonUniformRegularity.convolution_row_power_bound htn hrn hbn
      (hnearKernel alpha halphaI).1 hRhon x
    obtain ⟨hf, hfBound⟩ := TfcTf000.NearNewtonUniformRegularity.convolution_row_power_bound htf hrf hbf
      (hfarKernel alpha halphaI).1 hRhof x
    rw [hRhoN] at hnBound
    rw [hRhoF] at hfBound
    have hnCap : |kernelPotential (rieszNearKernel N alpha) (absPow 2 u) x| ≤ Mn/tn+Ms/rn :=
      hnBound.trans (add_le_add
        (div_le_div_of_nonneg_right (hnearKernel alpha halphaI).2 (zero_lt_one.trans htn).le)
        (div_le_div_of_nonneg_right hI.2 (zero_lt_one.trans hrn).le))
    have hfCap : |kernelPotential (rieszFarKernel N alpha) (absPow 2 u) x| ≤ Mf/tf+2*U/rf :=
      hfBound.trans (add_le_add
        (div_le_div_of_nonneg_right (hfarKernel alpha halphaI).2 (zero_lt_one.trans htf).le)
        (div_le_div_of_nonneg_right hMomentF (zero_lt_one.trans hrf).le))
    rw [potential_eq_split (params := nearParameters N 2 q alpha) (u := u) hn hf]
    exact (abs_add_le _ _).trans (add_le_add hnCap hfCap)
  refine ⟨hVbound, ?_⟩
  filter_upwards [hu.isSolution.2.1, hu.isSolution.2.2.2] with x hxnn hxeq
  change 0 ≤ u x at hxnn
  by_cases hx0 : u x = 0
  · simpa only [absPow, hx0, abs_zero, Real.zero_rpow hp0.ne', norm_zero] using hCrho
  · have hux : 0 < u x := lt_of_le_of_ne hxnn (Ne.symm hx0)
    have hV := RadialBoundary.boundaryNonlinearity_of_equation hux hxeq
    have hpower : u x ^ (q-2) ≤ CV := by
      have hbnd : u x ^ (q-2) ≤ potential (nearParameters N 2 q alpha) u x := by
        rw [hV, BoundaryScalar.boundaryNonlinearity]
        exact le_add_of_nonneg_left (Real.rpow_nonneg hux.le _)
      exact hbnd.trans ((le_abs_self _).trans (hVbound x))
    have hExp : 0 ≤ 2/(q-2) := (div_pos hp0 hqmp).le
    have he : (q-2)*(2/(q-2))=2 := mul_div_cancel₀ 2 hqmp.ne'
    have hbnd := Real.rpow_le_rpow (Real.rpow_nonneg hux.le _) hpower hExp
    simpa only [Crho, absPow, Real.norm_eq_abs, abs_of_nonneg hxnn,
      abs_of_nonneg (Real.rpow_nonneg hxnn _), ← Real.rpow_mul hxnn, he] using hbnd

end TfcTf000.P2NearNewtonUniformBounds
end
end


section

/-!
# Same-subsequence original p2 potential convergence and Newton equation

F046 / TF009, source Section7 and equation (8.1). The actual common support
and uniform original cap pay a supercritical density envelope. The already
proved square-density L1 error is reused directly. Imported generic signed
Gamma-kernel convergence and weighted power-tail convergence then apply on
the SAME original-ground subsequence before every weaker weight. The limit
solves the full original equation, including its zero set. Newton minimum,
identification, existence and final every-ground capture remain separate.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace TfcTf000.P2NearNewtonPotentialConvergence
open TfcTf000.NearNewtonParameters TfcTf000.NearNewtonGroundMoments TfcTf000.RadialBoundary
  TfcTf000.NearNewtonRieszDecay TfcTf000.PotentialRegularity TfcTf000.AlphaZero

/-- Actual compact original densities pay a parameter-uniform integrable
power envelope and the sharp all-point potential tail. No radius or cap is
an assumption: both are consumed from the original-ground producers. -/
theorem exists_original_ground_uniform_density_and_kernel_decay_window
    {N : ℕ} {q : ℝ} (hN : 3 ≤ N)
    (hqLower : 4*(N : ℝ)/((N : ℝ)+2) < q) (hqUpper : q < 4) :
    ∃ epsilon Mrho MV gamma : ℝ, 0 < epsilon ∧ epsilon < 2 ∧
      2+epsilon < (N : ℝ) ∧ 0 ≤ Mrho ∧ 0 ≤ MV ∧ (N : ℝ) < gamma ∧
      ∀ alpha : ℝ, |alpha-2| < epsilon →
        (nearParameters N 2 q alpha).IsAdmissible ∧
        ∀ u : Profile N, IsGroundState (nearParameters N 2 q alpha) u →
          WeakRadialWitness u →
          (∀ᵐ x ∂lebesgue N, ‖absPow 2 u x‖ ≤ Mrho*decay gamma x) ∧
          Integrable (absPow 2 u) (lebesgue N) ∧
          (∫ x, ‖absPow 2 u x‖ ∂lebesgue N) ≤ Mrho*decayMass N gamma ∧
          ∀ x : Space N,
            |potential (nearParameters N 2 q alpha) u x| ≤
              MV*(1+‖x‖) ^ (alpha-(N : ℝ)) := by
  obtain ⟨epsilonU, CV, Crho, hepsilonU, hCV, hCrho, hcap⟩ :=
    TfcTf000.P2NearNewtonUniformBounds.exists_original_ground_uniform_sup_window
      hN hqLower hqUpper
  obtain ⟨epsilonR, CS, R, hepsilonR, hCS, hR, hsupport⟩ :=
    TfcTf000.P2NearNewtonSupport.exists_ground_support_radius_bound_window
      hN hqLower hqUpper
  have hN1 : 1 ≤ N := by omega
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  let epsilon : ℝ := min (min (epsilonU/2) (epsilonR/2))
    (min 1 (((N : ℝ)-2)/2))
  have hepsilon : 0 < epsilon := lt_min
    (lt_min (half_pos hepsilonU) (half_pos hepsilonR))
    (lt_min zero_lt_one (by linarith))
  have hepsilon2 : epsilon < 2 :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have hepsilonN : 2+epsilon < (N : ℝ) := by
    have hsmall : epsilon ≤ ((N : ℝ)-2)/2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hepsilonU' : epsilon < epsilonU :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hepsilonR' : epsilon < epsilonR :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  let gamma : ℝ := (N : ℝ)+1
  have hgamma : (N : ℝ) < gamma := by dsimp only [gamma]; linarith
  have hgamma0 : 0 ≤ gamma := (Nat.cast_nonneg N).trans hgamma.le
  let Mrho : ℝ := Crho*(1+R)^gamma
  have hRbase : 0 < (1 : ℝ)+R := by linarith
  have hMrho : 0 ≤ Mrho := mul_nonneg hCrho (Real.rpow_nonneg hRbase.le _)
  let a : ℝ := 2-epsilon
  let b : ℝ := 2+epsilon
  have ha : 0 < a := by dsimp only [a]; linarith
  obtain ⟨C, hC, hrow⟩ :=
    TfcTf000.NearNewtonPowerConvolution.densityPotential_uniform_supercritical_decay_ae
      hN1 ha hepsilonN hgamma
  refine ⟨epsilon, Mrho, Mrho*C, gamma, hepsilon, hepsilon2, hepsilonN,
    hMrho, mul_nonneg hMrho hC, hgamma, ?_⟩
  intro alpha halpha
  have hsmallU : |alpha-2| < epsilonU := halpha.trans hepsilonU'
  have hsmallR : |alpha-2| < epsilonR := halpha.trans hepsilonR'
  have had := (hcap alpha hsmallU).1
  have haI : alpha ∈ Icc a b := by
    obtain ⟨hl, hr⟩ := abs_lt.mp halpha
    dsimp only [a, b]
    exact ⟨by linarith, by linarith⟩
  refine ⟨had, ?_⟩
  intro u hu w
  have hbounded : ∀ᵐ x ∂lebesgue N, ‖absPow 2 u x‖ ≤ Crho :=
    ((hcap alpha hsmallU).2 u hu).2
  have hzero : ∀ᵐ x ∂lebesgue N, R ≤ ‖x‖ → u x = 0 :=
    ((hsupport alpha hsmallR).2 u hu w).2.2.1
  have hb : ∀ᵐ x ∂lebesgue N, ‖absPow 2 u x‖ ≤ Mrho*decay gamma x := by
    filter_upwards [hbounded, hzero] with x hx hz
    by_cases hxr : R ≤ ‖x‖
    · have hx0 : u x = 0 := hz hxr
      simpa only [absPow, hx0, abs_zero,
        Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0), norm_zero] using
        mul_nonneg hMrho (decay_pos gamma x).le
    · have hxR : ‖x‖ ≤ R := (lt_of_not_ge hxr).le
      have hxbase : 0 < (1 : ℝ)+‖x‖ := by positivity
      have hbasele : (1 : ℝ)+‖x‖ ≤ (1 : ℝ)+R := by linarith
      have hpower : (1+‖x‖)^gamma ≤ (1+R)^gamma :=
        Real.rpow_le_rpow hxbase.le hbasele hgamma0
      have hunit : 1 ≤ (1+R)^gamma*(1+‖x‖)^(-gamma) := by
        calc
          (1 : ℝ) = (1+‖x‖)^gamma*(1+‖x‖)^(-gamma) := by
            rw [← Real.rpow_add hxbase, add_neg_cancel, Real.rpow_zero]
          _ ≤ (1+R)^gamma*(1+‖x‖)^(-gamma) :=
            mul_le_mul_of_nonneg_right hpower (Real.rpow_nonneg hxbase.le _)
      calc
        _ ≤ Crho := hx
        _ = Crho*1 := by ring
        _ ≤ Crho*((1+R)^gamma*(1+‖x‖)^(-gamma)) :=
          mul_le_mul_of_nonneg_left hunit hCrho
        _ = Mrho*decay gamma x := by dsimp only [Mrho, decay]; ring
  have hi : Integrable (absPow 2 u) (lebesgue N) :=
    hu.isSolution.density_integrable had
  have hL1 : (∫ x, ‖absPow 2 u x‖ ∂lebesgue N) ≤ Mrho*decayMass N gamma := by
    calc
      _ ≤ ∫ x, Mrho*decay gamma x ∂lebesgue N :=
        integral_mono_ae hi.norm ((decay_integrable hN1 hgamma).const_mul Mrho) hb
      _ = Mrho*decayMass N gamma := by simp only [decayMass, integral_const_mul]
  refine ⟨hb, hi, hL1, ?_⟩
  intro x
  change |TfcTf000.SmallSetInteraction.densityPotential N alpha (absPow 2 u) x| ≤ _
  rw [← Real.norm_eq_abs]
  exact (hrow alpha haI Mrho hMrho (absPow 2 u) hi.aestronglyMeasurable hb x).2

/-- One extracted original-ground subsequence pays the actual Newton equation,
global potential convergence, and every weaker weighted convergence. -/
theorem original_ground_potential_convergence_subsequence {N : ℕ} {q : ℝ}
    (hN : 3 ≤ N) (hqLower : 4*(N : ℝ)/((N : ℝ)+2) < q) (hqUpper : q < 4)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N 2 q (alpha n)) (u n))
    (w : ∀ n, WeakRadialWitness (u n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ v : Profile N,
      ∃ wv : WeakRadialWitness v,
        IsSolution (nearParameters N 2 q 2) v ∧
        (∀ᵐ x ∂lebesgue N,
          Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x))) ∧
        massL2 v = commonMass N 2 q 2 ∧ localLq q v = commonLocal N 2 q 2 ∧
        interaction (nearParameters N 2 q 2) v = commonInteraction N 2 q 2 ∧
        Tendsto (fun n => massL2 (u (sigma n)-v)) atTop (𝓝 (0 : ℝ)) ∧
        Tendsto (fun n => localLq q (u (sigma n)-v)) atTop (𝓝 (0 : ℝ)) ∧
        Tendsto (fun n => eLpNorm (u (sigma n)-v) 2 (lebesgue N))
          atTop (𝓝 (0 : ℝ≥0∞)) ∧
        Tendsto (fun n => eLpNorm (u (sigma n)-v) (ENNReal.ofReal q) (lebesgue N))
          atTop (𝓝 (0 : ℝ≥0∞)) ∧
        Integrable (absPow 2 v) (lebesgue N) ∧
        Tendsto (fun n => ∫ x, ‖absPow 2 (u (sigma n)) x-absPow 2 v x‖ ∂lebesgue N)
          atTop (𝓝 (0 : ℝ)) ∧
        (∀ eta > 0, ∀ᶠ n in atTop, ∀ x : Space N,
          |potential (nearParameters N 2 q (alpha (sigma n))) (u (sigma n)) x -
            potential (nearParameters N 2 q 2) v x| < eta) ∧
        (∃ MV : ℝ, 0 ≤ MV ∧ ∀ x : Space N,
          |potential (nearParameters N 2 q 2) v x| ≤ MV*(1+‖x‖)^((2 : ℝ)-(N : ℝ))) ∧
        (∀ s : ℝ, 0 ≤ s → s < (N : ℝ)-2 →
          NearNewtonSpace.PhysicalClass s (potential (nearParameters N 2 q 2) v) ∧
          ∀ eta > 0, ∀ᶠ n in atTop, ∀ x : Space N,
            NearNewtonSpace.weight s x *
              |potential (nearParameters N 2 q (alpha (sigma n))) (u (sigma n)) x -
                potential (nearParameters N 2 q 2) v x| < eta) := by
  obtain ⟨epsilon0, weight0, hepsilon0, hweight0, hweightN, hadm0⟩ :=
    TfcTf000.P2NearNewtonParameters.exists_fixed_weight_window hN hqLower
  have hp0 : (nearParameters N 2 q 2).IsAdmissible :=
    (hadm0 2 (by simpa only [sub_self, abs_zero] using hepsilon0)).1
  have hp1 : (1 : ℝ) < 2 := by norm_num
  have hq1 : (1 : ℝ) < q := (by norm_num : (1 : ℝ)<2).trans hp0.q_gt_two
  have hN1 : 1 ≤ N := by omega
  obtain ⟨sigma, hsigma, v, wv, hvnn, hvnz, hvmeas, hpoint, hvad,
    hA, hB, hD, herr2, herrq, hLp2, hLpq, hDensity1, hDensityLp1⟩ :=
    TfcTf000.P2NearNewtonCompactness.original_ground_no_loss_subsequence
      hN hqLower hqUpper halpha hu w
  have haSub : Tendsto (fun n => alpha (sigma n)) atTop (𝓝 (2 : ℝ)) :=
    halpha.comp hsigma.tendsto_atTop
  have hAbs : Tendsto (fun n => |alpha (sigma n)-2|) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, abs_zero] using (haSub.sub (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 (2 : ℝ)))).abs
  obtain ⟨epsilon, Mrho, MV, gamma, hepsilon, hepsilon2, hepsilonN,
    hMrho, hMV, hgamma, hfamily⟩ :=
    exists_original_ground_uniform_density_and_kernel_decay_window
      hN hqLower hqUpper
  have hgamma0 : 0 ≤ gamma := (by positivity : (0 : ℝ)≤N).trans hgamma.le
  have hwindow : ∀ᶠ n in atTop, |alpha (sigma n)-2| < epsilon/2 :=
    hAbs.eventually (gt_mem_nhds (half_pos hepsilon))
  have hrhoBound : ∀ᶠ n in atTop, ∀ᵐ x ∂lebesgue N,
      ‖absPow 2 (u (sigma n)) x‖ ≤ Mrho*decay gamma x := by
    filter_upwards [hwindow] with n hn
    have hn' : |alpha (sigma n)-2| < epsilon := hn.trans (by linarith)
    exact ((hfamily (alpha (sigma n)) hn').2 (u (sigma n)) (hu (sigma n)) (w (sigma n))).1
  have htail : ∀ᶠ n in atTop, ∀ x : Space N,
      |potential (nearParameters N 2 q (alpha (sigma n))) (u (sigma n)) x| ≤
        MV*(1+‖x‖)^(alpha (sigma n)-(N : ℝ)) := by
    filter_upwards [hwindow] with n hn
    have hn' : |alpha (sigma n)-2| < epsilon := hn.trans (by linarith)
    exact ((hfamily (alpha (sigma n)) hn').2 (u (sigma n)) (hu (sigma n)) (w (sigma n))).2.2.2
  have hrhoInt (n : ℕ) : Integrable (absPow 2 (u (sigma n))) (lebesgue N) :=
    (hu (sigma n)).isSolution.density_integrable (hu (sigma n)).isAdmissible
  have hvRhoInt : Integrable (absPow 2 v) (lebesgue N) := by
    change Integrable (fun x => |v x| ^ (2 : ℝ)) (lebesgue N)
    have hmassI : Integrable (fun x : Space N => |v x| ^ (2 : ℕ)) (lebesgue N) :=
      hvad.massL2_integrable
    simpa only [Real.rpow_two] using hmassI
  have hL1 : Tendsto (fun n => ∫ x,
      ‖absPow 2 (u (sigma n)) x-absPow 2 v x‖ ∂lebesgue N)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [localLq, absPow, Real.rpow_one, Real.norm_eq_abs,
      Pi.sub_apply] using hDensity1
  have hRhoPoint : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => absPow 2 (u (sigma n)) x)
        atTop (𝓝 (absPow 2 v x)) := by
    filter_upwards [hpoint] with x hx
    exact hx.abs.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 2))
  have hRhoAll : ∀ᵐ x ∂lebesgue N, ∀ n : ℕ,
      |alpha (sigma n)-2| < epsilon →
        ‖absPow 2 (u (sigma n)) x‖ ≤ Mrho*decay gamma x := by
    apply ae_all_iff.mpr
    intro n
    by_cases hn : |alpha (sigma n)-2| < epsilon
    · exact (((hfamily (alpha (sigma n)) hn).2 (u (sigma n))
        (hu (sigma n)) (w (sigma n))).1).mono fun x hx _ => hx
    · exact Eventually.of_forall fun _ hx => False.elim (hn hx)
  have hvRhoBound : ∀ᵐ x ∂lebesgue N, ‖absPow 2 v x‖ ≤ Mrho*decay gamma x := by
    filter_upwards [hRhoPoint, hRhoAll] with x hx hbound
    apply le_of_tendsto hx.norm
    exact hwindow.mono fun n hn => hbound n (hn.trans (by linarith))
  have hrhoCap : ∀ᶠ n in atTop, ∀ᵐ x ∂lebesgue N,
      ‖absPow 2 (u (sigma n)) x‖ ≤ Mrho := by
    filter_upwards [hrhoBound] with n hn
    filter_upwards [hn] with x hx
    exact hx.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (decay_le_one hgamma0 x) hMrho)
  have hvRhoCap : ∀ᵐ x ∂lebesgue N, ‖absPow 2 v x‖ ≤ Mrho := by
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
      |potential (nearParameters N 2 q (alpha (sigma n))) (u (sigma n)) x -
        potential (nearParameters N 2 q 2) v x| < eta :=
    TfcTf000.NearNewtonPotentialConvergence.densityPotential_uniform_convergence hN1 ha hac hce heb hbN h2I hMrho
      haSub hI hrhoInt hvRhoInt hrhoCap hvRhoCap hL1
  have hPotPoint (x : Space N) :
      Tendsto (fun n => potential (nearParameters N 2 q (alpha (sigma n))) (u (sigma n)) x)
        atTop (𝓝 (potential (nearParameters N 2 q 2) v x)) := by
    apply Metric.tendsto_nhds.mpr
    intro eta heta
    filter_upwards [hUni eta heta] with n hn
    simpa only [Real.dist_eq] using hn x
  have hEqAll : ∀ᵐ x ∂lebesgue N, ∀ n : ℕ,
      u (sigma n) x + u (sigma n) x^(q-1) =
        potential (nearParameters N 2 q (alpha (sigma n))) (u (sigma n)) x *
          u (sigma n) x^((2 : ℝ)-1) := by
    apply ae_all_iff.mpr
    intro n
    exact (hu (sigma n)).isSolution.2.2.2
  have hvEq : SatisfiesEquation (nearParameters N 2 q 2) v := by
    filter_upwards [hpoint, hEqAll] with x hx heqx
    have hleft := hx.add (hx.rpow_const (Or.inr (sub_nonneg.mpr hq1.le)))
    have hright := (hPotPoint x).mul (hx.rpow_const (Or.inr (sub_nonneg.mpr hp1.le)))
    have hid : (fun n => u (sigma n) x+u (sigma n) x^(q-1)) =ᶠ[atTop]
        (fun n => potential (nearParameters N 2 q (alpha (sigma n))) (u (sigma n)) x *
          u (sigma n) x^((2 : ℝ)-1)) := Eventually.of_forall heqx
    exact tendsto_nhds_unique hleft (hright.congr' hid.symm)
  have hvSol : IsSolution (nearParameters N 2 q 2) v := ⟨hvad, hvnn, hvnz, hvEq⟩
  have hvTail (x : Space N) :
      |potential (nearParameters N 2 q 2) v x| ≤ MV*(1+‖x‖)^((2 : ℝ)-(N : ℝ)) := by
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
  have hW : ∀ x : Space N, |potential (nearParameters N 2 q 2) v x| ≤ MV*decay d x := by
    intro x
    exact (hvTail x).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by simp) hpow0) hMV)
  have hV : ∀ᶠ n in atTop, ∀ x : Space N,
      |potential (nearParameters N 2 q (alpha (sigma n))) (u (sigma n)) x| ≤ MV*decay d x := by
    have hAlphaUpper : ∀ᶠ n in atTop, alpha (sigma n) < bs :=
      haSub.eventually (gt_mem_nhds hbs)
    filter_upwards [htail, hAlphaUpper] with n hn hna
    intro x
    have hexp : alpha (sigma n)-(N : ℝ) ≤ -d := by dsimp only [bs] at hna; linarith
    exact (hn x).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by simp) hexp) hMV)
  have hWeight := TfcTf000.NearNewtonPotentialConvergence.weighted_uniform_convergence_of_power_tails hs hsd hMV hV hW hUni
  have hPhysical : NearNewtonSpace.PhysicalClass s (potential (nearParameters N 2 q 2) v) := by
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

end TfcTf000.P2NearNewtonPotentialConvergence
end
end
