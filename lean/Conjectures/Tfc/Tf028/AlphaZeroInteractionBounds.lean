import Conjectures.Tfc.Tf000.UniversalIntegrability
import Conjectures.Tfc.Tf028.AlphaZeroMoments
import Conjectures.Tfc.Tf028.AlphaZeroPolar
import Conjectures.Tfc.Tf028.AlphaZeroYoung
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual uniform near/far upper bound at alpha zero

F040, source Sections 3--4 and the root-approved within-source strict-branch
adaptation. Every final consumer is an original full-real own-P ground,
normalized by the actual source gauge. The far constant is the integral of
ONE fixed kernel, independent of alpha and the state. In 1<p<2 its Lt moment
is proved finite. In p>=2 the actual density L1 bound is used, including the
critical m=2/p<1 range. No HLS constant limit, interaction limit, compactness,
correlation bound or target shape is supplied as a premise.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace TfcTf000.AlphaZero

def rawFarKernel (N : ℕ) (a : ℝ) : Profile N :=
  fun x => (rieszConstant N a)⁻¹ * rieszFarKernel N a x

def farExponent (p : ℝ) : ℝ := 1 / (2 - p)

def alphaZeroWindow (N : ℕ) (p : ℝ) : ℝ := (N : ℝ) * min 1 (p - 1) / 2

def farCost (N : ℕ) (p a : ℝ) : ℝ :=
  if p < 2 then (∫ x, |rawFarKernel N a x| ^ farExponent p ∂lebesgue N) ^
    (1 / farExponent p) else 4

theorem alphaZeroWindow_pos {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) :
    0 < alphaZeroWindow N p := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  exact half_pos (mul_pos hn (lt_min zero_lt_one (sub_pos.mpr hp)))

theorem alphaZeroWindow_lt_N {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) :
    alphaZeroWindow N p < (N : ℝ) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hle := mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) (p - 1)) hn.le
  unfold alphaZeroWindow
  nlinarith

theorem alphaZeroWindow_lt_critical {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) :
    alphaZeroWindow N p < (N : ℝ) * (p - 1) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hpos := mul_pos hn (sub_pos.mpr hp)
  have hle := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) (p - 1)) hn.le
  unfold alphaZeroWindow
  nlinarith

private theorem farKernel_norm_le_coefficient {N : ℕ} {a : ℝ}
    (ha : 0 < a) (haN : a < (N : ℝ)) (x : Space N) :
    |rieszFarKernel N a x| ≤ rieszConstant N a := by
  by_cases hx : x ∈ Metric.ball (0 : Space N) 1
  · have hxc : x ∉ (Metric.ball (0 : Space N) 1)ᶜ := not_not.mpr hx
    simpa only [rieszFarKernel, indicator_of_notMem hxc, abs_zero]
      using (rieszConstant_pos ha haN).le
  · have hn : 1 ≤ ‖x‖ := by
      have hnot : ¬ ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
      exact le_of_not_gt hnot
    have hpow := Real.rpow_le_rpow_of_exponent_le hn (sub_nonpos.mpr haN.le)
    rw [Real.rpow_zero] at hpow
    have hxc : x ∈ (Metric.ball (0 : Space N) 1)ᶜ := hx
    rw [rieszFarKernel, indicator_of_mem hxc, ← Real.norm_eq_abs, norm_rieszKernel ha haN]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (rieszConstant_pos ha haN).le

theorem farKernel_le_fixed_raw {N : ℕ} {alpha a : ℝ}
    (ha : 0 < a) (haN : a < (N : ℝ)) (halpha : 0 < alpha)
    (halphaa : alpha ≤ a) (x : Space N) :
    |rieszFarKernel N alpha x| ≤ rieszConstant N alpha * |rawFarKernel N a x| := by
  have halphaN : alpha < (N : ℝ) := halphaa.trans_lt haN
  have hc := rieszConstant_pos ha haN
  by_cases hx : x ∈ Metric.ball (0 : Space N) 1
  · have hxc : x ∉ (Metric.ball (0 : Space N) 1)ᶜ := not_not.mpr hx
    simp only [rieszFarKernel, indicator_of_notMem hxc, rawFarKernel, mul_zero, abs_zero, le_refl]
  · have hn : 1 ≤ ‖x‖ := by
      have hnot : ¬ ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
      exact le_of_not_gt hnot
    have hxc : x ∈ (Metric.ball (0 : Space N) 1)ᶜ := hx
    have hraw : |rawFarKernel N a x| = ‖x‖ ^ (a - (N : ℝ)) := by
      rw [rawFarKernel, abs_mul, abs_of_pos (inv_pos.mpr hc), rieszFarKernel, indicator_of_mem hxc,
        ← Real.norm_eq_abs, norm_rieszKernel ha haN]
      field_simp [hc.ne']
    rw [hraw, rieszFarKernel, indicator_of_mem hxc, ← Real.norm_eq_abs,
      norm_rieszKernel halpha halphaN]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn (sub_le_sub_right halphaa _))
      (rieszConstant_pos halpha halphaN).le

theorem rawFarKernel_memLp {N : ℕ} (hN : 1 ≤ N) {a t : ℝ}
    (ha : 0 < a) (haN : a < (N : ℝ)) (ht : 0 < t)
    (hfar : (N : ℝ) < ((N : ℝ) - a) * t) :
    MemLp (rawFarKernel N a) (ENNReal.ofReal t) (lebesgue N) :=
  (rieszFarKernel_memLp hN ha haN ht hfar).const_mul _

private theorem small_p_far_exponents {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    0 < 2 / p ∧ 1 < farExponent p ∧ 2 / (2 / p) + 1 / farExponent p = 2 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hd : 0 < 2 - p := sub_pos.mpr hp2
  refine ⟨div_pos two_pos hp0, ?_, ?_⟩
  · unfold farExponent
    rw [lt_div_iff₀ hd]
    linarith
  · unfold farExponent
    field_simp [hp0.ne', hd.ne'] <;> ring

private theorem small_p_far_condition {N : ℕ} {p a : ℝ} (hp2 : p < 2)
    (ha : a < (N : ℝ) * (p - 1)) :
    (N : ℝ) < ((N : ℝ) - a) * farExponent p := by
  unfold farExponent
  rw [mul_one_div, lt_div_iff₀ (sub_pos.mpr hp2)]
  nlinarith

/-- Actual fixed-kernel quantitative bound in the ordinary Young range. -/
theorem normalized_far_bound_of_p_lt_two {params : Parameters} (hp : params.IsAdmissible)
    {w : Profile params.N} (hw : AdmissibleFunction params w)
    (hp2 : params.p < 2) (hq : 2 * params.p ≤ params.q)
    (hA : massL2 w = 1) {a : ℝ} (ha : 0 < a) (haN : a < (params.N : ℝ))
    (hac : a < (params.N : ℝ) * (params.p - 1)) (halpha : params.alpha ≤ a) :
    |pairEnergy (rieszFarKernel params.N params.alpha) (absPow params.p w) (absPow params.p w)| ≤
      rieszConstant params.N params.alpha *
        (∫ x, |rawFarKernel params.N a x| ^ farExponent params.p ∂lebesgue params.N) ^
          (1 / farExponent params.p) := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  obtain ⟨hr, ht, hbalance⟩ := small_p_far_exponents hp.p_gt_one hp2
  have heq : params.p * (2 / params.p) = 2 := by field_simp [hp.p_pos.ne']
  have hlo : 2 ≤ params.p * (2 / params.p) := heq.ge
  have hhi : params.p * (2 / params.p) ≤ params.q := by
    rw [heq]
    exact hp.q_gt_two.le
  have hrho := hw.density_memLp hp hr hlo hhi
  have hnorm : (∫ x, |absPow params.p w x| ^ (2 / params.p) ∂lebesgue params.N) = 1 := by
    change localLq (2 / params.p) (absPow params.p w) = 1
    rw [density_m_moment hp.p_pos, hA]
  have ht0 : 0 < farExponent params.p := zero_lt_one.trans ht
  have hraw := rawFarKernel_memLp hp.1 ha haN ht0 (small_p_far_condition hp2 hac)
  have hfar := rieszFarKernel_memLp hp.1 hp.alpha_pos hp.alpha_lt_N ht0
    (small_p_far_condition hp2 (halpha.trans_lt hac))
  have hi : Integrable (pairIntegrand (rieszFarKernel params.N params.alpha)
      (absPow params.p w) (absPow params.p w))
      ((lebesgue params.N).prod (lebesgue params.N)) :=
    YoungEnergy.trilinear_integrable_of_one_lt_t hr ht hbalance hrho hrho hfar
  have hj : Integrable (pairIntegrand (rawFarKernel params.N a)
      (absPow params.p w) (absPow params.p w))
      ((lebesgue params.N).prod (lebesgue params.N)) :=
    YoungEnergy.trilinear_integrable_of_one_lt_t hr ht hbalance hrho hrho hraw
  have hc := rieszConstant_pos hp.alpha_pos hp.alpha_lt_N
  have hbound := pair_norm_integral_bound_unit_moment hr ht hbalance hrho hraw hnorm
  calc
    _ ≤ ∫ z, ‖pairIntegrand (rieszFarKernel params.N params.alpha)
        (absPow params.p w) (absPow params.p w) z‖
        ∂((lebesgue params.N).prod (lebesgue params.N)) := by
      simpa only [pairEnergy, Real.norm_eq_abs] using norm_integral_le_integral_norm
        (pairIntegrand (rieszFarKernel params.N params.alpha) (absPow params.p w) (absPow params.p w))
    _ ≤ ∫ z, rieszConstant params.N params.alpha *
        ‖pairIntegrand (rawFarKernel params.N a) (absPow params.p w) (absPow params.p w) z‖
        ∂((lebesgue params.N).prod (lebesgue params.N)) := by
      apply integral_mono_ae hi.norm (hj.norm.const_mul _)
      exact Filter.Eventually.of_forall fun z => by
        simp only [pairIntegrand, Real.norm_eq_abs, abs_mul]
        calc
          _ ≤ |absPow params.p w z.1| *
              (rieszConstant params.N params.alpha * |rawFarKernel params.N a (z.1 - z.2)|) *
                |absPow params.p w z.2| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (farKernel_le_fixed_raw ha haN hp.alpha_pos halpha _) (abs_nonneg _))
              (abs_nonneg _)
          _ = _ := by ring
    _ = rieszConstant params.N params.alpha *
        (∫ z, ‖pairIntegrand (rawFarKernel params.N a) (absPow params.p w) (absPow params.p w) z‖
          ∂((lebesgue params.N).prod (lebesgue params.N))) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound hc.le

/-- Actual m<=1 range, including p=2: L1 times a bounded far kernel. -/
theorem normalized_far_bound_of_two_le_p {params : Parameters} (hp : params.IsAdmissible)
    {w : Profile params.N} (hw : AdmissibleFunction params w) (hp2 : 2 ≤ params.p)
    (hq : 2 * params.p ≤ params.q) (hA : massL2 w = 1) (hB : localLq params.q w = 1) :
    |pairEnergy (rieszFarKernel params.N params.alpha) (absPow params.p w) (absPow params.p w)| ≤
      4 * rieszConstant params.N params.alpha := by
  obtain ⟨hrho, hI⟩ := normalized_density_L1_of_two_le_p hp hw hp2 hq hA hB
  have hc := rieszConstant_pos hp.alpha_pos hp.alpha_lt_N
  have h := pairEnergy_abs_bound_L1_bounded hrho
    (rieszFarKernel_measurable params.N params.alpha) hc.le
    (farKernel_norm_le_coefficient hp.alpha_pos hp.alpha_lt_N)
  have hIn : 0 ≤ ∫ x, |absPow params.p w x| ∂lebesgue params.N :=
    integral_nonneg (fun _ => abs_nonneg _)
  have hs : (∫ x, |absPow params.p w x| ∂lebesgue params.N) ^ 2 ≤ (2 : ℝ) ^ 2 := by
    nlinarith
  calc
    _ ≤ rieszConstant params.N params.alpha *
        (∫ x, |absPow params.p w x| ∂lebesgue params.N) ^ 2 := h
    _ ≤ rieszConstant params.N params.alpha * (2 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hs hc.le
    _ = _ := by ring

theorem normalized_far_bound {params : Parameters} (hp : params.IsAdmissible)
    {w : Profile params.N} (hw : AdmissibleFunction params w) (hq : 2 * params.p ≤ params.q)
    (hA : massL2 w = 1) (hB : localLq params.q w = 1) {a : ℝ}
    (ha : 0 < a) (haN : a < (params.N : ℝ))
    (hac : a < (params.N : ℝ) * (params.p - 1)) (halpha : params.alpha ≤ a) :
    |pairEnergy (rieszFarKernel params.N params.alpha) (absPow params.p w) (absPow params.p w)| ≤
      rieszConstant params.N params.alpha * farCost params.N params.p a := by
  by_cases hp2 : params.p < 2
  · simpa only [farCost, if_pos hp2] using
      normalized_far_bound_of_p_lt_two hp hw hp2 hq hA ha haN hac halpha
  · simpa only [farCost, if_neg hp2, mul_comm] using
      normalized_far_bound_of_two_le_p hp hw (le_of_not_gt hp2) hq hA hB

/-- Genuine original integral is bound to the literal two-point pair integral. -/
theorem interaction_eq_pairEnergy {params : Parameters} (hp : params.IsAdmissible)
    {w : Profile params.N} (hw : AdmissibleFunction params w) :
    interaction params w = pairEnergy (rieszKernel params.N params.alpha)
      (absPow params.p w) (absPow params.p w) := by
  simpa only [pairEnergy, pairIntegrand, mul_assoc] using hw.interaction_eq_coulomb hp

/-- All normalized profiles in the original domain satisfy the actual bound;
the near integral, far product and full Fubini equality are all paid. -/
theorem normalized_interaction_upper {params : Parameters} (hp : params.IsAdmissible)
    {w : Profile params.N} (hw : AdmissibleFunction params w) (hq : 2 * params.p ≤ params.q)
    (hA : massL2 w = 1) (hB : localLq params.q w = 1) {a : ℝ}
    (ha : 0 < a) (haN : a < (params.N : ℝ))
    (hac : a < (params.N : ℝ) * (params.p - 1)) (halpha : params.alpha ≤ a) :
    interaction params w ≤ kernelMassFactor params.N params.alpha * massL2 (absPow params.p w) +
      rieszConstant params.N params.alpha * farCost params.N params.p a := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  let rho := absPow params.p w
  have hrho := density_memLp_two hp hw hq
  have hnear : Integrable (pairIntegrand (rieszNearKernel params.N params.alpha) rho rho)
      ((lebesgue params.N).prod (lebesgue params.N)) :=
    pairIntegrable_L2_L1 hrho (rieszNear_integrable hp.1 hp.alpha_pos hp.alpha_lt_N)
  have hfull : Integrable (pairIntegrand (rieszKernel params.N params.alpha) rho rho)
      ((lebesgue params.N).prod (lebesgue params.N)) := by
    exact (hw.coulomb_integrable hp).congr (Filter.Eventually.of_forall fun z => by
      change absPow params.p w z.1 *
        (rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p w z.2) =
          absPow params.p w z.1 * rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p w z.2
      ring)
  have hfar : Integrable (pairIntegrand (rieszFarKernel params.N params.alpha) rho rho)
      ((lebesgue params.N).prod (lebesgue params.N)) := by
    apply (hfull.sub hnear).congr
    exact Filter.Eventually.of_forall fun z => by
      simp only [pairIntegrand, Pi.sub_apply]
      have hs := congrFun (rieszKernel_eq_near_add_far params.N params.alpha) (z.1 - z.2)
      rw [hs]
      ring
  have hsplit : pairEnergy (rieszKernel params.N params.alpha) rho rho =
      pairEnergy (rieszNearKernel params.N params.alpha) rho rho +
        pairEnergy (rieszFarKernel params.N params.alpha) rho rho := by
    unfold pairEnergy
    rw [← integral_add hnear hfar]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      simp only [pairIntegrand]
      rw [congrFun (rieszKernel_eq_near_add_far params.N params.alpha) (z.1 - z.2)]
      ring
  have hn := rieszNear_pairEnergy_bound hp.1 hp.alpha_pos hp.alpha_lt_N hrho
  have hf := normalized_far_bound hp hw hq hA hB ha haN hac halpha
  rw [interaction_eq_pairEnergy hp hw, hsplit]
  have hnl := le_abs_self (pairEnergy (rieszNearKernel params.N params.alpha) rho rho)
  have hfl := le_abs_self (pairEnergy (rieszFarKernel params.N params.alpha) rho rho)
  dsimp only [rho] at hnl hfl
  nlinarith [hn, hf]

/-- The inputs hA/hB above are now supplied by EVERY actual original ground,
with one fixed alpha window depending only on the original N,p. -/
theorem ground_normalized_interaction_upper {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hq : 2 * params.p ≤ params.q)
    (halpha : params.alpha ≤ alphaZeroWindow params.N params.p) :
    interaction params (normalizedProfile params u) ≤
      kernelMassFactor params.N params.alpha * massL2 (absPow params.p (normalizedProfile params u)) +
        rieszConstant params.N params.alpha *
          farCost params.N params.p (alphaZeroWindow params.N params.p) := by
  have hp := hu.isAdmissible
  have had := hu.isPohozaevCompetitor.1
  have hnz := hu.isPohozaevCompetitor.2.1
  exact normalized_interaction_upper hp (normalizedProfile_admissible hp had hnz) hq
    (normalizedProfile_massL2 hp had hnz) (normalizedProfile_localLq hp had hnz)
    (alphaZeroWindow_pos hp.1 hp.p_gt_one) (alphaZeroWindow_lt_N hp.1 hp.p_gt_one)
    (alphaZeroWindow_lt_critical hp.1 hp.p_gt_one) halpha

end TfcTf000.AlphaZero
