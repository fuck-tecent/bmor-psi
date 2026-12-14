import Conjectures.Tfc.Tf074.Tf000Group1
import Conjectures.Tfc.Tf074.Tf000Group3
import Conjectures.Tfc.Tf074.Tf004Group1
import Conjectures.Tfc.Tf074.Tf039Group1
import Mathlib
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
/- Adapted from the archived TF075 package, Git revision 884101853b057dca7e8bc5fad8cdc1dce5cba2fe. Local module paths changed. -/

/- Adapted from Tf039 by epiclolia (ef69c7130), Apache-2.0, with local module paths. -/
namespace TF075Prior

-- Conjectures.Tfc.Tf039.AlphaZeroYoung
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Quantitative actual Young bound for unit density moments

F040, shape-proof Section 4, ordinary Young range 1<m<2 only. The frozen
YoungEnergy qualitative criterion is reused for product integrability.
The new quantitative implication uses Mathlib's proved finite-product
Holder inequality; no private frozen lemma or convolution bound is assumed.
This is also the strict-branch far estimate when 1<p<2. The m<=1 critical
case is handled by the distinct actual L1 estimate, not by this theorem.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace TfcTf000.AlphaZero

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

/-- Quantitative Young controls the actual ABSOLUTE pair integral. -/
theorem pair_norm_integral_bound_unit_moment {N : ℕ} {rho K : Profile N} {r t : ℝ}
    (hr : 0 < r) (ht : 1 < t) (hbalance : 2 / r + 1 / t = 2)
    (hrho : MemLp rho (ENNReal.ofReal r) (lebesgue N))
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N))
    (hnorm : (∫ x, |rho x| ^ r ∂lebesgue N) = 1) :
    (∫ z, ‖pairIntegrand K rho rho z‖ ∂((lebesgue N).prod (lebesgue N))) ≤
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
  have hbp : b + b = 1 / t := by dsimp [b]; field_simp [ht0.ne'] <;> ring
  have hrI : Integrable (fun x => |rho x| ^ r) (lebesgue N) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using
      hrho.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top
  have hKI : Integrable (fun x => |K x| ^ t) (lebesgue N) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal ht0.le] using
      hK.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top
  let F : Space N × Space N → ℝ := fun z => |rho z.1| ^ r * |rho z.2| ^ r
  let G : Space N × Space N → ℝ := fun z => |rho z.1| ^ r * |K (z.1 - z.2)| ^ t
  let H : Space N × Space N → ℝ := fun z => |rho z.2| ^ r * |K (z.1 - z.2)| ^ t
  have hFI : Integrable F ((lebesgue N).prod (lebesgue N)) := hrI.mul_prod hrI
  have hGI : Integrable G ((lebesgue N).prod (lebesgue N)) := by
    dsimp only [lebesgue] at hrI hKI ⊢
    have h := (measurePreserving_prod_sub (volume : Measure (Space N)) volume).integrable_comp_of_integrable
      (hrI.mul_prod hKI.comp_neg)
    simpa only [Function.comp_def, G, neg_sub] using h
  have hHI : Integrable H ((lebesgue N).prod (lebesgue N)) := by
    dsimp only [lebesgue] at hrI hKI ⊢
    have h := (measurePreserving_sub_prod (volume : Measure (Space N)) volume).integrable_comp_of_integrable
      (hKI.mul_prod hrI)
    simpa only [Function.comp_def, H, mul_comm] using h
  have hFn : ∀ z, 0 ≤ F z := fun _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (abs_nonneg _) _)
  have hGn : ∀ z, 0 ≤ G z := fun _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (abs_nonneg _) _)
  have hHn : ∀ z, 0 ≤ H z := fun _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (abs_nonneg _) _)
  have hFint : (∫ z, F z ∂((lebesgue N).prod (lebesgue N))) = 1 := by
    have hmul : (∫ z : Space N × Space N, |rho z.1| ^ r * |rho z.2| ^ r
        ∂((lebesgue N).prod (lebesgue N))) =
        (∫ x, |rho x| ^ r ∂lebesgue N) * (∫ x, |rho x| ^ r ∂lebesgue N) :=
      integral_prod_mul (fun x : Space N => |rho x| ^ r) (fun x : Space N => |rho x| ^ r)
    change (∫ z : Space N × Space N, |rho z.1| ^ r * |rho z.2| ^ r
      ∂((lebesgue N).prod (lebesgue N))) = 1
    rw [hmul, hnorm, one_mul]
  have hGint : (∫ z, G z ∂((lebesgue N).prod (lebesgue N))) =
      ∫ x, |K x| ^ t ∂lebesgue N := by
    rw [integral_prod _ hGI]
    simp only [G]
    simp_rw [integral_const_mul, integral_sub_left_eq_self (fun x => |K x| ^ t) (lebesgue N)]
    rw [integral_mul_const, hnorm, one_mul]
  have hHint : (∫ z, H z ∂((lebesgue N).prod (lebesgue N))) =
      ∫ x, |K x| ^ t ∂lebesgue N := by
    rw [integral_prod_symm _ hHI]
    simp only [H]
    simp_rw [integral_const_mul, integral_sub_right_eq_self (fun x => |K x| ^ t)]
    rw [integral_mul_const, hnorm, one_mul]
  have hfactor : ∀ z : Space N × Space N,
      ‖pairIntegrand K rho rho z‖ = F z ^ a * G z ^ b * H z ^ b := by
    intro z
    symm
    dsimp only [F, G, H]
    rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _),
      Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _),
      Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)]
    simp_rw [← Real.rpow_mul (abs_nonneg (rho z.1)), ← Real.rpow_mul (abs_nonneg (rho z.2)),
      ← Real.rpow_mul (abs_nonneg (K (z.1 - z.2)))]
    calc
      _ = (|rho z.1| ^ (r * a) * |rho z.1| ^ (r * b)) *
          (|rho z.2| ^ (r * a) * |rho z.2| ^ (r * b)) *
          (|K (z.1 - z.2)| ^ (t * b) * |K (z.1 - z.2)| ^ (t * b)) := by
        ring
      _ = _ := by
        rw [← Real.rpow_add_of_nonneg (abs_nonneg (rho z.1)) (mul_nonneg hr.le ha) (mul_nonneg hr.le hb),
          ← Real.rpow_add_of_nonneg (abs_nonneg (rho z.2)) (mul_nonneg hr.le ha) (mul_nonneg hr.le hb),
          ← Real.rpow_add_of_nonneg (abs_nonneg (K (z.1 - z.2))) (mul_nonneg ht0.le hb) (mul_nonneg ht0.le hb),
          hexp, htexp, Real.rpow_one, Real.rpow_one, Real.rpow_one]
        simp only [pairIntegrand, Real.norm_eq_abs, abs_mul]
        ring
  have hgm := integral_weighted_product_three hFI hGI hHI hFn hGn hHn ha hb hb hsum
  rw [hFint, hGint, hHint, Real.one_rpow, one_mul,
    ← Real.rpow_add_of_nonneg
      (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)) hb hb, hbp] at hgm
  calc
    _ = ∫ z, F z ^ a * G z ^ b * H z ^ b ∂((lebesgue N).prod (lebesgue N)) :=
      integral_congr_ae (Filter.Eventually.of_forall hfactor)
    _ ≤ _ := hgm

theorem pairEnergy_abs_bound_unit_moment {N : ℕ} {rho K : Profile N} {r t : ℝ}
    (hr : 0 < r) (ht : 1 < t) (hbalance : 2 / r + 1 / t = 2)
    (hrho : MemLp rho (ENNReal.ofReal r) (lebesgue N))
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N))
    (hnorm : (∫ x, |rho x| ^ r ∂lebesgue N) = 1) :
    |pairEnergy K rho rho| ≤ (∫ x, |K x| ^ t ∂lebesgue N) ^ (1 / t) := by
  calc
    _ ≤ ∫ z, ‖pairIntegrand K rho rho z‖ ∂((lebesgue N).prod (lebesgue N)) := by
      simpa only [pairEnergy, Real.norm_eq_abs] using
        norm_integral_le_integral_norm (pairIntegrand K rho rho)
    _ ≤ _ := pair_norm_integral_bound_unit_moment hr ht hbalance hrho hK hnorm

/-- Product finiteness is reused from the frozen qualitative theorem; the
quantitative estimate above is a distinct proved implication. -/
theorem pair_unit_moment_data {N : ℕ} {rho K : Profile N} {r t : ℝ}
    (hr : 0 < r) (ht : 1 < t) (hbalance : 2 / r + 1 / t = 2)
    (hrho : MemLp rho (ENNReal.ofReal r) (lebesgue N))
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N))
    (hnorm : (∫ x, |rho x| ^ r ∂lebesgue N) = 1) :
    Integrable (pairIntegrand K rho rho) ((lebesgue N).prod (lebesgue N)) ∧
      |pairEnergy K rho rho| ≤ (∫ x, |K x| ^ t ∂lebesgue N) ^ (1 / t) :=
  ⟨YoungEnergy.trilinear_integrable_of_one_lt_t hr ht hbalance hrho hrho hK,
    pairEnergy_abs_bound_unit_moment hr ht hbalance hrho hK hnorm⟩

end TfcTf000.AlphaZero
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroInteractionBounds
section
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
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroBallLimit
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual fixed-radius Riesz mass and the correlation lower bound

F040, shape-proof Sections 3.1--3.3. A literal ball cutoff, spatial change
of variables, and the paid unit-radius polar integral give its exact mass.
The right alpha-zero limit is then proved for every fixed positive radius.
The lower pair bound uses actual integrability and the literal correlation;
its ball-trial consumer will derive the local floor from proved continuity.
No approximate-identity, interaction-limit or source-profile premise is used.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.AlphaZero

def cutoffKernel (N : ℕ) (alpha R : ℝ) : Profile N :=
  (Metric.ball (0 : Space N) R).indicator (rieszKernel N alpha)

theorem cutoffKernel_nonneg {N : ℕ} {alpha R : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (x : Space N) :
    0 ≤ cutoffKernel N alpha R x := by
  by_cases hx : x ∈ Metric.ball (0 : Space N) R
  · simpa only [cutoffKernel, indicator_of_mem hx] using rieszKernel_nonneg ha haN x
  · simp only [cutoffKernel, indicator_of_notMem hx, le_refl]

theorem cutoffKernel_integrable {N : ℕ} (hN : 1 ≤ N) {alpha R : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) :
    Integrable (cutoffKernel N alpha R) (lebesgue N) :=
  (rieszKernel_integrableOn_ball hN ha haN R).integrable_indicator measurableSet_ball

theorem cutoffKernel_eq_dilate {N : ℕ} (alpha : ℝ) {R : ℝ} (hR : 0 < R) :
    cutoffKernel N alpha R = fun x =>
      R ^ (alpha - (N : ℝ)) * dilate R (rieszNearKernel N alpha) x := by
  funext x
  have hnorm : ‖R⁻¹ • x‖ = ‖x‖ / R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), mul_comm, div_eq_mul_inv]
  have hmem : R⁻¹ • x ∈ Metric.ball (0 : Space N) 1 ↔
      x ∈ Metric.ball (0 : Space N) R := by
    simp only [Metric.mem_ball, dist_zero_right, hnorm, div_lt_one hR]
  by_cases hx : x ∈ Metric.ball (0 : Space N) R
  · rw [cutoffKernel, indicator_of_mem hx, dilate, rieszNearKernel,
      indicator_of_mem (hmem.mpr hx)]
    have hscale := rieszKernel_smul alpha hR (R⁻¹ • x)
    simpa only [smul_smul, mul_inv_cancel₀ hR.ne', one_smul] using hscale
  · rw [cutoffKernel, indicator_of_notMem hx, dilate, rieszNearKernel,
      indicator_of_notMem (mt hmem.mp hx), mul_zero]

/-- Literal kernel mass on an arbitrary positive-radius ball. -/
theorem cutoffKernel_integral {N : ℕ} (hN : 1 ≤ N) {alpha R : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hR : 0 < R) :
    (∫ x, cutoffKernel N alpha R x ∂lebesgue N) =
      R ^ alpha * kernelMassFactor N alpha := by
  have hscale : (∫ x, dilate R (rieszNearKernel N alpha) x ∂lebesgue N) =
      R ^ N * (∫ x, rieszNearKernel N alpha x ∂lebesgue N) := by
    simpa only [dilate, lebesgue, finrank_euclideanSpace_fin, smul_eq_mul] using
      MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Space N))
        (rieszNearKernel N alpha) hR.le
  have hpower : R ^ (alpha - (N : ℝ)) * R ^ N = R ^ alpha := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hR]
    congr 1
    ring
  rw [cutoffKernel_eq_dilate alpha hR, integral_const_mul, hscale, rieszNear_integral hN ha haN]
  calc
    _ = (R ^ (alpha - (N : ℝ)) * R ^ N) * kernelMassFactor N alpha := by ring
    _ = _ := by rw [hpower]

/-- The shrinking-exponent limit is proved for the actual cutoff integral. -/
theorem cutoffKernel_integral_tendsto {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun alpha : ℝ => ∫ x, cutoffKernel N alpha R x ∂lebesgue N)
      (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hpow : Tendsto (fun alpha : ℝ => R ^ alpha) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
    simpa only [Real.rpow_zero] using
      (Real.continuousAt_const_rpow (a := R) (b := (0 : ℝ)) hR.ne').tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hmass := (kernelMassFactor_tendsto_zero hN).mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hprod : Tendsto (fun alpha : ℝ => R ^ alpha * kernelMassFactor N alpha)
      (𝓝[>] 0) (𝓝 (1 : ℝ)) := by simpa only [one_mul] using hpow.mul hmass
  apply hprod.congr'
  have hsmall : ∀ᶠ alpha : ℝ in 𝓝[>] 0, alpha < (N : ℝ) :=
    (eventually_lt_nhds hn).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hsmall] with alpha ha haN
  have ha0 : 0 < alpha := ha
  exact (cutoffKernel_integral hN ha0 haN hR).symm

/-- A local correlation floor yields the actual full pair lower bound.
The full product integrability remains explicit for this generic interface. -/
theorem pairEnergy_ge_cutoff_floor {N : ℕ} (hN : 1 ≤ N) {alpha R b : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hR : 0 < R)
    {rho : Profile N} (hrho : NonnegativeAE rho)
    (hint : Integrable (pairIntegrand (rieszKernel N alpha) rho rho)
      ((lebesgue N).prod (lebesgue N)))
    (hfloor : ∀ z ∈ Metric.ball (0 : Space N) R, b ≤ correlation rho z) :
    b * (R ^ alpha * kernelMassFactor N alpha) ≤ pairEnergy (rieszKernel N alpha) rho rho := by
  calc
    _ = ∫ z, b * cutoffKernel N alpha R z ∂lebesgue N := by
      rw [integral_const_mul, cutoffKernel_integral hN ha haN hR]
    _ ≤ ∫ z, rieszKernel N alpha z * correlation rho z ∂lebesgue N := by
      apply integral_mono_ae ((cutoffKernel_integrable hN ha haN).const_mul b)
        (weighted_correlation_integrable hint)
      exact Eventually.of_forall fun z => by
        change b * cutoffKernel N alpha R z ≤ rieszKernel N alpha z * correlation rho z
        by_cases hz : z ∈ Metric.ball (0 : Space N) R
        · rw [cutoffKernel, indicator_of_mem hz, mul_comm b]
          exact mul_le_mul_of_nonneg_left (hfloor z hz) (rieszKernel_nonneg ha haN z)
        · rw [cutoffKernel, indicator_of_notMem hz, mul_zero]
          exact mul_nonneg (rieszKernel_nonneg ha haN z) (correlation_nonneg hrho z)
    _ = _ := (pairEnergy_eq_correlation hint).symm

end TfcTf000.AlphaZero
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# The legal ball's genuine alpha-zero interaction limit

F040, shape-proof Sections 2 and 3.3 and the admitted direct near/far
adaptation. The original parameter interval is proved admissible. The
literal volume-one ball, actual correlation continuity and exact cutoff
mass give the lower limit; the proved fixed far envelope gives the upper
limit. The Gamma-Riesz interaction, not an auxiliary kernel, tends to one.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.AlphaZero

def zeroParameters (N : ℕ) (p q alpha : ℝ) : Parameters := ⟨N, alpha, p, q⟩

/-- The exact original parameter domain holds on the fixed source window,
including q=2p and every p>1. -/
theorem zeroParameters_isAdmissible {N : ℕ} (hN : 1 ≤ N) {p q alpha : ℝ}
    (hp : 1 < p) (hq : 2 * p ≤ q) (ha : 0 < alpha)
    (hsmall : alpha ≤ alphaZeroWindow N p) :
    (zeroParameters N p q alpha).IsAdmissible := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have haN := hsmall.trans_lt (alphaZeroWindow_lt_N hN hp)
  have hac := hsmall.trans_lt (alphaZeroWindow_lt_critical hN hp)
  have hqpos : 0 < q := by linarith
  change 1 ≤ N ∧ 0 < alpha ∧ alpha < (N : ℝ) ∧
    ((N : ℝ) + alpha) / (N : ℝ) < p ∧ 2 * (N : ℝ) * p / ((N : ℝ) + alpha) < q
  refine ⟨hN, ha, haN, ?_, ?_⟩
  · rw [div_lt_iff₀ hn]
    nlinarith
  · rw [div_lt_iff₀ (add_pos hn ha)]
    nlinarith [mul_pos ha hqpos, mul_nonneg hn.le (sub_nonneg.mpr hq)]

theorem ballTrial_nonnegativeAE (N : ℕ) : NonnegativeAE (ballTrial N) :=
  Eventually.of_forall fun x => (ballTrial_bounds N x).1

/-- The full original pair lower bound is paid for the actual legal trial. -/
theorem ballTrial_interaction_ge_cutoff_floor {params : Parameters}
    (hp : params.IsAdmissible) {R b : ℝ} (hR : 0 < R)
    (hfloor : ∀ z ∈ Metric.ball (0 : Space params.N) R, b ≤ correlation (ballTrial params.N) z) :
    b * (R ^ params.alpha * kernelMassFactor params.N params.alpha) ≤
      interaction params (ballTrial params.N) := by
  have had := ballTrial_admissible params
  have hi : Integrable (pairIntegrand (rieszKernel params.N params.alpha)
      (ballTrial params.N) (ballTrial params.N))
      ((lebesgue params.N).prod (lebesgue params.N)) := by
    have hfull : Integrable (fun z : Space params.N × Space params.N =>
        ballTrial params.N z.1 *
          (rieszKernel params.N params.alpha (z.1 - z.2) * ballTrial params.N z.2))
        ((lebesgue params.N).prod (lebesgue params.N)) := by
      simpa only [ballTrial_absPow hp.p_pos] using had.coulomb_integrable hp
    exact hfull.congr (Eventually.of_forall fun z => by
      change ballTrial params.N z.1 *
          (rieszKernel params.N params.alpha (z.1 - z.2) * ballTrial params.N z.2) =
        ballTrial params.N z.1 * rieszKernel params.N params.alpha (z.1 - z.2) * ballTrial params.N z.2
      ring)
  rw [interaction_eq_pairEnergy hp had, ballTrial_absPow hp.p_pos]
  exact pairEnergy_ge_cutoff_floor hp.1 hp.alpha_pos hp.alpha_lt_N hR
    (ballTrial_nonnegativeAE params.N) hi hfloor

/-- The actual upper envelope for the volume-one trial uses no supplied
interaction constant or HLS limit. -/
theorem ballTrial_interaction_upper {N : ℕ} (hN : 1 ≤ N) {p q alpha : ℝ}
    (hp : 1 < p) (hq : 2 * p ≤ q) (ha : 0 < alpha)
    (hsmall : alpha ≤ alphaZeroWindow N p) :
    interaction (zeroParameters N p q alpha) (ballTrial N) ≤
      kernelMassFactor N alpha + rieszConstant N alpha * farCost N p (alphaZeroWindow N p) := by
  have hparams := zeroParameters_isAdmissible hN hp hq ha hsmall
  have h := normalized_interaction_upper hparams (ballTrial_admissible (zeroParameters N p q alpha))
    hq (ballTrial_massL2 hN) (ballTrial_localLq hN hparams.q_pos)
    (alphaZeroWindow_pos hN hp) (alphaZeroWindow_lt_N hN hp)
    (alphaZeroWindow_lt_critical hN hp) hsmall
  simpa only [zeroParameters, ballTrial_absPow (zero_lt_one.trans hp), ballTrial_massL2 hN, mul_one] using h

theorem alphaZero_upperEnvelope_tendsto {N : ℕ} (hN : 1 ≤ N) (p : ℝ) :
    Tendsto (fun alpha : ℝ => kernelMassFactor N alpha +
      rieszConstant N alpha * farCost N p (alphaZeroWindow N p))
      (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  have hm := (kernelMassFactor_tendsto_zero hN).mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hc := (rieszConstant_tendsto_zero hN).mul_const (farCost N p (alphaZeroWindow N p))
  simpa only [zero_mul, add_zero] using hm.add hc

/-- The source lower trial limit is a theorem about the literal original
Gamma-Riesz interaction, derived from its actual correlation and integrals. -/
theorem ballTrial_interaction_tendsto {N : ℕ} (hN : 1 ≤ N) {p q : ℝ}
    (hp : 1 < p) (hq : 2 * p ≤ q) :
    Tendsto (fun alpha : ℝ => interaction (zeroParameters N p q alpha) (ballTrial N))
      (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  have hsmall : ∀ᶠ alpha : ℝ in 𝓝[>] 0, alpha ≤ alphaZeroWindow N p :=
    ((eventually_lt_nhds (alphaZeroWindow_pos hN hp)).filter_mono nhdsWithin_le_nhds).mono
      fun _ h => h.le
  apply tendsto_order.mpr
  constructor
  · intro b hb
    let e : ℝ := (1 - b) / 2
    have he : 0 < e := by dsimp only [e]; linarith
    have hbe : b < 1 - e := by dsimp only [e]; linarith
    have hcorr : ∀ᶠ z : Space N in 𝓝 0, 1 - e < correlation (ballTrial N) z :=
      (ballTrial_correlation_tendsto_zero hN).eventually (eventually_gt_nhds (by linarith : 1 - e < 1))
    obtain ⟨R, hR, hfloor⟩ := Metric.eventually_nhds_iff_ball.mp hcorr
    have hcut : Tendsto (fun alpha : ℝ => (1 - e) *
        (∫ z, cutoffKernel N alpha R z ∂lebesgue N))
        (𝓝[>] 0) (𝓝 (1 - e)) := by
      simpa only [mul_one] using (cutoffKernel_integral_tendsto hN hR).const_mul (1 - e)
    have hlower : ∀ᶠ alpha : ℝ in 𝓝[>] 0, b < (1 - e) *
        (∫ z, cutoffKernel N alpha R z ∂lebesgue N) :=
      hcut.eventually (eventually_gt_nhds hbe)
    filter_upwards [self_mem_nhdsWithin, hsmall, hlower] with alpha ha hs hl
    have ha0 : 0 < alpha := ha
    have hparams := zeroParameters_isAdmissible hN hp hq ha0 hs
    have hbound := ballTrial_interaction_ge_cutoff_floor hparams hR
      (fun z hz => (hfloor z hz).le)
    have hmass := cutoffKernel_integral hN ha0 hparams.alpha_lt_N hR
    rw [hmass] at hl
    exact hl.trans_le hbound
  · intro b hb
    have hupper : ∀ᶠ alpha : ℝ in 𝓝[>] 0,
        kernelMassFactor N alpha + rieszConstant N alpha * farCost N p (alphaZeroWindow N p) < b :=
      (alphaZero_upperEnvelope_tendsto hN p).eventually (eventually_lt_nhds hb)
    filter_upwards [self_mem_nhdsWithin, hsmall, hupper] with alpha ha hs hu
    have ha0 : 0 < alpha := ha
    exact (ballTrial_interaction_upper hN hp hq ha0 hs).trans_lt hu

end TfcTf000.AlphaZero
end
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroThreshold
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual strict scalar deficit coercivity

F040, shape-proof Section 2, with the fixed interior exponent s=2p in the
admitted near/far adaptation. All 2<s<q are treated. The quotient after
factoring v^2 is continuous even at v=0, strictly positive away from v=1
by the proved strict weighted AM-GM theorem, and has a positive actual
large-v limit. Compactness here is only the elementary compact real
interval in this scalar lemma; no ground-family compactness is assumed.
The resulting uniform coercivity is a theorem, not a supplied error input.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace TfcTf000.AlphaZero

def reducedDeficit (q s v : ℝ) : ℝ :=
  interpolationWeight q s + (1 - interpolationWeight q s) * v ^ (q - 2) - v ^ (s - 2)

def reducedRatio (q s v : ℝ) : ℝ := reducedDeficit q s v / (1 + v ^ (q - 2))

theorem interpolationWeight_pos {q s : ℝ} (hq : 2 < q) (hsq : s < q) :
    0 < interpolationWeight q s := div_pos (sub_pos.mpr hsq) (sub_pos.mpr hq)

theorem interpolationWeight_lt_one {q s : ℝ} (hq : 2 < q) (hs : 2 < s) :
    interpolationWeight q s < 1 := by
  unfold interpolationWeight
  rw [div_lt_one (sub_pos.mpr hq)]
  linarith

theorem reduced_exponent_balance {q s : ℝ} (hq : 2 < q) :
    (q - 2) * (1 - interpolationWeight q s) = s - 2 := by
  unfold interpolationWeight
  field_simp [(sub_pos.mpr hq).ne'] <;> ring

/-- Includes v=0, which becomes strictly positive after factoring v^2. -/
theorem reducedDeficit_pos {q s v : ℝ} (hs : 2 < s) (hsq : s < q)
    (hv : 0 ≤ v) (hv1 : v ≠ 1) : 0 < reducedDeficit q s v := by
  have hq : 2 < q := hs.trans hsq
  have ht := interpolationWeight_pos hq hsq
  have htc : 0 < 1 - interpolationWeight q s := sub_pos.mpr (interpolationWeight_lt_one hq hs)
  have hne : (1 : ℝ) ≠ v ^ (q - 2) := by
    intro heq
    have hbase : (1 : ℝ) ^ (q - 2) = v ^ (q - 2) := by simpa only [Real.one_rpow] using heq
    exact hv1 ((Real.rpow_left_inj zero_le_one hv (sub_pos.mpr hq).ne').mp hbase).symm
  have hgm := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos ht htc zero_le_one
    (Real.rpow_nonneg hv (q - 2)) (by ring : interpolationWeight q s +
      (1 - interpolationWeight q s) = 1)).2 hne
  rw [Real.one_rpow, one_mul, mul_one, ← Real.rpow_mul hv, reduced_exponent_balance hq] at hgm
  exact sub_pos.mpr hgm

theorem reducedRatio_pos {q s v : ℝ} (hs : 2 < s) (hsq : s < q)
    (hv : 0 ≤ v) (hv1 : v ≠ 1) : 0 < reducedRatio q s v :=
  div_pos (reducedDeficit_pos hs hsq hv hv1)
    (add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hv (q - 2)))

theorem scalarDeficit_eq_reduced {q s v : ℝ} (hs : 2 < s) (hsq : s < q) (hv : 0 ≤ v) :
    scalarDeficit q s v = v ^ 2 * reducedDeficit q s v := by
  have hq : 2 < q := hs.trans hsq
  have hqpow : v ^ 2 * v ^ (q - 2) = v ^ q := by
    rw [← Real.rpow_two, ← Real.rpow_add_of_nonneg hv (by norm_num : (0 : ℝ) ≤ 2) (sub_pos.mpr hq).le]
    congr 1
    ring
  have hspow : v ^ 2 * v ^ (s - 2) = v ^ s := by
    rw [← Real.rpow_two, ← Real.rpow_add_of_nonneg hv (by norm_num : (0 : ℝ) ≤ 2) (sub_pos.mpr hs).le]
    congr 1
    ring
  unfold scalarDeficit reducedDeficit
  calc
    _ = interpolationWeight q s * v ^ 2 +
        (1 - interpolationWeight q s) * (v ^ 2 * v ^ (q - 2)) - v ^ 2 * v ^ (s - 2) := by
      rw [hqpow, hspow]
    _ = _ := by ring

theorem reducedRatio_continuousOn {q s : ℝ} (hs : 2 < s) (hsq : s < q) :
    ContinuousOn (reducedRatio q s) (Ici (0 : ℝ)) := by
  have hqpow : Continuous (fun v : ℝ => v ^ (q - 2)) :=
    Real.continuous_rpow_const (sub_pos.mpr (hs.trans hsq)).le
  have hspow : Continuous (fun v : ℝ => v ^ (s - 2)) :=
    Real.continuous_rpow_const (sub_pos.mpr hs).le
  have hnum : Continuous (reducedDeficit q s) :=
    (continuous_const.add (continuous_const.mul hqpow)).sub hspow
  have hden : Continuous (fun v : ℝ => 1 + v ^ (q - 2)) := continuous_const.add hqpow
  exact hnum.continuousOn.div hden.continuousOn (fun v hv =>
    (add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hv (q - 2))).ne')

/-- The positive large-amplitude limit is actually proved. -/
theorem reducedRatio_tendsto_atTop {q s : ℝ} (hs : 2 < s) (hsq : s < q) :
    Tendsto (reducedRatio q s) atTop (𝓝 (1 - interpolationWeight q s)) := by
  have hq : 2 < q := hs.trans hsq
  have hqneg : Tendsto (fun v : ℝ => v ^ (2 - q)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hq)
  have hsneg : Tendsto (fun v : ℝ => v ^ (s - q)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hsq)
  have hnum := ((hqneg.const_mul (interpolationWeight q s)).add_const
    (1 - interpolationWeight q s)).sub hsneg
  have hden := hqneg.add_const 1
  have hlim : Tendsto (fun v : ℝ =>
      (interpolationWeight q s * v ^ (2 - q) + (1 - interpolationWeight q s) - v ^ (s - q)) /
        (v ^ (2 - q) + 1)) atTop (𝓝 (1 - interpolationWeight q s)) := by
    simpa only [Pi.div_def, mul_zero, zero_add, sub_zero, div_one] using hnum.div hden (by norm_num : (0 : ℝ) + 1 ≠ 0)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
  have hinv : v ^ (2 - q) = (v ^ (q - 2))⁻¹ := by
    rw [← Real.rpow_neg hv.le]
    congr 1
    ring
  have hdiv : v ^ (s - q) = v ^ (s - 2) / v ^ (q - 2) := by
    rw [← Real.rpow_sub hv]
    congr 1
    ring
  unfold reducedRatio reducedDeficit
  rw [hinv, hdiv]
  have hpownz := (Real.rpow_pos_of_pos hv (q - 2)).ne'
  have hsum := (add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hv.le (q - 2))).ne'
  field_simp [hpownz, hsum]

/-- Uniform original scalar coercivity away from amplitude one. The zero
amplitude is included because both original weights vanish there. -/
theorem scalarDeficit_coercive_away_one {q s delta : ℝ} (hs : 2 < s) (hsq : s < q)
    (hdelta : 0 < delta) :
    ∃ c > 0, ∀ v : ℝ, 0 ≤ v → delta ≤ |v - 1| →
      c * (v ^ 2 + v ^ q) ≤ scalarDeficit q s v := by
  have hq : 2 < q := hs.trans hsq
  have htc : 0 < 1 - interpolationWeight q s := sub_pos.mpr (interpolationWeight_lt_one hq hs)
  have htail : ∀ᶠ v : ℝ in atTop, (1 - interpolationWeight q s) / 2 < reducedRatio q s v :=
    (reducedRatio_tendsto_atTop hs hsq).eventually (eventually_gt_nhds (half_lt_self htc))
  obtain ⟨M, hM⟩ := eventually_atTop.mp htail
  let S : Set ℝ := Icc 0 M ∩ {v | delta ≤ |v - 1|}
  have hclosed : IsClosed {v : ℝ | delta ≤ |v - 1|} :=
    isClosed_le continuous_const (continuous_id.sub continuous_const).abs
  have hcompact : IsCompact S := isCompact_Icc.inter_right hclosed
  have hcontinuous : ContinuousOn (reducedRatio q s) S :=
    (reducedRatio_continuousOn hs hsq).mono (fun v hv => hv.1.1)
  have hpositive : ∀ v ∈ S, 0 < reducedRatio q s v := by
    intro v hv
    apply reducedRatio_pos hs hsq hv.1.1
    intro hv1
    have hbad : delta ≤ |v - 1| := hv.2
    rw [hv1, sub_self, abs_zero] at hbad
    exact (not_le_of_gt hdelta) hbad
  obtain ⟨c0, hc0, hc0bound⟩ := hcompact.exists_forall_le' hcontinuous hpositive
  refine ⟨min c0 ((1 - interpolationWeight q s) / 2), lt_min hc0 (half_pos htc), ?_⟩
  intro v hv hvdelta
  have hratio : min c0 ((1 - interpolationWeight q s) / 2) ≤ reducedRatio q s v := by
    by_cases hvM : v ≤ M
    · exact (min_le_left _ _).trans (hc0bound v ⟨⟨hv, hvM⟩, hvdelta⟩)
    · exact (min_le_right _ _).trans (hM v (le_of_not_ge hvM)).le
  have hden : 0 < 1 + v ^ (q - 2) := by
    exact add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hv (q - 2))
  have hred := (le_div_iff₀ hden).mp hratio
  have hmul := mul_le_mul_of_nonneg_left hred (sq_nonneg v)
  have hqpow : v ^ 2 * v ^ (q - 2) = v ^ q := by
    rw [← Real.rpow_two, ← Real.rpow_add_of_nonneg hv (by norm_num : (0 : ℝ) ≤ 2) (sub_pos.mpr hq).le]
    congr 1
    ring
  rw [scalarDeficit_eq_reduced hs hsq hv]
  calc
    _ = v ^ 2 * (min c0 ((1 - interpolationWeight q s) / 2) * (1 + v ^ (q - 2))) := by
      rw [← hqpow]
      ring
    _ ≤ _ := hmul

end TfcTf000.AlphaZero
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual threshold profile error controlled by the source deficit

F040, strict shape-proof Section 2. The threshold is literally 1/2. The
pointwise near-one estimate is combined with the already-proved global
coercivity; neither an Lp error bound nor a measure bound is a premise.
The actual infinite-volume integral consumer proves both error integrands
integrable and controls the sum of their L2 and Lq integral errors. No
pointwise-measurable representative is required: the threshold map is
composed with the original a.e.-measurable profile.
-/

noncomputable section
open MeasureTheory Filter

namespace TfcTf000.AlphaZero

def phaseStep (v : ℝ) : ℝ := if (1 / 2 : ℝ) < v then 1 else 0

def phaseProfile {N : ℕ} (w : Profile N) : Profile N := fun x => phaseStep (w x)

def phaseError (q v : ℝ) : ℝ := |v - phaseStep v| ^ 2 + |v - phaseStep v| ^ q

def phaseErrorConstant (q : ℝ) : ℝ := 9 + (3 : ℝ) ^ q

theorem phaseStep_measurable : Measurable phaseStep :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

theorem phaseError_measurable (q : ℝ) : Measurable (phaseError q) := by
  have he : Measurable (fun v : ℝ => v - phaseStep v) := measurable_id.sub phaseStep_measurable
  exact (he.abs.pow_const (2 : ℕ)).add (he.abs.pow measurable_const)

theorem phaseProfile_aestronglyMeasurable {N : ℕ} {w : Profile N}
    (hw : AEStronglyMeasurable w (lebesgue N)) :
    AEStronglyMeasurable (phaseProfile w) (lebesgue N) :=
  (phaseStep_measurable.comp_aemeasurable' hw.aemeasurable).aestronglyMeasurable

theorem phaseError_nonneg (q v : ℝ) : 0 ≤ phaseError q v := by
  exact add_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) q)

theorem phaseErrorConstant_pos (q : ℝ) : 0 < phaseErrorConstant q := by
  exact add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 9) (Real.rpow_nonneg (by norm_num) q)

theorem phase_distance_le_three_mul {v : ℝ} (hv : 0 ≤ v) : |v - phaseStep v| ≤ 3 * v := by
  by_cases hvh : (1 / 2 : ℝ) < v
  · rw [phaseStep, if_pos hvh]
    calc
      |v - 1| ≤ |v| + |(1 : ℝ)| := abs_sub _ _
      _ ≤ 3 * v := by rw [abs_of_nonneg hv, abs_one]; linarith
  · rw [phaseStep, if_neg hvh, sub_zero, abs_of_nonneg hv]
    linarith

theorem phaseError_weight_bound {q v : ℝ} (hq : 2 ≤ q) (hv : 0 ≤ v) :
    phaseError q v ≤ phaseErrorConstant q * (v ^ 2 + v ^ q) := by
  have hd := phase_distance_le_three_mul hv
  have h2 : |v - phaseStep v| ^ 2 ≤ 9 * v ^ 2 := by
    nlinarith [mul_self_le_mul_self (abs_nonneg (v - phaseStep v)) hd]
  have hq0 : 0 ≤ q := (by norm_num : (0 : ℝ) ≤ 2).trans hq
  have hp : |v - phaseStep v| ^ q ≤ (3 : ℝ) ^ q * v ^ q := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hv]
    exact Real.rpow_le_rpow (abs_nonneg _) hd hq0
  have hvq := Real.rpow_nonneg hv q
  have hcq := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) q
  unfold phaseError phaseErrorConstant
  nlinarith [mul_nonneg hcq (sq_nonneg v)]

/-- Close to one, the Lq error is at most the squared error. A mass weight
pays the near-one region's size on the actual infinite Euclidean measure. -/
theorem phaseError_near_one {q v delta : ℝ} (hq : 2 ≤ q) (hv : 0 ≤ v)
    (hd : 0 < delta) (hdhalf : delta < (1 / 2 : ℝ)) (hnear : |v - 1| < delta) :
    phaseError q v ≤ 8 * delta ^ 2 * v ^ 2 := by
  have hvh : (1 / 2 : ℝ) < v := by
    have hl := (abs_lt.mp hnear).1
    linarith
  have hstep : phaseStep v = 1 := by simp only [phaseStep, if_pos hvh]
  have habs1 : |v - 1| ≤ 1 := by linarith
  have hp : |v - 1| ^ q ≤ |v - 1| ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) habs1 (by norm_num) hq
  have hsq : |v - 1| ^ 2 ≤ delta ^ 2 := by nlinarith [abs_nonneg (v - 1)]
  have hvweight : 0 ≤ delta ^ 2 * (4 * v ^ 2 - 1) := by
    apply mul_nonneg (sq_nonneg delta)
    nlinarith
  unfold phaseError
  rw [hstep]
  nlinarith

/-- The constant is derived from genuine scalar coercivity at this delta. -/
theorem phaseError_deficit_bound {q s delta : ℝ} (hs : 2 < s) (hsq : s < q)
    (hd : 0 < delta) (hdhalf : delta < (1 / 2 : ℝ)) :
    ∃ C > 0, ∀ v : ℝ, 0 ≤ v →
      phaseError q v ≤ 8 * delta ^ 2 * v ^ 2 + C * scalarDeficit q s v := by
  obtain ⟨c, hc, hcoerce⟩ := scalarDeficit_coercive_away_one hs hsq hd
  have hq : 2 < q := hs.trans hsq
  have hK := phaseErrorConstant_pos q
  refine ⟨phaseErrorConstant q / c, div_pos hK hc, ?_⟩
  intro v hv
  have hPhi := scalarDeficit_nonneg hq hs.le hsq.le hv
  by_cases hn : |v - 1| < delta
  · have hnear := phaseError_near_one hq.le hv hd hdhalf hn
    exact hnear.trans (le_add_of_nonneg_right (mul_nonneg (div_pos hK hc).le hPhi))
  · have hweights : v ^ 2 + v ^ q ≤ scalarDeficit q s v / c :=
      (le_div_iff₀ hc).2 (by nlinarith [hcoerce v hv (le_of_not_gt hn)])
    have hfar := (phaseError_weight_bound hq.le hv).trans (mul_le_mul_of_nonneg_left hweights hK.le)
    have hmass : 0 ≤ 8 * delta ^ 2 * v ^ 2 := by positivity
    calc
      phaseError q v ≤ phaseErrorConstant q * (scalarDeficit q s v / c) := hfar
      _ = (phaseErrorConstant q / c) * scalarDeficit q s v := by ring
      _ ≤ _ := le_add_of_nonneg_left hmass

private theorem phase_error_integral_bound_of_scalar {params : Parameters}
    (hp : params.IsAdmissible) {w : Profile params.N}
    (hw : AdmissibleFunction params w) (hwn : NonnegativeAE w) {s delta C : ℝ}
    (hs : 2 < s) (hsq : s < params.q) (hA : massL2 w = 1)
    (hscalar : ∀ v : ℝ, 0 ≤ v → phaseError params.q v ≤
      8 * delta ^ 2 * v ^ 2 + C * scalarDeficit params.q s v) :
    Integrable (fun x => |(w - phaseProfile w) x| ^ 2) (lebesgue params.N) ∧
      Integrable (absPow params.q (w - phaseProfile w)) (lebesgue params.N) ∧
      massL2 (w - phaseProfile w) + localLq params.q (w - phaseProfile w) ≤
        8 * delta ^ 2 + C * (∫ x, scalarDeficit params.q s |w x| ∂lebesgue params.N) := by
  have hPhi := scalarDeficit_integrable hp hw hs.le hsq.le
  have hmass := hw.massL2_integrable
  have hmajor : Integrable (fun x => 8 * delta ^ 2 * |w x| ^ 2 +
      C * scalarDeficit params.q s |w x|) (lebesgue params.N) :=
    ((hmass.const_mul (8 * delta ^ 2)).add (hPhi.const_mul C)).congr
      (Eventually.of_forall fun x => rfl)
  have hmeas : AEStronglyMeasurable (fun x => phaseError params.q (w x)) (lebesgue params.N) :=
    ((phaseError_measurable params.q).comp_aemeasurable' hw.1.aemeasurable).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂lebesgue params.N, phaseError params.q (w x) ≤
      8 * delta ^ 2 * |w x| ^ 2 + C * scalarDeficit params.q s |w x| := by
    filter_upwards [hwn] with x hx
    simpa only [abs_of_nonneg hx] using hscalar (w x) hx
  have hEI : Integrable (fun x => phaseError params.q (w x)) (lebesgue params.N) := by
    apply hmajor.mono' hmeas
    filter_upwards [hbound] with x hx
    change ‖phaseError params.q (w x)‖ ≤ 8 * delta ^ 2 * |w x| ^ 2 + C * scalarDeficit params.q s |w x|
    simpa only [Real.norm_eq_abs, abs_of_nonneg (phaseError_nonneg params.q (w x))] using hx
  have hdiff : AEStronglyMeasurable (w - phaseProfile w) (lebesgue params.N) :=
    hw.1.aestronglyMeasurable.sub (phaseProfile_aestronglyMeasurable hw.1.aestronglyMeasurable)
  have h2I : Integrable (fun x => |(w - phaseProfile w) x| ^ 2) (lebesgue params.N) := by
    have hm : AEStronglyMeasurable (fun x => |(w - phaseProfile w) x| ^ 2) (lebesgue params.N) :=
      (hdiff.aemeasurable.abs.pow_const (2 : ℕ)).aestronglyMeasurable
    apply hEI.mono' hm
    exact Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs, abs_pow, abs_abs, phaseError, Pi.sub_apply, phaseProfile]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) params.q)
  have hqI : Integrable (absPow params.q (w - phaseProfile w)) (lebesgue params.N) := by
    have hm : AEStronglyMeasurable (absPow params.q (w - phaseProfile w)) (lebesgue params.N) :=
      (hdiff.aemeasurable.abs.pow_const params.q).aestronglyMeasurable
    apply hEI.mono' hm
    exact Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs, absPow, phaseError, Pi.sub_apply, phaseProfile,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (w x - phaseStep (w x))) params.q)]
      exact le_add_of_nonneg_left (sq_nonneg _)
  have hle := integral_mono_ae hEI hmajor hbound
  have herr : (∫ x, phaseError params.q (w x) ∂lebesgue params.N) =
      massL2 (w - phaseProfile w) + localLq params.q (w - phaseProfile w) := by
    have h2I' : Integrable (fun x => |w x - phaseStep (w x)| ^ 2) (lebesgue params.N) :=
      h2I.congr (Eventually.of_forall fun x => rfl)
    have hqI' : Integrable (fun x => |w x - phaseStep (w x)| ^ params.q) (lebesgue params.N) :=
      hqI.congr (Eventually.of_forall fun x => rfl)
    rw [show (fun x => phaseError params.q (w x)) = fun x => |w x - phaseStep (w x)| ^ 2 +
      |w x - phaseStep (w x)| ^ params.q from rfl, integral_add h2I' hqI']
    rfl
  rw [herr, integral_add (hmass.const_mul (8 * delta ^ 2)) (hPhi.const_mul C),
    integral_const_mul, integral_const_mul] at hle
  change massL2 (w - phaseProfile w) + localLq params.q (w - phaseProfile w) ≤
    8 * delta ^ 2 * massL2 w + C * (∫ x, scalarDeficit params.q s |w x| ∂lebesgue params.N) at hle
  rw [hA, mul_one] at hle
  exact ⟨h2I, hqI, hle⟩

/-- Actual integral errors are finite, and their common bound is derived
from the source deficit; no threshold-set volume input is inserted. -/
theorem normalized_phase_error_bound {params : Parameters} (hp : params.IsAdmissible)
    {w : Profile params.N} (hw : AdmissibleFunction params w) (hwn : NonnegativeAE w)
    {s delta : ℝ} (hs : 2 < s) (hsq : s < params.q)
    (hA : massL2 w = 1) (hd : 0 < delta) (hdhalf : delta < (1 / 2 : ℝ)) :
    ∃ C > 0,
      Integrable (fun x => |(w - phaseProfile w) x| ^ 2) (lebesgue params.N) ∧
      Integrable (absPow params.q (w - phaseProfile w)) (lebesgue params.N) ∧
      massL2 (w - phaseProfile w) + localLq params.q (w - phaseProfile w) ≤
        8 * delta ^ 2 + C * (∫ x, scalarDeficit params.q s |w x| ∂lebesgue params.N) := by
  obtain ⟨C, hC, hscalar⟩ := phaseError_deficit_bound hs hsq hd hdhalf
  exact ⟨C, hC, phase_error_integral_bound_of_scalar hp hw hwn hs hsq hA hscalar⟩

/-- One scalar constant controls every original Euclidean dimension,
parameter tuple with this q, and admissible normalized nonnegative profile.
The constant is obtained before any parameter/profile is selected. -/
theorem normalized_phase_error_bound_uniform {q s delta : ℝ} (hs : 2 < s)
    (hsq : s < q) (hd : 0 < delta) (hdhalf : delta < (1 / 2 : ℝ)) :
    ∃ C > 0, ∀ params : Parameters, params.q = q → params.IsAdmissible →
      ∀ w : Profile params.N, AdmissibleFunction params w → NonnegativeAE w → massL2 w = 1 →
        Integrable (fun x => |(w - phaseProfile w) x| ^ 2) (lebesgue params.N) ∧
        Integrable (absPow q (w - phaseProfile w)) (lebesgue params.N) ∧
        massL2 (w - phaseProfile w) + localLq q (w - phaseProfile w) ≤
          8 * delta ^ 2 + C * (∫ x, scalarDeficit q s |w x| ∂lebesgue params.N) := by
  obtain ⟨C, hC, hscalar⟩ := phaseError_deficit_bound hs hsq hd hdhalf
  refine ⟨C, hC, ?_⟩
  intro params hqeq hp w hw hwn hA
  have hsqP : s < params.q := by simpa only [hqeq] using hsq
  have hscalarP : ∀ v : ℝ, 0 ≤ v → phaseError params.q v ≤
      8 * delta ^ 2 * v ^ 2 + C * scalarDeficit params.q s v := by
    simpa only [hqeq] using hscalar
  simpa only [hqeq] using phase_error_integral_bound_of_scalar hp hw hwn hs hsqP hA hscalarP

end TfcTf000.AlphaZero
end
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroPhaseCapture
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Every-original-ground interaction and interior-moment capture

F040, shape-proof Section 2 with the admitted direct near/far adaptation.
An arbitrary filter and an arbitrary original-ground family are used; no
subsequence, branch selection, compactness or supplied interaction limit
is a premise. The legal ball comparison and actual uniform envelope force
the normalized interaction to one. The same inequality, with its positive
actual Gamma mass factor, forces the 2p moment to one. The literal source
scalar-deficit integral consequently tends to zero.

This is still a moment/deficit milestone. Strict ball-shape convergence
and critical uniform separation remain separate source consumers.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace TfcTf000.AlphaZero

theorem ground_normalized_interaction_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p ≤ q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i)) :
    Tendsto (fun i => interaction (zeroParameters N p q (alpha i))
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) l (𝓝 (1 : ℝ)) := by
  have hright : Tendsto alpha l (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha, hpos⟩
  have hsmall : ∀ᶠ i in l, alpha i ≤ alphaZeroWindow N p :=
    (ha.eventually (eventually_lt_nhds (alphaZeroWindow_pos hN hp))).mono fun _ h => h.le
  have hball : Tendsto (fun i => interaction (zeroParameters N p q (alpha i)) (ballTrial N))
      l (𝓝 (1 : ℝ)) := by
    simpa only [Function.comp_def] using (ballTrial_interaction_tendsto hN hp hq).comp hright
  have hupper : Tendsto (fun i => kernelMassFactor N (alpha i) +
      rieszConstant N (alpha i) * farCost N p (alphaZeroWindow N p)) l (𝓝 (1 : ℝ)) := by
    simpa only [Function.comp_def] using (alphaZero_upperEnvelope_tendsto hN p).comp hright
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hball hupper ?_ ?_
  · filter_upwards [hu] with i hui
    exact ground_normalized_ball_comparison hui
  · filter_upwards [hu, hsmall] with i hui hs
    have hD := ground_normalized_interaction_upper hui hq hs
    have hM := (ground_normalized_density_data hui hq).2.2
    have hai : 0 < alpha i := hui.isAdmissible.alpha_pos
    have haNi : alpha i < (N : ℝ) := hui.isAdmissible.alpha_lt_N
    have hcoeff : 0 ≤ kernelMassFactor N (alpha i) := by
      rw [kernelMassFactor_eq_rieszConstant hN hai]
      exact (div_pos (mul_pos (rieszConstant_pos hai haNi) (sphereCoefficient_pos hN)) hai).le
    change massL2 (absPow p (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) ≤ 1 at hM
    change interaction (zeroParameters N p q (alpha i))
        (normalizedProfile (zeroParameters N p q (alpha i)) (u i)) ≤
      kernelMassFactor N (alpha i) * massL2 (absPow p
        (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) +
      rieszConstant N (alpha i) * farCost N p (alphaZeroWindow N p) at hD
    have hproduct := mul_le_mul_of_nonneg_left hM hcoeff
    rw [mul_one] at hproduct
    exact hD.trans (add_le_add hproduct (le_refl _))

/-- The actual density L2 moment is captured for every original family,
including the critical parameter value, without a profile-limit premise. -/
theorem ground_normalized_density_mass_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p ≤ q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i)) :
    Tendsto (fun i => massL2 (absPow p
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i)))) l (𝓝 (1 : ℝ)) := by
  have hright : Tendsto alpha l (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha, hpos⟩
  have hD := ground_normalized_interaction_tendsto hN hp hq ha hpos hu
  have hF : Tendsto (fun i => kernelMassFactor N (alpha i)) l (𝓝 (1 : ℝ)) := by
    exact (kernelMassFactor_tendsto_zero hN).comp ha
  have hE : Tendsto (fun i => rieszConstant N (alpha i) *
      farCost N p (alphaZeroWindow N p)) l (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul, Function.comp_def] using
      ((rieszConstant_tendsto_zero hN).mul_const (farCost N p (alphaZeroWindow N p))).comp hright
  have hlower : Tendsto (fun i => (interaction (zeroParameters N p q (alpha i))
        (normalizedProfile (zeroParameters N p q (alpha i)) (u i)) -
      rieszConstant N (alpha i) * farCost N p (alphaZeroWindow N p)) /
        kernelMassFactor N (alpha i)) l (𝓝 (1 : ℝ)) := by
    simpa only [Pi.div_def, Pi.sub_apply, sub_zero, div_one] using (hD.sub hE).div hF one_ne_zero
  have hsmall : ∀ᶠ i in l, alpha i ≤ alphaZeroWindow N p :=
    (ha.eventually (eventually_lt_nhds (alphaZeroWindow_pos hN hp))).mono fun _ h => h.le
  have hFpos : ∀ᶠ i in l, 0 < kernelMassFactor N (alpha i) :=
    hF.eventually (eventually_gt_nhds zero_lt_one)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [hu, hsmall, hFpos] with i hui hs hFi
    rw [div_le_iff₀ hFi]
    have hbound := ground_normalized_interaction_upper hui hq hs
    change interaction (zeroParameters N p q (alpha i))
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i)) ≤
      kernelMassFactor N (alpha i) * massL2 (absPow p
        (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) +
        rieszConstant N (alpha i) * farCost N p (alphaZeroWindow N p) at hbound
    nlinarith
  · filter_upwards [hu] with i hui
    exact (ground_normalized_density_data hui hq).2.2

theorem ground_normalized_two_p_moment_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p ≤ q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i)) :
    Tendsto (fun i => localLq (2 * p)
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) l (𝓝 (1 : ℝ)) := by
  simpa only [density_massL2] using ground_normalized_density_mass_tendsto hN hp hq ha hpos hu

/-- The actual infinite-space source deficit tends to zero; integrability
and both unit moments are derived from the original ground family. -/
theorem ground_normalized_scalarDeficit_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p ≤ q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i)) :
    Tendsto (fun i => ∫ x, scalarDeficit q (2 * p)
      |normalizedProfile (zeroParameters N p q (alpha i)) (u i) x| ∂lebesgue N)
      l (𝓝 (0 : ℝ)) := by
  have hM := ground_normalized_two_p_moment_tendsto hN hp hq ha hpos hu
  have hdiff : Tendsto (fun i => 1 - localLq (2 * p)
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) l (𝓝 (0 : ℝ)) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hM
  apply hdiff.congr'
  filter_upwards [hu] with i hui
  have hparams := hui.isAdmissible
  have had := hui.isPohozaevCompetitor.1
  have hnz := hui.isPohozaevCompetitor.2.1
  exact (scalarDeficit_integral hparams (normalizedProfile_admissible hparams had hnz)
    (by linarith : (2 : ℝ) ≤ 2 * p) hq
    (normalizedProfile_massL2 hparams had hnz) (normalizedProfile_localLq hparams had hnz)).symm

end TfcTf000.AlphaZero
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Every-original-ground threshold error tends to zero

F040, strict shape-proof Section 2. Nonnegativity of the actual normalized
profile is transported through its genuine positive spatial scale. The
scalar constant is chosen before any alpha/state is selected. The literal
source deficit, already captured for every original ground, then forces
both actual integral errors to zero along an arbitrary filter. No error
limit, compactness, measurable representative or fixed branch is an input.
This is the threshold-error consumer, not yet its centered-ball geometry.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace TfcTf000.AlphaZero

theorem ground_normalizedProfile_nonnegativeAE {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) :
    NonnegativeAE (normalizedProfile params u) := by
  have hp := hu.isAdmissible
  have had := hu.isPohozaevCompetitor.1
  have hnz := hu.isPohozaevCompetitor.2.1
  have hc := normalizingAmplitude_pos hp had hnz
  have hell := normalizingRadius_pos hp had hnz
  have hnonnegative : NonnegativeAE u := hu.isSolution.2.1
  have hscaled := (Measure.quasiMeasurePreserving_smul
    (volume : Measure (Space params.N)) hell.ne').ae hnonnegative
  filter_upwards [hscaled] with x hx
  rw [normalizedProfile_apply]
  exact mul_nonneg hc.le hx

theorem ground_normalized_phase_error_integrable {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) (hq : 2 * params.p < params.q) :
    Integrable (fun x => |(normalizedProfile params u - phaseProfile (normalizedProfile params u)) x| ^ 2)
      (lebesgue params.N) ∧
    Integrable (absPow params.q
      (normalizedProfile params u - phaseProfile (normalizedProfile params u))) (lebesgue params.N) := by
  have hp := hu.isAdmissible
  have had := hu.isPohozaevCompetitor.1
  have hnz := hu.isPohozaevCompetitor.2.1
  have hs : (2 : ℝ) < 2 * params.p := by linarith [hp.p_gt_one]
  obtain ⟨C, hC, hi2, hiq, hbound⟩ := normalized_phase_error_bound hp
    (normalizedProfile_admissible hp had hnz) (ground_normalizedProfile_nonnegativeAE hu)
    hs hq (normalizedProfile_massL2 hp had hnz)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  exact ⟨hi2, hiq⟩

/-- The same constant controls every alpha and every original ground in
this arbitrary family; both error integrals are literal original quantities. -/
theorem ground_normalized_phase_error_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p < q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i)) :
    Tendsto (fun i => massL2 (normalizedProfile (zeroParameters N p q (alpha i)) (u i) -
      phaseProfile (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) +
      localLq q (normalizedProfile (zeroParameters N p q (alpha i)) (u i) -
        phaseProfile (normalizedProfile (zeroParameters N p q (alpha i)) (u i)))) l (𝓝 (0 : ℝ)) := by
  have hs : (2 : ℝ) < 2 * p := by linarith
  have hPhi := ground_normalized_scalarDeficit_tendsto hN hp hq.le ha hpos hu
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun i => hb.trans_le
      (add_nonneg (massL2_nonneg _) (localLq_nonneg _ _))
  · intro b hb
    let delta : ℝ := min (1 / 4) (b / 32)
    have hd : 0 < delta := lt_min (by norm_num) (by positivity)
    have hdfour : delta ≤ (1 / 4 : ℝ) := min_le_left _ _
    have hdb : delta ≤ b / 32 := min_le_right _ _
    have hdhalf : delta < (1 / 2 : ℝ) := hdfour.trans_lt (by norm_num)
    have hnear : 8 * delta ^ 2 < b / 2 := by
      nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hdfour)]
    obtain ⟨C, hC, hbound⟩ := normalized_phase_error_bound_uniform hs hq hd hdhalf
    have hsmall : ∀ᶠ i in l, (∫ x, scalarDeficit q (2 * p)
        |normalizedProfile (zeroParameters N p q (alpha i)) (u i) x| ∂lebesgue N) < (b / 2) / C :=
      hPhi.eventually (eventually_lt_nhds (div_pos (half_pos hb) hC))
    filter_upwards [hu, hsmall] with i hui hi
    have hparams := hui.isAdmissible
    have had := hui.isPohozaevCompetitor.1
    have hnz := hui.isPohozaevCompetitor.2.1
    have hI := (hbound (zeroParameters N p q (alpha i)) rfl hparams
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i))
      (normalizedProfile_admissible hparams had hnz) (ground_normalizedProfile_nonnegativeAE hui)
      (normalizedProfile_massL2 hparams had hnz)).2.2
    have htail : C * (∫ x, scalarDeficit q (2 * p)
        |normalizedProfile (zeroParameters N p q (alpha i)) (u i) x| ∂lebesgue N) < b / 2 := by
      simpa only [mul_comm] using (lt_div_iff₀ hC).mp hi
    have hmargin : 8 * delta ^ 2 + C * (∫ x : Space N, scalarDeficit q (2 * p)
        |normalizedProfile (zeroParameters N p q (alpha i)) (u i) x| ∂lebesgue N) < b := by
      linarith
    exact hI.trans_lt hmargin

theorem ground_normalized_phase_massL2_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p < q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i)) :
    Tendsto (fun i => massL2 (normalizedProfile (zeroParameters N p q (alpha i)) (u i) -
      phaseProfile (normalizedProfile (zeroParameters N p q (alpha i)) (u i)))) l (𝓝 (0 : ℝ)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ground_normalized_phase_error_tendsto hN hp hq ha hpos hu) ?_ ?_
  · exact Eventually.of_forall fun _ => massL2_nonneg _
  · exact Eventually.of_forall fun _ => le_add_of_nonneg_right (localLq_nonneg q _)

theorem ground_normalized_phase_localLq_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p < q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i)) :
    Tendsto (fun i => localLq q (normalizedProfile (zeroParameters N p q (alpha i)) (u i) -
      phaseProfile (normalizedProfile (zeroParameters N p q (alpha i)) (u i)))) l (𝓝 (0 : ℝ)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ground_normalized_phase_error_tendsto hN hp hq ha hpos hu) ?_ ?_
  · exact Eventually.of_forall fun _ => localLq_nonneg q _
  · exact Eventually.of_forall fun _ => le_add_of_nonneg_left (massL2_nonneg _)

end TfcTf000.AlphaZero
end
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroPhaseVolume
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Genuine L2 control of the threshold volume

F040, strict shape-proof Section 2. The literal threshold is bounded by
twice the profile, so its L2 membership and finite squared mass are proved
without a support/volume premise. Cauchy--Schwarz applied to the difference
of squares gives an actual modulus for its mass difference from one. The
original every-ground L2 error then forces that mass to one. Radial ball
identification is handled separately and can consume this result.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

theorem phaseStep_norm_le_twice (v : ℝ) : ‖phaseStep v‖ ≤ 2 * ‖v‖ := by
  by_cases hv : (1 / 2 : ℝ) < v
  · have hv0 : 0 < v := by linarith
    simp only [phaseStep, if_pos hv, norm_one, Real.norm_eq_abs, abs_of_pos hv0]
    linarith
  · simp only [phaseStep, if_neg hv, norm_zero]
    exact mul_nonneg (by norm_num) (norm_nonneg v)

theorem phaseProfile_memLp {N : ℕ} {w : Profile N} {r : ℝ≥0∞}
    (hw : MemLp w r (lebesgue N)) : MemLp (phaseProfile w) r (lebesgue N) := by
  apply (hw.norm.const_mul (2 : ℝ)).mono'
    (phaseProfile_aestronglyMeasurable hw.aestronglyMeasurable)
  exact Eventually.of_forall fun x => phaseStep_norm_le_twice (w x)

private theorem mass_integrable_of_memLp_two {N : ℕ} {w : Profile N}
    (hw : MemLp w 2 (lebesgue N)) : Integrable (fun x => |w x| ^ 2) (lebesgue N) := by
  simpa only [Real.norm_eq_abs] using hw.integrable_norm_pow (p := 2) (by decide : (2 : ℕ) ≠ 0)

theorem massL2_phase_le_four {N : ℕ} {w : Profile N} (hw : MemLp w 2 (lebesgue N)) :
    massL2 (phaseProfile w) ≤ 4 * massL2 w := by
  have hIw := mass_integrable_of_memLp_two hw
  have hIp := mass_integrable_of_memLp_two (phaseProfile_memLp hw)
  have hle := integral_mono_ae hIp (hIw.const_mul 4) (Eventually.of_forall fun x => by
    have hbound := phaseStep_norm_le_twice (w x)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hbound
    change |phaseStep (w x)| ^ 2 ≤ 4 * |w x| ^ 2
    nlinarith [mul_self_le_mul_self (abs_nonneg (phaseStep (w x))) hbound])
  rw [integral_const_mul] at hle
  exact hle

theorem massL2_add_phase_le {N : ℕ} {w : Profile N} (hw : MemLp w 2 (lebesgue N)) :
    massL2 (w + phaseProfile w) ≤ 2 * massL2 w + 2 * massL2 (phaseProfile w) := by
  have hIw := mass_integrable_of_memLp_two hw
  have hIp := mass_integrable_of_memLp_two (phaseProfile_memLp hw)
  have hIsum := mass_integrable_of_memLp_two (hw.add (phaseProfile_memLp hw))
  have hmajor : Integrable (fun x => 2 * |w x| ^ 2 + 2 * |phaseProfile w x| ^ 2) (lebesgue N) :=
    ((hIw.const_mul 2).add (hIp.const_mul 2)).congr (Eventually.of_forall fun x => rfl)
  have hle := integral_mono_ae hIsum hmajor (Eventually.of_forall fun x => by
    simp only [Pi.add_apply, sq_abs]
    nlinarith [sq_nonneg (w x - phaseProfile w x)])
  rw [integral_add (hIw.const_mul 2) (hIp.const_mul 2), integral_const_mul, integral_const_mul] at hle
  exact hle

/-- The modulus is paid from actual L2 quantities. Its universal constant
uses the derived phase bound, never a supplied finite-volume estimate. -/
theorem phase_mass_difference_bound {N : ℕ} {w : Profile N}
    (hw : MemLp w 2 (lebesgue N)) (hA : massL2 w = 1) :
    |massL2 (phaseProfile w) - 1| ≤
      massL2 (w - phaseProfile w) ^ ((1 : ℝ) / 2) * (10 : ℝ) ^ ((1 : ℝ) / 2) := by
  have hP := phaseProfile_memLp hw
  have hIw := mass_integrable_of_memLp_two hw
  have hIp := mass_integrable_of_memLp_two hP
  have hMs := massL2_add_phase_le hw
  have hMp := massL2_phase_le_four hw
  have hM10 : massL2 (w + phaseProfile w) ≤ 10 := by rw [hA] at hMs hMp; linarith
  have hdifference : massL2 w - massL2 (phaseProfile w) =
      ∫ x, (w - phaseProfile w) x * (w + phaseProfile w) x ∂lebesgue N := by
    unfold massL2
    rw [← integral_sub hIw hIp]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change |w x| ^ 2 - |phaseProfile w x| ^ 2 =
        (w x - phaseProfile w x) * (w x + phaseProfile w x)
      rw [sq_abs, sq_abs]
      ring
  have hholder : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hH : (∫ x, |(w - phaseProfile w) x| * |(w + phaseProfile w) x| ∂lebesgue N) ≤
      massL2 (w - phaseProfile w) ^ ((1 : ℝ) / 2) *
        massL2 (w + phaseProfile w) ^ ((1 : ℝ) / 2) := by
    have hHraw := integral_mul_norm_le_Lp_mul_Lq (E := ℝ)
      (f := w - phaseProfile w) (g := w + phaseProfile w) hholder
      (by simpa using hw.sub hP) (by simpa using hw.add hP)
    simpa only [Real.norm_eq_abs, Real.rpow_two, massL2] using hHraw
  calc
    |massL2 (phaseProfile w) - 1| = |massL2 w - massL2 (phaseProfile w)| := by
      rw [hA]
      exact abs_sub_comm _ _
    _ = |∫ x, (w - phaseProfile w) x * (w + phaseProfile w) x ∂lebesgue N| := by rw [hdifference]
    _ ≤ ∫ x, |(w - phaseProfile w) x| * |(w + phaseProfile w) x| ∂lebesgue N := by
      simpa only [Real.norm_eq_abs, abs_mul] using
        norm_integral_le_integral_norm (fun x => (w - phaseProfile w) x * (w + phaseProfile w) x)
    _ ≤ massL2 (w - phaseProfile w) ^ ((1 : ℝ) / 2) *
        massL2 (w + phaseProfile w) ^ ((1 : ℝ) / 2) := hH
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (massL2_nonneg _) hM10 (by norm_num))
      (Real.rpow_nonneg (massL2_nonneg _) _)

/-- Every original family has threshold squared mass tending to one.
With the separately derived radial ball this is its actual volume limit. -/
theorem ground_normalized_phase_mass_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p < q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i)) :
    Tendsto (fun i => massL2 (phaseProfile
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i)))) l (𝓝 (1 : ℝ)) := by
  have hE := ground_normalized_phase_massL2_tendsto hN hp hq ha hpos hu
  have hroot : Tendsto (fun i => massL2
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i) -
        phaseProfile (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) ^ ((1 : ℝ) / 2) *
        (10 : ℝ) ^ ((1 : ℝ) / 2)) l (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using
      (hE.rpow_const_nhds_zero (by norm_num : (0 : ℝ) < 1 / 2)).mul_const ((10 : ℝ) ^ ((1 : ℝ) / 2))
  have hbound : ∀ᶠ i in l, |massL2 (phaseProfile
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) - 1| ≤
      massL2 (normalizedProfile (zeroParameters N p q (alpha i)) (u i) -
        phaseProfile (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) ^ ((1 : ℝ) / 2) *
        (10 : ℝ) ^ ((1 : ℝ) / 2) := by
    filter_upwards [hu] with i hui
    have hparams := hui.isAdmissible
    have had := hui.isPohozaevCompetitor.1
    have hnz := hui.isPohozaevCompetitor.2.1
    exact phase_mass_difference_bound (normalizedProfile_admissible hparams had hnz).1
      (normalizedProfile_massL2 hparams had hnz)
  have habs : Tendsto (fun i => |massL2 (phaseProfile
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) - 1|) l (𝓝 (0 : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hroot
      (Eventually.of_forall fun _ => abs_nonneg _) hbound
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs] using habs

end TfcTf000.AlphaZero
end
end

-- Conjectures.Tfc.Tf039.OriginalRadial
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# The literal all-radii original-ground symmetry interface

Claim TfcTf000-F029, additive completion of the frozen weak positive-radius
symmetry chain. The existing original solution theorem supplies L-infinity
membership. A positive-volume inner strip transfers its finite essential
cap to every positive radius of the actual antitone weak representative.
Assigning that derived cap at radius zero yields the literal NNReal
antitone representative without changing the original profile off a null
set. No origin bound, radiality or extra regularity is an input to the
final original-ground consumer.

All preceding passed source files remain unchanged. Root owns promotion
and actual trust-zero checks; independent proof/fidelity acceptance is
separate from this author candidate.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.RadialBoundary

open ShellAverages

theorem WeakRadialWitness.radial_le_of_ae_bound {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) (hN : 1 ≤ N) {M : ℝ}
    (hbound : ∀ᵐ x ∂lebesgue N, u x ≤ M) {r : ℝ} (hr : 0 < r) :
    w.radial r ≤ M := by
  have hP : ∀ᵐ x ∂lebesgue N, u x = w.radial ‖x‖ ∧ u x ≤ M :=
    w.ae_eq.and hbound
  obtain ⟨x, hxstrip, hxeq, hxbound⟩ := exists_mem_innerStrip_of_ae hN hr
    (half_pos hr) (half_lt_self hr) hP
  have hx0 : 0 < ‖x‖ := by
    have hxlo : r - r / 2 < ‖x‖ := hxstrip.1
    linarith
  have hxr : ‖x‖ < r := hxstrip.2
  have hle : w.radial r ≤ w.radial ‖x‖ := w.antitone hx0 hr hxr.le
  rw [← hxeq] at hle
  exact hle.trans hxbound

theorem WeakRadialWitness.radialNonincreasingAtOrigin_of_ae_bound
    {N : ℕ} {u : Profile N} (w : WeakRadialWitness u) (hN : 1 ≤ N) {M : ℝ}
    (hbound : ∀ᵐ x ∂lebesgue N, u x ≤ M) :
    RadialNonincreasingAtOrigin u := by
  classical
  let f : NNReal → ℝ := fun r => if r = 0 then M else w.radial (r : ℝ)
  have hf : Antitone f := by
    intro r s hrs
    by_cases hr : r = 0
    · by_cases hs : s = 0
      · simp only [f, hr, hs, if_pos rfl, le_refl]
      · have hs0 : (0 : ℝ) < (s : ℝ) := by
          exact_mod_cast (pos_iff_ne_zero.mpr hs : 0 < s)
        simpa only [f, hr, if_pos rfl, if_neg hs] using
          w.radial_le_of_ae_bound hN hbound hs0
    · have hr0 : (0 : ℝ) < (r : ℝ) := by
        exact_mod_cast (pos_iff_ne_zero.mpr hr : 0 < r)
      have hspos : (0 : NNReal) < s := (pos_iff_ne_zero.mpr hr).trans_le hrs
      have hs : s ≠ 0 := hspos.ne'
      have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hspos
      simp only [f, if_neg hr, if_neg hs]
      exact w.antitone hr0 hs0 (by exact_mod_cast hrs)
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ 0 := by
    simpa [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  refine ⟨f, hf, ?_⟩
  filter_upwards [w.ae_eq, hne] with x hx hxne
  have hxnorm : ‖x‖₊ ≠ 0 := nnnorm_ne_zero_iff.mpr hxne
  change u x = if ‖x‖₊ = 0 then M else w.radial (‖x‖₊ : ℝ)
  simpa only [if_neg hxnorm, coe_nnnorm] using hx

theorem WeakRadialWitness.radialNonincreasingAtOrigin_of_original_ground
    {params : Parameters} {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) : RadialNonincreasingAtOrigin u := by
  have hess : eLpNormEssSup u (lebesgue params.N) < ⊤ := by
    exact eLpNormEssSup_le_eLpNorm_top.trans_lt (hu.isSolution.memLp_top hu.isAdmissible).eLpNorm_lt_top
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.1 hess
  have hbound : ∀ᵐ x ∂lebesgue params.N, u x ≤ (C : ℝ) := by
    filter_upwards [hC] with x hx
    have hxnorm : ‖u x‖ ≤ (C : ℝ) := by
      simpa only [coe_nnnorm] using (NNReal.coe_le_coe.mpr hx)
    exact (le_abs_self (u x)).trans (by simpa only [Real.norm_eq_abs] using hxnorm)
  exact w.radialNonincreasingAtOrigin_of_ae_bound hu.isAdmissible.1 hbound

end TfcTf000.RadialBoundary

namespace TfcTf000.OriginalSymmetry

open RadialBoundary

/-- The exact frozen U-SYMMETRY predicate, with the original ground input and
all real own-P competitors retained. The radius-zero cap is proved above. -/
theorem everyGroundStateHasRadialTranslation (params : Parameters) :
    EveryGroundStateHasRadialTranslation params := by
  intro u hu
  obtain ⟨v, hv, htrans, hw⟩ := original_ground_has_translated_weakRadialWitness hu
  obtain ⟨w⟩ := hw
  obtain ⟨f, hf, hfae⟩ := w.radialNonincreasingAtOrigin_of_original_ground hv
  obtain ⟨a, ha⟩ := htrans
  have hshift : translate (-a) u =ᵐ[lebesgue params.N] v := by
    simpa only [translate_neg_translate] using translate_ae_eq (-a) ha
  exact ⟨-a, f, hf, hshift.trans hfae⟩

end TfcTf000.OriginalSymmetry
end
end

end TF075Prior
