import Conjectures.Tfc.Tf039.CriticalProfileAttainment
import Conjectures.Tfc.Tf039.CriticalProfileDensityEuler
import Conjectures.Tfc.Tf039.CriticalProfilePartialRoots
import Conjectures.Tfc.Tf039.AlphaZeroFixedTrialFirstOrder
import Conjectures.Tfc.Tf001.SmallSetInteraction
import Conjectures.Tfc.Tf039.AlphaZeroPolar
import Conjectures.Tfc.Tf039.OriginalRadial
import Conjectures.Tfc.Tf000.ConstraintConsequences
import Conjectures.Tfc.Tf039.TF039RoughStrictEnergy20261016V2
import Conjectures.Tfc.Tf039.TF039FullM1CaptureBridge20261016

/-
TF033. Sources: Goldbach Proofs Tfc.Tf000, Tf001 and Tf039 (imports above).
For the subunit moment we use height coordinates, a dilation to unit mass
and the strict midpoint excess. A small-radius absorption estimate for
the original equation supplies a bound at the origin for the limiting profile.
-/

noncomputable section
open MeasureTheory Filter TfcTf000 TfcTf000.CriticalProfile
open scoped Topology ENNReal

namespace TF33

def ballEnergy (N : ℕ) (a : ℝ) : ℝ :=
  rieszDensityEnergy N a (AlphaZero.ballTrial N)

def low (N : ℕ) (p a : ℝ) : ℝ :=
  ballEnergy N a * (1 - a / ((N : ℝ) * (p - 1)))

theorem euler_lower {N : ℕ} (hN : 1 ≤ N) {p a : ℝ} (hp : 2 < p)
    {u : Profile N} (hu : IsGroundState (AlphaZero.zeroParameters N p (2*p) a) u) :
    ∃ g : Profile N, centeredNormalizedDensity N p a u =ᵐ[lebesgue N] g ∧
      Measurable g ∧ (∀ x, 0 ≤ g x) ∧ Integrable g (lebesgue N) ∧
      (∫ x, g x ∂lebesgue N) ≤ 2 ∧
      ∀ᵐ x ∂lebesgue N, 0 < g x → low N p a * g x ≤
        SmallSetInteraction.densityPotential N a g x := by
  have ha : 0 < a := hu.isAdmissible.alpha_pos
  have haN : a < (N : ℝ) := hu.isAdmissible.alpha_lt_N
  have hN0 : (0 : ℝ) < N := ha.trans haN
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hac : a < (N : ℝ) * (p - 1) := by nlinarith
  obtain ⟨g, hgm, hnn, hg, hae, hE⟩ :=
    (every_original_centered_density_class hu).exists_measurable_nonnegative_representative
  have hmax : rieszDensityEnergy N a g = unitDensitySupremum N p a := by
    refine le_antisymm (hg.rieszDensityEnergy_le_supremum hN hp1 ha haN hac) ?_
    unfold unitDensitySupremum
    refine csSup_le ⟨_, g, hg, rfl⟩ ?_
    rintro d ⟨t, ht, rfl⟩
    rw [hE a]
    exact original_centered_pairEnergy_ge_every_density hN hp1 hu ht
  have hL : Integrable (absPow p (densityRoot p g)) (lebesgue N) ∧
      (∫ x, |absPow p (densityRoot p g) x| ∂lebesgue N) ≤ 2 :=
    AlphaZero.normalized_density_L1_of_two_le_p hu.isAdmissible
      (hg.root_admissible hp0 a) hp.le le_rfl (hg.root_massL2 hp0) (hg.root_localLq hp0)
  have heq := densityRoot_density_ae hp0 hg.nonnegative
  refine ⟨g, hae, hgm, hnn, hL.1.congr heq, ?_, ?_⟩
  · refine le_trans (le_of_eq (integral_congr_ae ?_)) hL.2
    filter_upwards [heq] with x hx
    rw [hx, abs_of_nonneg (hnn x)]
  have hball : DensityClass N (2 / p) (AlphaZero.ballTrial N) :=
    ball_density_class hN (div_pos two_pos hp0)
  have hcomp : ballEnergy N a ≤ rieszDensityEnergy N a g := by
    rw [hmax]
    exact hball.rieszDensityEnergy_le_supremum hN hp1 ha haN hac
  have hpos := hg.rieszDensityEnergy_pos hN hp1 ha haN hac
  have hd : 0 < (N : ℝ) * (p - 1) := ha.trans hac
  have hfac : 0 ≤ 1 - a / ((N : ℝ) * (p - 1)) :=
    sub_nonneg.mpr ((div_lt_one hd).mpr hac).le
  filter_upwards [hg.densityEuler_on_positive_set hN hp1 ha haN hac hgm hmax] with x hx
  intro hpx
  rw [hx hpx, low, mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right hcomp (mul_nonneg hfac hpx.le)) ?_
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (mul_nonneg (div_nonneg (div_nonneg (mul_nonneg hp0.le ha.le) hd.le) hp0.le)
      (Real.rpow_nonneg hpx.le _))) hpos.le

end TF33
end

noncomputable section
open MeasureTheory Filter TfcTf000 TfcTf000.CriticalProfile
open scoped Topology ENNReal

namespace TF33

open TfcTf000.AlphaZero

def nearMass (N : ℕ) (r a : ℝ) : ℝ := r ^ a * kernelMassFactor N a

def farCap (N : ℕ) (r a : ℝ) : ℝ := rieszConstant N a * r ^ (a - (N : ℝ))

private theorem first_gap {N : ℕ} (hN : 1 ≤ N) (p : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun a => (low N p a - nearMass N r a) / a) (𝓝[>] (0 : ℝ))
      (𝓝 (criticalForm (ballTrial N) - 1 / ((N : ℝ) * (p - 1)) -
        Real.log r - firstCoefficient N)) := by
  let L : ℝ := (N : ℝ) * (p - 1)
  have hid : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hB : Tendsto (fun a : ℝ => (ballEnergy N a - 1) / a)
      (𝓝[>] 0) (𝓝 (criticalForm (ballTrial N))) :=
    ballTrial_pairEnergy_first_order_tendsto hN
  have hf : Tendsto (fun a : ℝ => 1 - a / L) (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_div, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hid.div_const L)
  have hpow : Tendsto (fun a : ℝ => (r ^ a - 1) / a) (𝓝[>] 0) (𝓝 (Real.log r)) := by
    simpa only [zero_add, Real.rpow_zero, one_mul, mul_one, smul_eq_mul, div_eq_mul_inv,
      mul_comm] using (Real.hasStrictDerivAt_const_rpow hr (0 : ℝ)).hasDerivAt.tendsto_slope_zero_right
  have hK := (kernelMassFactor_tendsto_zero hN).mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hlim := ((((hB.mul hf).sub_const (1 / L)).sub (hpow.mul hK))).sub
    (kernelMassFactor_first_order hN)
  simp only [mul_one] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha0 : (0 : ℝ) < a := ha
  dsimp only [low, nearMass, L]
  apply (eq_div_iff ha0.ne').2
  simp only [sub_mul, mul_right_comm ((ballEnergy N a - 1) / a) _ a,
    mul_right_comm ((r ^ a - 1) / a) _ a, div_mul_cancel₀ _ ha0.ne']
  ring

theorem uniform_split {N : ℕ} (hN : 1 ≤ N) (p : ℝ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ),
      nearMass N r a + a ≤ low N p a ∧ 2 * farCap N r a ≤ C * a := by
  let r := Real.exp (criticalForm (ballTrial N) - 1 / ((N : ℝ) * (p - 1)) -
    firstCoefficient N - 2)
  have hr : 0 < r := Real.exp_pos _
  have hgap := first_gap hN p hr
  have hgt : (1 : ℝ) < criticalForm (ballTrial N) - 1 / ((N : ℝ) * (p - 1)) -
        Real.log r - firstCoefficient N := by
    rw [show Real.log r = _ from Real.log_exp _]
    linarith
  have hid : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpow : Tendsto (fun a : ℝ => r ^ (a - (N : ℝ))) (𝓝[>] 0)
      (𝓝 (r ^ ((0 : ℝ) - (N : ℝ)))) :=
    (Real.hasStrictDerivAt_const_rpow hr _).hasDerivAt.continuousAt.tendsto.comp
      (hid.sub_const (N : ℝ))
  have hfar := ((rieszConstant_div_alpha_tendsto hN).mul hpow).const_mul (2 : ℝ)
  let t := 2 * (1 / sphereCoefficient N * r ^ ((0 : ℝ) - (N : ℝ)))
  refine ⟨r, |t| + 1, hr, by positivity, ?_⟩
  have hlt : t < |t| + 1 := by linarith [le_abs_self t]
  filter_upwards [hgap.eventually (lt_mem_nhds hgt), hfar.eventually (gt_mem_nhds hlt),
      self_mem_nhdsWithin] with a h1 h2 ha
  have ha0 : (0 : ℝ) < a := ha
  have hb := (lt_div_iff₀ ha0).mp h1
  refine ⟨by linarith, (div_le_iff₀ ha0).mp ?_⟩
  calc
    _ = 2 * (rieszConstant N a / a * r ^ (a - (N : ℝ))) := by unfold farCap; ring
    _ ≤ _ := le_of_lt h2

end TF33
end

noncomputable section
open MeasureTheory Filter TfcTf000 TfcTf000.CriticalProfile
open scoped Topology ENNReal

namespace TF33

open TfcTf000.SmallSetInteraction

private theorem cutoff_mass {N : ℕ} (hN : 1 ≤ N) {a r : ℝ} (ha : 0 < a)
    (haN : a < (N : ℝ)) (hr : 0 < r) :
    (∫ x, kernelCutoff N a r x ∂lebesgue N) = nearMass N r a := by
  have h := AlphaZero.rieszNear_integral hN ha haN
  unfold rieszNearKernel at h
  rw [integral_indicator measurableSet_ball] at h
  unfold kernelCutoff nearMass
  rw [integral_indicator measurableSet_ball, kernel_ball_integral_scale hr]
  exact congrArg (r ^ a * ·) h

private theorem cutoff_prod {N : ℕ} {K B : Profile N} (hK : Integrable K (lebesgue N))
    (hB : Integrable B (lebesgue N)) :
    Integrable (fun z : Space N × Space N => K (z.1 - z.2) * B z.2)
      ((lebesgue N).prod (lebesgue N)) := by
  dsimp only [lebesgue] at hK hB ⊢
  exact (measurePreserving_sub_prod (volume : Measure (Space N)) volume).integrable_comp_of_integrable
    (hK.mul_prod hB)

private theorem row_majorant {N : ℕ} {a r C : ℝ} (ha : 0 < a)
    (haN : a < (N : ℝ)) (hr : 0 < r) (z : Space N) {t : ℝ} (ht : 0 ≤ t) :
    rieszKernel N a z * t ≤ kernelCutoff N a r z * C +
      kernelCutoff N a r z * max (t - C) 0 + farCap N r a * t := by
  by_cases hz : z ∈ Metric.ball (0 : Space N) r
  · have hf : 0 ≤ farCap N r a :=
      mul_nonneg (rieszConstant_pos ha haN).le (Real.rpow_nonneg hr.le _)
    simp only [kernelCutoff, Set.indicator_of_mem hz, ← mul_add]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hf ht))
    exact mul_le_mul_of_nonneg_left (by linarith [le_max_left (t-C) 0])
      (rieszKernel_nonneg ha haN z)
  · have hz' : r ≤ ‖z‖ := le_of_not_gt (by
      simpa only [Metric.mem_ball, dist_zero_right] using hz)
    simp only [kernelCutoff, Set.indicator_of_notMem hz, zero_mul, zero_add]
    rw [rieszKernel_eq_norm_rpow haN]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr hz' (sub_nonpos.mpr haN.le))
      (rieszConstant_pos ha haN).le) ht

private theorem row_bound {N : ℕ} (hN : 1 ≤ N) {a r C : ℝ} (ha : 0 < a)
    (haN : a < (N : ℝ)) (hr : 0 < r) {g : Profile N}
    (hnn : ∀ x, 0 ≤ g x) (hi : Integrable g (lebesgue N)) (hL : (∫ x, g x ∂lebesgue N) ≤ 2)
    (x : Space N) (hx : Integrable
      (fun y => kernelCutoff N a r (x - y) * max (g y - C) 0) (lebesgue N)) :
    densityPotential N a g x ≤ nearMass N r a * C +
      (∫ y, kernelCutoff N a r (x - y) * max (g y - C) 0 ∂lebesgue N) + 2 * farCap N r a := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  letI : (lebesgue N).IsNegInvariant := by unfold lebesgue; infer_instance
  have hf : 0 ≤ farCap N r a :=
    mul_nonneg (rieszConstant_pos ha haN).le (Real.rpow_nonneg hr.le _)
  have hc := ((kernelCutoff_integrable hN ha haN r).comp_sub_left x).mul_const C
  have hcx : Integrable (fun y => kernelCutoff N a r (x - y) * C +
      kernelCutoff N a r (x - y) * max (g y - C) 0) (lebesgue N) := hc.add hx
  have hfar := hi.const_mul (farCap N r a)
  calc
    _ ≤ ∫ y, kernelCutoff N a r (x - y) * C +
        kernelCutoff N a r (x - y) * max (g y - C) 0 + farCap N r a * g y ∂lebesgue N := by
      unfold densityPotential
      refine integral_mono_of_nonneg ?_ ((hc.add hx).add hfar) ?_
      · exact Eventually.of_forall fun y => mul_nonneg (rieszKernel_nonneg ha haN _) (hnn y)
      · exact Eventually.of_forall fun y => row_majorant ha haN hr (x - y) (hnn y)
    _ ≤ _ := by
      rw [integral_add hcx hfar, integral_add hc hx, integral_mul_const,
        integral_sub_left_eq_self (kernelCutoff N a r) (lebesgue N) x, cutoff_mass hN ha haN hr,
        integral_const_mul, mul_comm (farCap N r a)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hL hf)

/-- Absorb the positive excess above a fixed threshold in L¹. No a priori
essential bound for the individual density is needed. -/
theorem absorb {N : ℕ} (hN : 1 ≤ N) {p a r C : ℝ} (ha : 0 < a)
    (haN : a < (N : ℝ)) (hr : 0 < r) (hC : 0 ≤ C)
    (hgap : nearMass N r a + a ≤ low N p a) (hcap : 2 * farCap N r a ≤ C * a)
    {g : Profile N} (hm : Measurable g) (hnn : ∀ x, 0 ≤ g x)
    (hi : Integrable g (lebesgue N)) (hL : (∫ x, g x ∂lebesgue N) ≤ 2)
    (he : ∀ᵐ x ∂lebesgue N, 0 < g x → low N p a * g x ≤ densityPotential N a g x) :
    ∀ᵐ x ∂lebesgue N, g x ≤ C := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  let B : Profile N := fun y => max (g y - C) 0
  have hB0 : ∀ x, 0 ≤ B x := fun x => le_max_right _ _
  have hBm : Measurable B := (hm.sub measurable_const).max measurable_const
  have hB : Integrable B (lebesgue N) := by
    refine hi.mono' hBm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hB0 x)]
    exact max_le (sub_le_self _ hC) (hnn x)
  have hprod := cutoff_prod (kernelCutoff_integrable hN ha haN r) hB
  have hrow : (fun x => low N p a * B x) ≤ᵐ[lebesgue N]
      (fun x => ∫ y, kernelCutoff N a r (x - y) * B y ∂lebesgue N) := by
    filter_upwards [hprod.prod_right_ae, he] with x hx hev
    by_cases h : C < g x
    · have h1 := (hev (hC.trans_lt h)).trans (row_bound hN ha haN hr (C := C) hnn hi hL x hx)
      have h2 := mul_le_mul_of_nonneg_right hgap hC
      change low N p a * g x ≤ nearMass N r a * C +
        (∫ y, kernelCutoff N a r (x - y) * B y ∂lebesgue N) + 2 * farCap N r a at h1
      rw [show B x = g x - C from max_eq_left (sub_nonneg.mpr h.le)]
      linarith only [h1, h2, hcap]
    · rw [show B x = 0 from max_eq_right (sub_nonpos.mpr (le_of_not_gt h)), mul_zero]
      exact integral_nonneg fun y => mul_nonneg (kernelCutoff_nonneg ha haN _) (hB0 y)
  have hineq := integral_mono_ae (hB.const_mul (low N p a)) hprod.integral_prod_left hrow
  change (∫ x, low N p a * B x ∂lebesgue N) ≤
    ∫ x, ∫ y, kernelCutoff N a r (x - y) * B y ∂lebesgue N ∂lebesgue N at hineq
  rw [integral_const_mul, integral_integral_swap
    (f := fun x y => kernelCutoff N a r (x - y) * B y) hprod] at hineq
  simp_rw [integral_mul_const, integral_sub_right_eq_self (kernelCutoff N a r),
    cutoff_mass hN ha haN hr, integral_const_mul] at hineq
  have hz : (∫ x, B x ∂lebesgue N) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hB0)
    by_contra! hpos
    exact (not_lt.mpr hineq) (mul_lt_mul_of_pos_right
      (lt_of_lt_of_le (lt_add_of_pos_right _ ha) hgap) hpos)
  filter_upwards [(integral_eq_zero_iff_of_nonneg hB0 hB).mp hz] with x hx
  have hle : g x - C ≤ B x := le_max_left _ _
  exact sub_nonpos.mp (hle.trans hx.le)

end TF33
end

noncomputable section
open MeasureTheory Filter TfcTf000 TfcTf000.CriticalProfile
open scoped Topology ENNReal

namespace TF33

theorem limit_bounded {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 2 < p)
    {a : ℕ → ℝ} {u : ℕ → Profile N} (ha : Tendsto a atTop (𝓝 (0 : ℝ)))
    (hu : ∀ j, IsGroundState (AlphaZero.zeroParameters N p (2*p) (a j)) (u j))
    {f : Profile N} (hlim : ∀ᵐ x ∂lebesgue N, Tendsto
      (fun j => centeredNormalizedDensity N p (a j) (u j) x) atTop (𝓝 (f x))) :
    ∃ C : ℝ, ∀ᵐ x ∂lebesgue N, f x ≤ C := by
  obtain ⟨r, C, hr, hC, hsplit⟩ := uniform_split hN p
  have ha' : Tendsto a atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha, Eventually.of_forall fun j => (hu j).isAdmissible.alpha_pos⟩
  have he : ∀ᶠ j in atTop, ∀ᵐ x ∂lebesgue N,
      centeredNormalizedDensity N p (a j) (u j) x ≤ C := by
    filter_upwards [ha'.eventually hsplit] with j hj
    obtain ⟨g, hae, hm, hnn, hi, hL, hEuler⟩ := euler_lower hN hp (hu j)
    have hbound := absorb hN (hu j).isAdmissible.alpha_pos (hu j).isAdmissible.alpha_lt_N
      hr hC hj.1 hj.2 hm hnn hi hL hEuler
    filter_upwards [hae, hbound] with x hx hbx
    exact hx.le.trans hbx
  obtain ⟨k, hk⟩ := eventually_atTop.1 he
  have hall : ∀ᵐ x ∂lebesgue N, ∀ j : ℕ, k ≤ j →
      centeredNormalizedDensity N p (a j) (u j) x ≤ C := by
    refine ae_all_iff.mpr fun j => ?_
    by_cases hj : k ≤ j
    · exact (hk j hj).mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ h => (hj h).elim
  refine ⟨C, ?_⟩
  filter_upwards [hall, hlim] with x hx hxl
  exact le_of_tendsto hxl (eventually_atTop.2 ⟨k, hx⟩)

end TF33
end

noncomputable section
open MeasureTheory Filter TfcTf000 TfcTf000.CriticalProfile
open scoped Topology ENNReal

namespace TF33

open Set

def Center {N : ℕ} (u : Profile N) : Prop :=
  ∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ ∀ᵐ x ∂lebesgue N, u x = f ‖x‖

private theorem ae_off_origin {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ x ∂lebesgue N, x ≠ (0 : Space N) := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)

theorem center_limit {N : ℕ} (hN : 1 ≤ N) {u : Profile N} (hc : CenteredRadial u)
    (hb : ∃ C : ℝ, ∀ᵐ x ∂lebesgue N, u x ≤ C) : Center u := by
  obtain ⟨f, hf, _, hae⟩ := hc
  obtain ⟨C, hC⟩ := hb
  refine ⟨fun r => if r = 0 then C else min C (f r), ?_, ?_⟩
  · intro r hr s _ hrs
    by_cases hr0 : r = 0
    · by_cases hs : s = 0 <;> simp [hr0, hs]
    · have hpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      have hs : 0 < s := hpos.trans_le hrs
      simp only [if_neg hs.ne', if_neg hr0]
      exact min_le_min le_rfl (hf hpos hs hrs)
  · filter_upwards [hae, hC, ae_off_origin hN] with x hx hbx hne
    simp only [OriginalRearrangement.radialRepresentative, if_neg hne] at hx
    rw [if_neg (norm_ne_zero_iff.mpr hne), ← hx, min_eq_right hbx]

theorem center_ground {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) :
    ∃ a : Space params.N, Center (fun x => u (a+x)) := by
  obtain ⟨a, f, hf, hae⟩ := OriginalSymmetry.everyGroundStateHasRadialTranslation params u hu
  refine ⟨-a, fun r => f r.toNNReal, ?_, ?_⟩
  · exact fun _ _ _ _ hrs => hf (Real.toNNReal_mono hrs)
  · filter_upwards [hae] with x hx
    have he : ‖x‖.toNNReal = ‖x‖₊ := by
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (norm_nonneg x), coe_nnnorm]
    simpa only [TfcTf000.translate, sub_eq_neg_add, he] using hx

theorem center_radial {N : ℕ} (hN : 1 ≤ N) {u : Profile N} (hc : Center u)
    (hn : NonnegativeAE u) : CenteredRadial u := by
  obtain ⟨f, hf, hae⟩ := hc
  refine ⟨fun r => max (f r) 0, ?_, fun _ _ => le_max_right _ _, ?_⟩
  · intro r hr s hs hrs
    exact max_le_max (hf (Ioi_subset_Ici_self hr) (Ioi_subset_Ici_self hs) hrs) le_rfl
  · filter_upwards [hae, hn, ae_off_origin hN] with x hx hnn hne
    simp only [OriginalRearrangement.radialRepresentative, if_neg hne, ← hx,
      max_eq_left hnn]

end TF33
end

noncomputable section
open MeasureTheory Filter TfcTf000 TfcTf000.CriticalProfile
open scoped Topology ENNReal

namespace TF33

open TfcTf000.AlphaZero TfcTf000.OriginalRearrangement

def rawDensity {N : ℕ} (p : ℝ) (u : Profile N) (y : Space N) : Profile N :=
  let A := massL2 u
  let B := localLq (2*p) u
  let c := (A / B) ^ (1 / (2 - 2/p))
  let d := (1 / (c^2 * B)) ^ (1 / (N : ℝ))
  fun x => c * |u (y + d⁻¹ • x)| ^ p

def rawRoot {N : ℕ} (p : ℝ) (u : Profile N) (y : Space N) : Profile N :=
  fun x => (rawDensity p u y x) ^ (1 / p)

private theorem canonical_translation {params : Parameters} {u : Profile params.N}
    {y : Space params.N} (hu : IsGroundState params u) (hc : Center (fun x => u (y+x))) :
    schwarzRearrangement u =ᵐ[lebesgue params.N] TfcTf000.translate (-y) u := by
  have hc' : Center (TfcTf000.translate (-y) u) := by
    change Center (fun x => u (x - -y))
    simpa only [sub_neg_eq_add, add_comm] using hc
  have hnn := (nonnegativeAE_translate_iff (-y) u).mpr hu.isSolution.2.1
  obtain ⟨f, hf, hfp, heq⟩ := center_radial hu.isAdmissible.1 hc' hnn
  have hsrc := (original_ground_rearrangement hu).2.1
  have hmt := (memLp_translate hu.isSolution.1.1 (-y)).aestronglyMeasurable.aemeasurable
  have hm := hmt.congr heq
  have hs : IsSymmetricDecreasingRearrangement u (radialRepresentative f) := by
    refine ⟨hsrc.source_measurable, hsrc.source_nonnegative, hsrc.source_positive_superlevels_finite,
      hm, radialRepresentative_nonnegative hfp, ⟨f, hf, hfp, ?_⟩, ?_⟩
    · intro x hx
      simp only [radialRepresentative, if_neg hx]
    · intro t _
      have h := (ProbabilityTheory.IdentDistrib.of_ae_eq hm heq.symm).trans
        (identDistrib_translate hsrc.source_measurable (-y))
      exact h.measure_mem_eq measurableSet_Ioi
  exact (schwarzRearrangement_ae_eq_of_spec hu.isAdmissible.1 hs).trans heq.symm

private theorem gauge_factors {p A B : ℝ} (hp : 2 < p) (hA : 0 < A) (hB : 0 < B) :
    let b := (A / B) ^ (2*p - 2)⁻¹
    let c := (A / B) ^ (1 / (2 - 2/p))
    c = b ^ p ∧ c^2 * B = b^2 * A := by
  intro b c
  have hq : 0 < 2 * p - 2 := by linarith
  have hp0 : 0 < p := two_pos.trans hp
  have hm : 0 < 2 - 2 / p := by
    exact sub_pos.mpr ((div_lt_iff₀ hp0).mpr (by linarith))
  have hr := div_pos hA hB
  have hb : 0 < b := Real.rpow_pos_of_pos hr _
  have hc : c = b ^ p := by
    unfold c b
    rw [← Real.rpow_mul hr.le]
    congr 1
    field_simp
  refine ⟨hc, ?_⟩
  have hbq : b ^ (2 * p - 2) = A / B := Real.rpow_inv_rpow hr.le hq.ne'
  calc
    c^2 * B = (b ^ (2*p - 2) * b^2) * B := by
      have he : p * (↑(2:ℕ) : ℝ) = 2*p - 2 + ↑(2:ℕ) := by push_cast; ring
      rw [hc, ← Real.rpow_natCast (b ^ p) 2, ← Real.rpow_natCast b 2, ← Real.rpow_mul hb.le,
        ← Real.rpow_add hb, he]
    _ = _ := by
      rw [hbq, mul_right_comm, div_mul_cancel₀ _ hB.ne', mul_comm]

private theorem shifted_gauge {P : Parameters} {u : Profile P.N} {y : Space P.N}
    (hu : IsGroundState P u) (hc : Center (fun x => u (y+x))) :
    ∀ᵐ x ∂lebesgue P.N, normalizedProfile P (schwarzRearrangement u) x =
      normalizingAmplitude P u * u (y + normalizingRadius P u • x) := by
  letI : (lebesgue P.N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hv := (original_ground_rearrangement hu).1
  have hb : normalizingAmplitude P (schwarzRearrangement u) = normalizingAmplitude P u := by
    unfold normalizingAmplitude
    rw [hv.common_massL2 hu, hv.common_localLq hu]
  have hr : normalizingRadius P (schwarzRearrangement u) = normalizingRadius P u := by
    unfold normalizingRadius
    rw [hb, hv.common_massL2 hu]
  have hr0 := normalizingRadius_pos hu.isAdmissible hu.isPohozaevCompetitor.1
    hu.isPohozaevCompetitor.2.1
  have h := (Measure.quasiMeasurePreserving_smul (lebesgue P.N) hr0.ne').ae_eq
    (canonical_translation hu hc)
  filter_upwards [h] with x hx
  change schwarzRearrangement u (normalizingRadius P u • x) =
    u (normalizingRadius P u • x - -y) at hx
  rw [normalizedProfile_apply, hb, hr, hx, sub_neg_eq_add, add_comm _ y]

private theorem inverse_radius {b c A B : ℝ} (hA : 0 < A)
    (h : c^2 * B = b^2 * A) (N : ℕ) :
    ((1 / (c^2 * B)) ^ (1 / (N : ℝ)))⁻¹ = (b^2 * A) ^ ((N : ℝ)⁻¹) := by
  rw [h, one_div, one_div, Real.inv_rpow (mul_nonneg (sq_nonneg b) hA.le), inv_inv]

private theorem raw_factors {P : Parameters} (hp : 2 < P.p) (hq : P.q = 2*P.p)
    {u : Profile P.N} (hu : IsGroundState P u) :
    let c := (massL2 u / localLq (2*P.p) u) ^ (1 / (2 - 2/P.p))
    let d := (1 / (c^2 * localLq (2*P.p) u)) ^ (1 / (P.N : ℝ))
    c = normalizingAmplitude P u ^ P.p ∧ d⁻¹ = normalizingRadius P u := by
  have had := hu.isPohozaevCompetitor.1
  have hnz := hu.isPohozaevCompetitor.2.1
  have hA := had.massL2_pos hnz
  have hB := P2Mass.localLq_pos had hu.isAdmissible.q_pos hnz
  rw [hq] at hB
  obtain ⟨h1, h2⟩ := gauge_factors hp hA hB
  unfold normalizingRadius normalizingAmplitude
  rw [hq]
  exact ⟨h1, inverse_radius hA h2 P.N⟩

private theorem gauge_density {P : Parameters} (hp : 2 < P.p) (hq : P.q = 2*P.p)
    {u : Profile P.N} {y : Space P.N} (hu : IsGroundState P u)
    (hc : Center (fun x => u (y+x))) :
    rawDensity P.p u y =ᵐ[lebesgue P.N]
      absPow P.p (normalizedProfile P (schwarzRearrangement u)) := by
  obtain ⟨h1, h2⟩ := raw_factors hp hq hu
  have hb : 0 < normalizingAmplitude P u :=
    normalizingAmplitude_pos hu.isAdmissible hu.isPohozaevCompetitor.1 hu.isPohozaevCompetitor.2.1
  filter_upwards [shifted_gauge hu hc] with x hx
  dsimp only [rawDensity, absPow]
  rw [hx, h2, abs_mul, abs_of_pos hb, Real.mul_rpow hb.le (abs_nonneg _), h1]

theorem gauge {N : ℕ} {a p : ℝ} (hp : 2 < p) {u : Profile N} {y : Space N}
    (hu : IsGroundState (AlphaZero.zeroParameters N p (2*p) a) u)
    (hc : Center (fun x => u (y+x))) :
    rawDensity p u y =ᵐ[lebesgue N] centeredNormalizedDensity N p a u ∧
      rawRoot p u y =ᵐ[lebesgue N] centeredNormalizedRoot N p a u := by
  have hd : rawDensity p u y =ᵐ[lebesgue N] centeredNormalizedDensity N p a u :=
    gauge_density (P := zeroParameters N p (2*p) a) hp rfl hu hc
  refine ⟨hd, ?_⟩
  filter_upwards [hd] with x hx
  have hr := centeredNormalizedRoot_nonnegative hu x
  rw [rawRoot, hx, centeredNormalizedDensity, absPow, abs_of_nonneg hr, ← Real.rpow_mul hr,
    mul_one_div_cancel (two_pos.trans hp).ne', Real.rpow_one]

end TF33
end

noncomputable section
open MeasureTheory Filter TfcTf000 TfcTf000.CriticalProfile
open scoped Topology ENNReal

namespace TF33

def Strong {N : ℕ} (s : ℝ) (v : ℕ → Profile N) (b : Profile N) : Prop :=
  Tendsto (fun j => eLpNorm (v j - b) (ENNReal.ofReal s) (lebesgue N))
    atTop (𝓝 (0 : ℝ≥0∞))

private theorem transfer_strong {N : ℕ} {s : ℝ} {v w : ℕ → Profile N} {f g : Profile N}
    (h : Strong s v f) (hw : ∀ j, w j =ᵐ[lebesgue N] v j) (hf : f =ᵐ[lebesgue N] g) :
    Strong s w g := by
  unfold Strong at h ⊢
  exact h.congr' (Eventually.of_forall fun j =>
    eLpNorm_congr_ae ((hw j).symm.sub hf))

private theorem strong_subseq {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 2 < p)
    {f : Profile N} (huniq : ∀ g, CenteredRadial g → IsGlobalMaximizer N (2/p) g →
      g =ᵐ[lebesgue N] f)
    {a : ℕ → ℝ} {u : ℕ → Profile N} {y : ℕ → Space N}
    (ha : Tendsto a atTop (𝓝 (0 : ℝ)))
    (hu : ∀ j, IsGroundState (AlphaZero.zeroParameters N p (2*p) (a j)) (u j))
    (hc : ∀ j, Center (fun x => u j (y j + x))) :
    ∃ k : ℕ → ℕ,
      Strong (2/p) (fun j => rawDensity p (u (k j)) (y (k j))) f ∧
      Strong 2 (fun j => rawDensity p (u (k j)) (y (k j))) f ∧
      Strong 2 (fun j => rawRoot p (u (k j)) (y (k j))) (densityRoot p f) ∧
      Strong (2*p) (fun j => rawRoot p (u (k j)) (y (k j))) (densityRoot p f) := by
  have hd (j : ℕ) : 0 < a j ∧ a j < min (N : ℝ) ((N : ℝ)*(p-1)) := by
    have hpos : 0 < a j := (hu j).isAdmissible.alpha_pos
    have hlt : a j < (N : ℝ) := (hu j).isAdmissible.alpha_lt_N
    have hn := hpos.trans hlt
    exact ⟨hpos, lt_min hlt (by nlinarith)⟩
  obtain ⟨k, _, g, hrad, hmax, hm, h2, hr, hq, _⟩ :=
    every_original_ground_sequence_critical_profile hN (show 1 < p by linarith) hd ha hu
  have heq := huniq g hrad hmax
  have heqr : densityRoot p g =ᵐ[lebesgue N] densityRoot p f := by
    filter_upwards [heq] with x hx
    simp only [densityRoot, absPow, hx]
  let V := fun j => centeredNormalizedDensity N p (a (k j)) (u (k j))
  let W := fun j => centeredNormalizedRoot N p (a (k j)) (u (k j))
  have hdens (j : ℕ) : rawDensity p (u (k j)) (y (k j)) =ᵐ[lebesgue N] V j :=
    (gauge hp (hu (k j)) (hc (k j))).1
  have hroot (j : ℕ) : rawRoot p (u (k j)) (y (k j)) =ᵐ[lebesgue N] W j :=
    (gauge hp (hu (k j)) (hc (k j))).2
  have hw : ∀ᶠ j in atTop, MemLp (V j - g) (ENNReal.ofReal (2/p)) (lebesgue N) :=
    Eventually.of_forall fun j =>
      (every_original_centered_density_class (hu (k j))).memLp_m.sub hmax.1.memLp_m
  have hms : Strong (2/p) V g :=
    eLpNorm_tendsto_zero_of_power_error (div_pos two_pos (two_pos.trans hp)) hw hm
  have h2s : Strong 2 V g := by
    unfold Strong
    rw [ENNReal.ofReal_ofNat]
    exact h2
  have hrs : Strong 2 W (densityRoot p g) := by
    unfold Strong
    rw [ENNReal.ofReal_ofNat]
    exact hr
  have hqs : Strong (2*p) W (densityRoot p g) := hq
  exact ⟨k, transfer_strong hms hdens heq, transfer_strong h2s hdens heq,
    transfer_strong hrs hroot heqr, transfer_strong hqs hroot heqr⟩

theorem strong_all {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 2 < p)
    {f : Profile N} (huniq : ∀ g, CenteredRadial g → IsGlobalMaximizer N (2/p) g →
      g =ᵐ[lebesgue N] f)
    {a : ℕ → ℝ} {u : ℕ → Profile N} {y : ℕ → Space N}
    (ha : Tendsto a atTop (𝓝 (0 : ℝ)))
    (hu : ∀ j, IsGroundState (AlphaZero.zeroParameters N p (2*p) (a j)) (u j))
    (hc : ∀ j, Center (fun x => u j (y j + x))) :
    Strong (2/p) (fun j => rawDensity p (u j) (y j)) f ∧
    Strong 2 (fun j => rawDensity p (u j) (y j)) f ∧
    Strong 2 (fun j => rawRoot p (u j) (y j)) (densityRoot p f) ∧
    Strong (2*p) (fun j => rawRoot p (u j) (y j)) (densityRoot p f) := by
  have hsub (s : ℕ → ℕ) (hs : Tendsto s atTop atTop) :=
    strong_subseq hN hp huniq (a := a ∘ s) (u := u ∘ s) (y := y ∘ s)
      (ha.comp hs) (fun j => hu (s j)) (fun j => hc (s j))
  unfold Strong
  refine ⟨tendsto_of_subseq_tendsto ?_, tendsto_of_subseq_tendsto ?_,
    tendsto_of_subseq_tendsto ?_, tendsto_of_subseq_tendsto ?_⟩
  · intro s hs
    obtain ⟨k, h, _⟩ := hsub s hs
    exact ⟨k, h⟩
  · intro s hs
    obtain ⟨k, _, h, _⟩ := hsub s hs
    exact ⟨k, h⟩
  · intro s hs
    obtain ⟨k, _, _, h, _⟩ := hsub s hs
    exact ⟨k, h⟩
  · intro s hs
    obtain ⟨k, _, _, _, h⟩ := hsub s hs
    exact ⟨k, h⟩

end TF33
end

noncomputable section
namespace TF33
open TfcTf000 TfcTf000.CriticalAlphaZeroFullM1FinitePart20261013
open TfcTf000.TF039RoughHeightInverse20261016
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {N : ℕ} {f : Profile N}

theorem mass_height_meas (hf : FullUnitDensity f) :
    AEMeasurable (roughHeight f) (volume.restrict (Ioo (0 : ℝ) 1)) :=
  aemeasurable_restrict_of_monotoneOn measurableSet_Ioo
    ((roughHeight_strictMonoOn hf).monotoneOn.mono (fun _ hs => ⟨hs.1.le, hs.2⟩))

private theorem mass_height_le (hf : FullUnitDensity f) {t s : ℝ} (ht : 0 ≤ t)
    (hs : s ∈ Ioo (0 : ℝ) 1) : roughHeight f s ≤ t ↔ s ≤ P2Mass.heightMass f t := by
  obtain ⟨h0, he⟩ := roughHeight_spec hf (show s ∈ Ico 0 1 from ⟨hs.1.le, hs.2⟩)
  constructor
  · intro h
    exact he.symm.trans_le (P2Mass.heightMass_monoOn
      (memLp_one_iff_integrable.mp hf.memLp_one) h0 ht h)
  · intro h
    by_contra! hlt
    have htm := P2Mass.heightMass_monoOn
      (memLp_one_iff_integrable.mp hf.memLp_one) ht h0 hlt.le
    rw [he] at htm
    have hu := heightMass_strict_below_one hf ht hlt (htm.trans_lt hs.2)
    rw [he] at hu
    exact (not_lt_of_ge h) hu

private theorem mass_height_distribution (hf : FullUnitDensity f) (t : ℝ) :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (roughHeight f) (Iic t) =
      ∫⁻ x, ENNReal.ofReal (min (f x) t) ∂lebesgue N := by
  rw [Measure.map_apply_of_aemeasurable (mass_height_meas hf) measurableSet_Iic]
  rcases le_or_gt 0 t with ht | ht
  · have hi := memLp_one_iff_integrable.mp hf.memLp_one
    have hc := P2Mass.clippedDensity_integrable hi ht
    have hbound : P2Mass.heightMass f t ≤ 1 :=
      (integral_mono hc hi (fun x => min_le_left (f x) t)).trans_eq hf.mass
    have hnn : 0 ≤ᵐ[lebesgue N] P2Mass.clippedDensity f t := by
      filter_upwards [hf.nonnegative] with x hx
      exact le_min hx ht
    calc
      _ = (volume.restrict (Ioo (0 : ℝ) 1)) (Iic (P2Mass.heightMass f t)) := by
        apply measure_congr
        filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with s hs
        change roughHeight f s ≤ t ↔ s ≤ P2Mass.heightMass f t
        exact mass_height_le hf ht hs
      _ = ENNReal.ofReal (P2Mass.heightMass f t) := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.restrict_apply measurableSet_Iic,
          Iic_inter_Ioc_of_le hbound, Real.volume_Ioc, sub_zero]
      _ = _ := ofReal_integral_eq_lintegral_ofReal hc hnn
  · have he : roughHeight f ⁻¹' Iic t ∩ Ioo (0 : ℝ) 1 = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro s hs
      exact (not_le_of_gt ht) ((roughHeight_spec hf
        (show s ∈ Ico 0 1 from ⟨hs.2.1.le, hs.2.2⟩)).1.trans hs.1)
    rw [Measure.restrict_apply' measurableSet_Ioo, he, measure_empty]
    have hz (x : Space N) : ENNReal.ofReal (min (f x) t) = 0 :=
      ENNReal.ofReal_of_nonpos ((min_le_right _ _).trans ht.le)
    simp [hz]

private theorem subgraph_measurable {u : Profile N} (hu : Measurable u) :
    MeasurableSet {p : Space N × ℝ | p.2 ∈ Ioc 0 (u p.1)} := by
  change MeasurableSet ({p : Space N × ℝ | 0 < p.2} ∩ {p : Space N × ℝ | p.2 ≤ u p.1})
  apply MeasurableSet.inter
  · exact measurableSet_lt measurable_const measurable_snd
  · exact measurableSet_le measurable_snd (hu.comp measurable_fst)

/-- Mass coordinates have the law of the vertical coordinate under the graph. -/
private theorem mass_height_map (hf : FullUnitDensity f) {u : Profile N}
    (hu : Measurable u) (he : f =ᵐ[lebesgue N] u) :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (roughHeight f) =
      (((lebesgue N).prod (volume : Measure ℝ)).restrict
        {p : Space N × ℝ | p.2 ∈ Ioc 0 (u p.1)}).map Prod.snd := by
  have hE := subgraph_measurable hu
  apply Measure.ext_of_Iic
  intro t
  rw [mass_height_distribution hf, Measure.map_apply measurable_snd measurableSet_Iic,
    Measure.restrict_apply (measurable_snd measurableSet_Iic),
    Measure.prod_apply ((measurable_snd measurableSet_Iic).inter hE)]
  apply lintegral_congr_ae
  filter_upwards [he] with x hx
  have hslice : Prod.mk x ⁻¹' (Prod.snd ⁻¹' Iic t ∩
      {p : Space N × ℝ | p.2 ∈ Ioc 0 (u p.1)}) = Ioc 0 (min (u x) t) := by
    ext z
    change (z ≤ t ∧ 0 < z ∧ z ≤ u x) ↔ (0 < z ∧ z ≤ min (u x) t)
    rw [le_min_iff]
    tauto
  rw [hslice, Real.volume_Ioc, sub_zero, hx]

theorem mass_height_formula (hf : FullUnitDensity f) {k : ℝ → ℝ≥0∞}
    (hk : Measurable k) :
    (∫⁻ s in Ioo (0 : ℝ) 1, k (roughHeight f s)) =
      ∫⁻ x, ∫⁻ z in Ioc (0 : ℝ) (f x), k z ∂volume ∂lebesgue N := by
  let u := hf.memLp_one.aestronglyMeasurable.mk f
  have hu : Measurable u := hf.memLp_one.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he : f =ᵐ[lebesgue N] u := hf.memLp_one.aestronglyMeasurable.ae_eq_mk
  let E := {p : Space N × ℝ | p.2 ∈ Ioc 0 (u p.1)}
  have hE : MeasurableSet E := subgraph_measurable hu
  have hkE : Measurable (E.indicator (fun p => k p.2)) :=
    (hk.comp measurable_snd).indicator hE
  rw [← lintegral_map' hk.aemeasurable (mass_height_meas hf), mass_height_map hf hu he,
    lintegral_map hk measurable_snd, ← lintegral_indicator hE, lintegral_prod _ hkE.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [he] with x hx
  rw [hx, ← lintegral_indicator measurableSet_Ioc]
  rfl

end TF33
end

noncomputable section
namespace TF33
open TfcTf000 TfcTf000.CriticalAlphaZeroFullM1FinitePart20261013
open TfcTf000.TF039RoughHeightInverse20261016
open TfcTf000.TF039RoughReconstruction20261016
open MeasureTheory Set Filter
open scoped ENNReal Topology

private abbrev massCoord : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

private def heightMoment {N : ℕ} (m : ℝ) (f : Profile N) (s : ℝ) : ℝ :=
  m * roughHeight f s ^ (m - 1)

variable {m : ℝ} {N : ℕ} {f g : Profile N}

private theorem layer_power (hm : 0 < m) {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ z in Ioc (0 : ℝ) r, ENNReal.ofReal (m * z ^ (m - 1))) =
      ENNReal.ofReal (r ^ m) := by
  have he : -1 < m - 1 := by linarith
  have hpow : IntegrableOn (fun z : ℝ => z ^ (m - 1)) (Ioc 0 r) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mp
      (intervalIntegral.intervalIntegrable_rpow' he)
  have hi : IntegrableOn (fun z : ℝ => m * z ^ (m - 1)) (Ioc 0 r) :=
    hpow.const_mul m
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) r)] (fun z : ℝ => m * z ^ (m - 1)) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with z hz
    exact mul_nonneg hm.le (Real.rpow_nonneg hz.1.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_const_mul,
    ← intervalIntegral.integral_of_le hr, integral_rpow (Or.inl he),
    sub_add_cancel, Real.zero_rpow hm.ne', sub_zero, mul_div_cancel₀ _ hm.ne']

private theorem heightMoment_lintegral (hm : 0 < m) (hf : FullUnitDensity f) :
    (∫⁻ s, ENNReal.ofReal (heightMoment m f s) ∂massCoord) =
      ∫⁻ x, ENNReal.ofReal (absPow m f x) ∂lebesgue N := by
  have hk : Measurable (fun z : ℝ => ENNReal.ofReal (m * z ^ (m - 1))) := by fun_prop
  refine (mass_height_formula hf hk).trans ?_
  apply lintegral_congr_ae
  filter_upwards [hf.nonnegative] with x hx
  rw [absPow, abs_of_nonneg hx]
  exact layer_power hm hx

private theorem heightMoment_meas (hf : FullUnitDensity f) :
    AEStronglyMeasurable (heightMoment m f) massCoord :=
  ((mass_height_meas hf).pow_const (m - 1) |>.const_mul m).aestronglyMeasurable

private theorem heightMoment_nonneg (hm : 0 < m) (hf : FullUnitDensity f) :
    0 ≤ᵐ[massCoord] heightMoment m f := by
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with s hs
  have hs' : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  exact mul_nonneg hm.le (Real.rpow_nonneg (roughHeight_spec hf hs').1 _)

private theorem absMoment_nonneg :
    0 ≤ᵐ[lebesgue N] absPow m f :=
  Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg (f x)) _

private theorem heightMoment_iff (hm : 0 < m) (hf : FullUnitDensity f) :
    Integrable (heightMoment m f) massCoord ↔ MemLp f (ENNReal.ofReal m) (lebesgue N) := by
  have hme : AEStronglyMeasurable (absPow m f) (lebesgue N) := by
    unfold absPow
    simpa only [Real.norm_eq_abs] using
      (hf.memLp_one.aestronglyMeasurable.norm.aemeasurable.pow_const m).aestronglyMeasurable
  rw [← lintegral_ofReal_ne_top_iff_integrable (heightMoment_meas hf) (heightMoment_nonneg hm hf),
    heightMoment_lintegral hm hf, lintegral_ofReal_ne_top_iff_integrable hme absMoment_nonneg]
  unfold absPow
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hm.le] using
    (integrable_norm_rpow_iff hf.memLp_one.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hm) ENNReal.ofReal_ne_top)

private theorem heightMoment_integral (hm : 0 < m) (hf : FullUnitDensity f)
    (hi : Integrable (heightMoment m f) massCoord) :
    (∫ s, heightMoment m f s ∂massCoord) = localLq m f := by
  have hfi := CriticalProfile.finite_power_integrable hm ((heightMoment_iff hm hf).mp hi)
  have h := heightMoment_lintegral hm hf
  rw [← ofReal_integral_eq_lintegral_ofReal hi (heightMoment_nonneg hm hf),
    ← ofReal_integral_eq_lintegral_ofReal hfi absMoment_nonneg] at h
  have hs := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae (heightMoment_nonneg hm hf)),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae absMoment_nonneg)] at hs
  exact hs

private theorem positive_height (hf : FullUnitDensity f) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 < roughHeight f s := by
  have h := roughHeight_strictMonoOn hf (show (0 : ℝ) ∈ Ico 0 1 by norm_num)
    (show s ∈ Ico 0 1 from ⟨hs.1.le, hs.2⟩) hs.1
  rwa [roughHeight_zero hf] at h

private theorem layer_logconvex (hm1 : m < 1) {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : z = (1 - 1/2) * x + (1/2) * y) :
    (m * z ^ (m - 1)) ^ 2 ≤ (m * x ^ (m - 1)) * (m * y ^ (m - 1)) := by
  have hz0 : 0 ≤ z := by linarith
  have hxy : x * y ≤ z * z := by rw [hz]; nlinarith [sq_nonneg (x - y)]
  have h := Real.rpow_le_rpow_of_nonpos (mul_pos hx hy) hxy (sub_nonpos.mpr hm1.le)
  rw [Real.mul_rpow hz0 hz0, Real.mul_rpow hx.le hy.le] at h
  calc
    _ = m ^ 2 * (z ^ (m - 1) * z ^ (m - 1)) := by ring
    _ ≤ m ^ 2 * (x ^ (m - 1) * y ^ (m - 1)) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by ring

private theorem quadratic_bound {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : z ^ 2 ≤ x * y) (a b : ℝ) :
    2 * a * b * z ≤ a ^ 2 * x + b ^ 2 * y := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = (4 * a ^ 2 * b ^ 2) * z ^ 2 := by ring
    _ ≤ (4 * a ^ 2 * b ^ 2) * (x * y) := mul_le_mul_of_nonneg_left hz (by positivity)
    _ ≤ _ := by nlinarith only [sq_nonneg (a ^ 2 * x - b ^ 2 * y)]

private theorem heightMoment_bound (hN : 1 ≤ N) (hm : 0 < m) (hm1 : m < 1)
    (hf : FullUnitDensity f) (hg : FullUnitDensity g) (a b : ℝ) :
    ∀ᵐ s ∂massCoord, 2 * a * b * heightMoment m (roughCurve f g (1/2)) s ≤
      a ^ 2 * heightMoment m f s + b ^ 2 * heightMoment m g s := by
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo, heightMoment_nonneg hm hf,
    heightMoment_nonneg hm hg] with s hs hsf hsg
  refine quadratic_bound hsf hsg ?_ a b
  exact layer_logconvex hm1 (positive_height hf hs) (positive_height hg hs)
    (roughCurve_height hN hf hg (show (1/2 : ℝ) ∈ Icc 0 1 by norm_num)
      (show s ∈ Ico 0 1 from ⟨hs.1.le, hs.2⟩))

private theorem heightMoment_mid_integrable (hN : 1 ≤ N) (hm : 0 < m) (hm1 : m < 1)
    (hf : FullUnitDensity f) (hg : FullUnitDensity g)
    (hfi : Integrable (heightMoment m f) massCoord)
    (hgi : Integrable (heightMoment m g) massCoord) :
    Integrable (heightMoment m (roughCurve f g (1/2))) massCoord := by
  have hw := (roughCurve_fullM1 hN hf hg (show (1/2 : ℝ) ∈ Icc 0 1 by norm_num)).1
  apply (hfi.add hgi).mono' (heightMoment_meas hw)
  filter_upwards [heightMoment_bound hN hm hm1 hf hg 1 1, heightMoment_nonneg hm hw]
    with s hs hn
  change 0 ≤ heightMoment m (roughCurve f g (1/2)) s at hn
  rw [Real.norm_eq_abs, abs_of_nonneg hn, Pi.add_apply]
  linarith only [hs, hn]

private theorem moment_quadratic (hN : 1 ≤ N) (hm : 0 < m) (hm1 : m < 1)
    (hf : FullUnitDensity f) (hg : FullUnitDensity g)
    (hfi : Integrable (heightMoment m f) massCoord)
    (hgi : Integrable (heightMoment m g) massCoord)
    (hwi : Integrable (heightMoment m (roughCurve f g (1/2))) massCoord) (a b : ℝ) :
    2 * a * b * localLq m (roughCurve f g (1/2)) ≤
      a ^ 2 * localLq m f + b ^ 2 * localLq m g := by
  have hw := (roughCurve_fullM1 hN hf hg (show (1/2 : ℝ) ∈ Icc 0 1 by norm_num)).1
  rw [← heightMoment_integral hm hw hwi, ← heightMoment_integral hm hf hfi,
    ← heightMoment_integral hm hg hgi, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul, ← integral_add (hfi.const_mul _) (hgi.const_mul _)]
  exact integral_mono_ae (hwi.const_mul _) ((hfi.const_mul _).add (hgi.const_mul _))
    (heightMoment_bound hN hm hm1 hf hg a b)

theorem moment_midpoint {N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : 0 < m) (hm1 : m < 1)
    {f g : Profile N} (hf : FullUnitDensity f) (hg : FullUnitDensity g)
    (hf' : MemLp f (ENNReal.ofReal m) (lebesgue N))
    (hg' : MemLp g (ENNReal.ofReal m) (lebesgue N)) :
    let w := roughCurve f g (1/2)
    MemLp w (ENNReal.ofReal m) (lebesgue N) ∧ localLq m w ^ 2 ≤ localLq m f * localLq m g := by
  have hfi := (heightMoment_iff hm hf).mpr hf'
  have hgi := (heightMoment_iff hm hg).mpr hg'
  have hwi := heightMoment_mid_integrable hN hm hm1 hf hg hfi hgi
  have hw := (roughCurve_fullM1 hN hf hg (show (1/2 : ℝ) ∈ Icc 0 1 by norm_num)).1
  have hpos : 0 < localLq m f := by
    have he : 2 / (2 / m) = m := by field_simp
    have hl : MemLp f (ENNReal.ofReal (2 / (2 / m))) (lebesgue N) := by rwa [he]
    have h := CriticalProfile.partial_moment_pos (by positivity : 0 < 2 / m)
      hf.nonnegative hl hf.memLp_two hf.square
    rwa [he] at h
  refine ⟨(heightMoment_iff hm hw).mp hwi, ?_⟩
  apply le_of_mul_le_mul_left _ hpos
  have h := moment_quadratic hN hm hm1 hf hg hfi hgi hwi
    (localLq m (roughCurve f g (1/2))) (localLq m f)
  linarith only [h]

end TF33
end

noncomputable section
namespace TF33
open TfcTf000 TfcTf000.CriticalProfile TfcTf000.CriticalAlphaZeroFullM1FinitePart20261013
open MeasureTheory

def normFun {N : ℕ} (f : Profile N) : Profile N :=
  let A := localLq 1 f
  fun x => A * f (A ^ (2 / (N : ℝ)) • x)

private theorem normFun_majorant {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (x : ℝ) :
    ‖x‖ ≤ |x| ^ m + |x| ^ 2 := by
  rw [Real.norm_eq_abs]
  rcases le_total |x| 1 with hx | hx
  · have h := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg x) hx hm.le hm1
    rw [Real.rpow_one] at h
    exact h.trans (le_add_of_nonneg_right (sq_nonneg _))
  · have h : |x| ≤ |x| ^ 2 := by
      rw [sq]
      exact le_mul_of_one_le_right (abs_nonneg x) hx
    exact h.trans (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg x) m))

private theorem normFun_integrable {N : ℕ} {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    {f : Profile N} (hf : DensityClass N m f) : Integrable f (lebesgue N) := by
  have h2 : Integrable (fun x => |f x| ^ 2) (lebesgue N) := by
    simpa only [Real.norm_eq_abs] using
      hf.memLp_two.integrable_norm_pow (p := 2) (by decide : (2 : ℕ) ≠ 0)
  have hsum := (finite_power_integrable hm hf.memLp_m).add h2
  exact hsum.mono' hf.memLp_two.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => normFun_majorant hm hm1 (f x))

private theorem normFun_positive {N : ℕ} {f : Profile N}
    (hi : Integrable f (lebesgue N)) (hnn : NonnegativeAE f) (hs : massL2 f = 1) :
    0 < localLq 1 f := by
  have he : localLq 1 f = ∫ x, f x ∂lebesgue N := by
    apply integral_congr_ae
    filter_upwards [hnn] with x hx
    simp only [absPow, Real.rpow_one, abs_of_nonneg hx]
  refine lt_of_le_of_ne (localLq_nonneg 1 f) ?_
  intro hz
  have hn : (0 : Profile N) ≤ᵐ[lebesgue N] f := hnn
  have hf0 : f =ᵐ[lebesgue N] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hn hi).mp (hz.trans he).symm
  have hs0 := massL2_congr_ae hf0
  rw [hs] at hs0
  simpa [massL2] using hs0

private theorem normFun_data {N : ℕ} {p : ℝ} (hp : 2 < p)
    {f : Profile N} (hf : DensityClass N (2 / p) f) :
    MemLp f (ENNReal.ofReal 1) (lebesgue N) ∧ 0 < localLq 1 f := by
  have hp0 : 0 < p := two_pos.trans hp
  have hi := normFun_integrable (div_pos two_pos hp0) ((div_le_one hp0).2 hp.le) hf
  rw [ENNReal.ofReal_one]
  exact ⟨memLp_one_iff_integrable.mpr hi, normFun_positive hi hf.nonnegative hf.moment_two⟩

private theorem normFun_scale {N : ℕ} {f : Profile N} (hA : 0 < localLq 1 f) :
    normFun f = P2Mass.amplitude (localLq 1 f)
      (dilate (localLq 1 f ^ (-(2 / (N : ℝ)))) f) := by
  funext x
  simp only [normFun, P2Mass.amplitude, dilate, Real.rpow_neg hA.le, inv_inv]

private theorem normFun_mem {N : ℕ} {f : Profile N} (hA : 0 < localLq 1 f)
    {q : ENNReal} (hq : MemLp f q (lebesgue N)) :
    MemLp (normFun f) q (lebesgue N) := by
  rw [normFun_scale hA]
  exact (memLp_dilate hq (Real.rpow_pos_of_pos hA _)).const_mul _

private theorem normFun_moment {N : ℕ} (hN : 1 ≤ N) {f : Profile N}
    (hA : 0 < localLq 1 f) (q : ℝ) :
    localLq q (normFun f) = localLq 1 f ^ (q - 2) * localLq q f := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [normFun_scale hA, P2Mass.localLq_amplitude _ _ hA.le,
    localLq_dilate _ _ (Real.rpow_pos_of_pos hA _), ← Real.rpow_natCast,
    ← Real.rpow_mul hA.le, ← mul_assoc, ← Real.rpow_add hA,
    show q + -(2 / (N : ℝ)) * (N : ℝ) = q - 2 by field_simp <;> ring]

private theorem normFun_center {N : ℕ} {f : Profile N} (hA : 0 < localLq 1 f)
    (hc : CenteredRadial f) : CenteredRadial (normFun f) := by
  classical
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  obtain ⟨U, hU, hnn, he⟩ := hc
  let R := localLq 1 f ^ (2 / (N : ℝ))
  have hR : 0 < R := Real.rpow_pos_of_pos hA _
  refine ⟨fun r => localLq 1 f * U (R * r), ?_, ?_, ?_⟩
  · intro r hr s hs hrs
    exact mul_le_mul_of_nonneg_left
      (hU (mul_pos hR hr) (mul_pos hR hs) (mul_le_mul_of_nonneg_left hrs hR.le)) hA.le
  · exact fun r hr => mul_nonneg hA.le (hnn _ (mul_pos hR hr))
  · have hm := (Measure.quasiMeasurePreserving_smul (lebesgue N) hR.ne').ae_eq he
    filter_upwards [hm] with x hx
    change f (R • x) = OriginalRearrangement.radialRepresentative U (R • x) at hx
    change localLq 1 f * f (R • x) = _
    rw [hx]
    by_cases hz : x = 0
    · simp [OriginalRearrangement.radialRepresentative, hz]
    · simp only [OriginalRearrangement.radialRepresentative, if_neg hz,
        if_neg (smul_ne_zero hR.ne' hz), norm_smul, Real.norm_eq_abs, abs_of_pos hR]

private theorem normFun_unit {N : ℕ} (hN : 1 ≤ N) {p : ℝ}
    {f : Profile N} (hf : DensityClass N (2 / p) f)
    (h1 : MemLp f (ENNReal.ofReal 1) (lebesgue N)) (hA : 0 < localLq 1 f) :
    FullUnitDensity (normFun f) := by
  apply TF039FullM1CaptureBridge20261016.fullUnitDensity_iff_densityClass_one.mpr
  refine ⟨?_, normFun_mem hA h1, normFun_mem hA hf.memLp_two, ?_, ?_⟩
  · letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
    have hR := Real.rpow_pos_of_pos hA (2 / (N : ℝ))
    have he := (Measure.quasiMeasurePreserving_smul (lebesgue N) hR.ne').ae hf.nonnegative
    filter_upwards [he] with x hx
    exact mul_nonneg hA.le hx
  · rw [normFun_moment hN hA 1, show (1 : ℝ) - 2 = -1 by norm_num,
      Real.rpow_neg hA.le, Real.rpow_one, inv_mul_cancel₀ hA.ne']
  · have h := normFun_moment hN hA 2
    rw [sub_self, Real.rpow_zero, one_mul] at h
    exact (show massL2 (normFun f) = massL2 f by
      simpa only [localLq, absPow, Real.rpow_two, massL2] using h).trans hf.moment_two

private theorem normFun_pair_scale {N : ℕ} (f : Profile N) (A a : ℝ)
    {t : ℝ} (ht : 0 < t) :
    rieszDensityEnergy N a (P2Mass.amplitude A (dilate t f)) =
      A ^ 2 * t ^ ((N : ℝ) + a) * rieszDensityEnergy N a f := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  let G := AlphaZero.pairIntegrand (rieszKernel N a) f f
  have hsub (x y : Space N) : x - y = t • (t⁻¹ • x - t⁻¹ • y) := by
    rw [← smul_sub, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hpoint (z : Space N × Space N) :
      AlphaZero.pairIntegrand (rieszKernel N a) (P2Mass.amplitude A (dilate t f))
        (P2Mass.amplitude A (dilate t f)) z =
      A ^ 2 * t ^ (a - (N : ℝ)) * G (t⁻¹ • z) := by
    simp only [G, AlphaZero.pairIntegrand, P2Mass.amplitude, dilate, Prod.smul_fst, Prod.smul_snd]
    rw [hsub z.1 z.2, rieszKernel_smul a ht]
    ring
  have hchange :
      (∫ z, G (t⁻¹ • z) ∂((lebesgue N).prod (lebesgue N))) =
        t ^ (N + N) * rieszDensityEnergy N a f := by
    simpa only [Module.finrank_prod, finrank_euclideanSpace_fin, smul_eq_mul, G,
      rieszDensityEnergy, AlphaZero.pairEnergy] using
      Measure.integral_comp_inv_smul_of_nonneg ((lebesgue N).prod (lebesgue N)) G ht.le
  calc
    _ = ∫ z, A ^ 2 * t ^ (a - (N : ℝ)) * G (t⁻¹ • z)
        ∂((lebesgue N).prod (lebesgue N)) :=
      integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = _ := by
      rw [integral_const_mul, hchange, ← mul_assoc, mul_assoc (A ^ 2),
        ← Real.rpow_natCast t (N + N), ← Real.rpow_add ht, Nat.cast_add,
        show a - (N : ℝ) + ((N : ℝ) + (N : ℝ)) = (N : ℝ) + a by ring]

private theorem normFun_quotient {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 2 < p)
    {f : Profile N} (hf : DensityClass N (2 / p) f) (hA : 0 < localLq 1 f)
    (hF : FullUnitDensity (normFun f)) (a : ℝ) :
    densityRestoringQuotient p (normFun f) a = rieszDensityEnergy N a f := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hp0 : p ≠ 0 := (two_pos.trans hp).ne'
  have hp1 : p - 1 ≠ 0 := by linarith
  have hD : rieszDensityEnergy N a (normFun f) =
      localLq 1 f ^ (-2 * a / (N : ℝ)) * rieszDensityEnergy N a f := by
    rw [normFun_scale hA, normFun_pair_scale f _ a (Real.rpow_pos_of_pos hA _),
      ← Real.rpow_two, ← Real.rpow_mul hA.le, ← Real.rpow_add hA,
      show 2 + -(2 / (N : ℝ)) * ((N : ℝ) + a) = -2 * a / (N : ℝ) by field_simp <;> ring]
  have he : (2 / p - 2) * (p * a / ((N : ℝ) * (p - 1))) = -2 * a / (N : ℝ) := by
    field_simp
    <;> ring
  change rieszDensityEnergy N a (normFun f) /
    AlphaZero.criticalTrialDenominator N p (localLq (2 / p) (normFun f))
      (massL2 (normFun f)) a = _
  rw [hD, AlphaZero.criticalTrialDenominator, hF.square, Real.one_rpow, mul_one,
    normFun_moment hN hA, hf.moment_m, mul_one, ← Real.rpow_mul hA.le, he,
    mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hA _).ne']

private theorem normFun_injective {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 2 < p)
    {f g : Profile N} (hf : DensityClass N (2 / p) f)
    (hg : DensityClass N (2 / p) g) (he : normFun g =ᵐ[lebesgue N] normFun f) :
    g =ᵐ[lebesgue N] f := by
  have hA := (normFun_data hp hf).2
  have hB := (normFun_data hp hg).2
  have hm := localLq_congr_ae he (2 / p)
  rw [normFun_moment hN hB, normFun_moment hN hA, hg.moment_m, hf.moment_m,
    mul_one, mul_one] at hm
  have hm1 : 2 / p < 1 := (div_lt_one (two_pos.trans hp)).2 hp
  have heq := (Real.rpow_left_inj hB.le hA.le (show 2 / p - 2 ≠ 0 by linarith)).mp hm
  simp only [normFun, heq] at he
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hR := Real.rpow_pos_of_pos hA (2 / (N : ℝ))
  have he' := (Measure.quasiMeasurePreserving_smul (lebesgue N) (inv_ne_zero hR.ne')).ae_eq he
  filter_upwards [he'] with x hx
  simpa only [Function.comp_apply, smul_smul, mul_inv_cancel₀ hR.ne', one_smul,
    mul_right_inj' hA.ne'] using hx

theorem normalize {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 2 < p)
    {f : Profile N} (hf : DensityClass N (2 / p) f) (hc : CenteredRadial f) :
    let F := normFun f
    FullUnitDensity F ∧ CenteredRadial F ∧ MemLp F (ENNReal.ofReal (2 / p)) (lebesgue N) ∧
      (∀ a : ℝ, densityRestoringQuotient p F a = rieszDensityEnergy N a f) ∧
      ∀ g : Profile N, DensityClass N (2 / p) g → normFun g =ᵐ[lebesgue N] F →
        g =ᵐ[lebesgue N] f := by
  obtain ⟨h1, hA⟩ := normFun_data hp hf
  have hF := normFun_unit hN hf h1 hA
  exact ⟨hF, normFun_center hA hc, normFun_mem hA hf.memLp_m,
    normFun_quotient hN hp hf hA hF, fun _ hg => normFun_injective hN hp hf hg⟩

end TF33
end

noncomputable section
namespace TF33
open TfcTf000 TfcTf000.CriticalProfile MeasureTheory Filter Set
open scoped ENNReal Topology

variable {N : ℕ} {p : ℝ} {f g : Profile N}

theorem reference_seq (hN : 1 ≤ N) (hp : 1 < p) :
    ∃ (a : ℕ → ℝ) (u : ℕ → Profile N) (r : Profile N),
      Tendsto a atTop (𝓝[>] (0:ℝ)) ∧
      (∀ j, IsGroundState (AlphaZero.zeroParameters N p (2*p) (a j)) (u j)) ∧
      CenteredRadial r ∧ IsGlobalMaximizer N (2/p) r ∧
      (∀ᵐ x ∂lebesgue N, Tendsto
        (fun j => centeredNormalizedDensity N p (a j) (u j) x) atTop (𝓝 (r x))) ∧
      ∀ ε > 0, ∀ᶠ j in atTop,
        (rieszDensityEnergy N (a j) (centeredNormalizedDensity N p (a j) (u j)) - 1) /
          a j < AlphaZero.criticalForm r + ε := by
  let a := originalCriticalAlphaSequence N p
  have ha : Tendsto a atTop (𝓝 (0:ℝ)) := originalCriticalAlphaSequence_tendsto_zero N p
  have ex (j : ℕ) : ∃ u, IsGroundState (AlphaZero.zeroParameters N p (2*p) (a j)) u := by
    obtain ⟨h0, hu⟩ := originalCriticalAlphaSequence_domain hN hp j
    exact original_critical_ground_exists hN hp h0 (lt_min_iff.mp hu).1 (lt_min_iff.mp hu).2
  choose u hu using ex
  obtain ⟨s, hs, r, hc, hr, _, hlim, h2⟩ :=
    every_original_ground_maximizing_subsequence hN hp ha hu
  refine ⟨a ∘ s, u ∘ s, r, tendsto_nhdsWithin_iff.mpr
    ⟨ha.comp hs.tendsto_atTop, Eventually.of_forall
      (fun j => (hu (s j)).isAdmissible.alpha_pos)⟩, fun j => hu (s j), hc, hr, hlim, ?_⟩
  exact unit_class_first_order_eventual_upper hN hp (ha.comp hs.tendsto_atTop)
    (fun j => (hu (s j)).isAdmissible)
    (fun j => every_original_centered_density_class (hu (s j)))
    hr.1.memLp_two hr.1.moment_two hr.1.nonnegative hr.2.1 h2

theorem first_lower (hN : 1 ≤ N) (hp : 1 < p)
    (hf : IsGlobalMaximizer N (2/p) f) (hg : IsGlobalMaximizer N (2/p) g)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ),
      AlphaZero.criticalForm g - ε < (rieszDensityEnergy N a f - 1) / a := by
  have h := hf.2.2 g hg.1
  rw [extendedEnergy_eq_coe hg.2.1, extendedEnergy_eq_coe hf.2.1] at h
  have hle : AlphaZero.criticalForm g ≤ AlphaZero.criticalForm f := WithBot.coe_le_coe.mp h
  exact (full_class_pairEnergy_first_order_tendsto hN hp hf.1 hf.2.1).eventually
    (lt_mem_nhds ((sub_lt_self _ he).trans_le hle))

private theorem factor_mean {x y z t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (ht : 0 ≤ t) (h : z ^ 2 ≤ x*y) :
    z^t ≤ (x^t + y^t) / 2 := by
  have hpow := Real.rpow_le_rpow (sq_nonneg z) h ht
  rw [Real.mul_rpow hx.le hy.le, ← Real.rpow_natCast z 2, ← Real.rpow_mul hz.le,
    mul_comm (↑(2:ℕ) : ℝ) t, Real.rpow_mul hz.le, Real.rpow_natCast] at hpow
  have hpos : 0 < x ^ t + y ^ t + 2 * z ^ t := by positivity
  by_contra! hbad
  have hmul := mul_pos hpos (show 0 < 2*z^t - (x^t + y^t) by linarith)
  nlinarith only [hmul, hpow, sq_nonneg (x^t - y^t)]

def cost (N : ℕ) (p a x : ℝ) := x ^ (p * a / ((N:ℝ) * (p-1)))

theorem cost_mean (hN : 1 ≤ N) (hp : 1 < p) {a x y z : ℝ} (ha : 0 < a)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h : z^2 ≤ x*y) :
    cost N p a z ≤ (cost N p a x + cost N p a y) / 2 := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 := sub_pos.mpr hp
  exact factor_mean hx hy hz (by positivity) h

theorem cost_small (N : ℕ) (p : ℝ) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), cost N p a x < 2 := by
  have h : Continuous (fun a : ℝ => cost N p a x) := by
    unfold cost
    exact continuous_const.rpow (by fun_prop) (fun _ => Or.inl hx.ne')
  exact (h.continuousWithinAt (x := (0:ℝ)) (s := Ioi 0)).eventually
    (gt_mem_nhds (by norm_num [cost]))

theorem strict_clash {a A B C x y z U J η : ℝ}
    (ha : 0 < a) (he : 0 < η) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hA' : A < 2) (hB' : B < 2) (hc : C ≤ (A+B)/2)
    (hx : J - η/8 < (x-1)/a) (hy : J - η/8 < (y-1)/a)
    (hu : (U-1)/a < J + η/8) (hz : z / C ≤ U)
    (hn : 0 < 1 + (J + η/8)*a) (hex : η ≤ (z - (x*A+y*B)/2)/a) :
    False := by
  have hu' : U < 1 + (J + η/8)*a := by linarith only [(div_lt_iff₀ ha).mp hu]
  have htop := ((div_le_iff₀ hC).mp (hz.trans hu'.le)).trans
    (mul_le_mul_of_nonneg_left hc hn.le)
  have h1 := mul_lt_mul_of_pos_right ((lt_div_iff₀ ha).mp hx) hA
  have h2 := mul_lt_mul_of_pos_right ((lt_div_iff₀ ha).mp hy) hB
  have h3 := mul_lt_mul_of_pos_left (add_lt_add hA' hB') (mul_pos he ha)
  linarith only [htop, h1, h2, h3, (le_div_iff₀ ha).mp hex, mul_pos he ha]

end TF33
end

noncomputable section
namespace TF33
open TfcTf000 TfcTf000.CriticalProfile MeasureTheory Filter Set
open scoped ENNReal Topology

variable {N : ℕ} {p : ℝ} {f g : Profile N}

open TfcTf000.CriticalAlphaZeroFullM1FinitePart20261013
open TfcTf000.TF039RoughReconstruction20261016

private theorem restore {F : Profile N} (hF : FullUnitDensity F) (p a : ℝ) :
    densityRestoringQuotient p F a =
    rieszDensityEnergy N a F / cost N p a (localLq (2/p) F) := by
  simp only [densityRestoringQuotient, AlphaZero.criticalTrialDenominator, hF.square,
    Real.one_rpow, mul_one, rieszDensityEnergy, cost]

private theorem recover {F : Profile N} (hF : FullUnitDensity F) (p a : ℝ)
    (hx : 0 < localLq (2/p) F)
    (h : densityRestoringQuotient p F a = rieszDensityEnergy N a f) :
    rieszDensityEnergy N a F =
      rieszDensityEnergy N a f * cost N p a (localLq (2/p) F) := by
  rw [restore hF] at h
  exact (div_eq_iff (Real.rpow_pos_of_pos hx _).ne').mp h

theorem unique (hN : 1 ≤ N) (hp : 2 < p)
    (hf : IsGlobalMaximizer N (2/p) f) (hg : IsGlobalMaximizer N (2/p) g)
    (hcf : CenteredRadial f) (hcg : CenteredRadial g) : f =ᵐ[lebesgue N] g := by
  by_contra hne
  have hp0 : 0 < p := two_pos.trans hp
  have hp1 : 1 < p := by linarith
  obtain ⟨hF, hFc, hFm, hFq, _⟩ := normalize hN hp hf.1 hcf
  obtain ⟨hG, hGc, hGm, hGq, inj⟩ := normalize hN hp hg.1 hcg
  obtain ⟨η, he, hex⟩ :=
    TF039RoughStrictEnergy20261016.roughCurve_midpoint_excess_positive_eta
      hN hF hG hFc hGc (fun h => hne (inj f hf.1 h))
  have hH := (roughCurve_fullM1 hN hF hG (show (1/2:ℝ) ∈ Icc 0 1 by norm_num)).1
  obtain ⟨hHm, hm⟩ := moment_midpoint hN (div_pos two_pos hp0) ((div_lt_one hp0).2 hp)
    hF hG hFm hGm
  have hx := partial_moment_pos hp0 hF.nonnegative hFm hF.memLp_two hF.square
  have hy := partial_moment_pos hp0 hG.nonnegative hGm hG.memLp_two hG.square
  have hz := partial_moment_pos hp0 hH.nonnegative hHm hH.memLp_two hH.square
  obtain ⟨a,u,r,ha,hu,_,hr,_,hU⟩ := reference_seq hN hp1
  have he8 : 0 < η/8 := by positivity
  have hnon : ∀ᶠ j in atTop, 0 < 1 + (AlphaZero.criticalForm r + η/8)*a j := by
    have hh := (tendsto_nhdsWithin_iff.mp ha).1
    have hh' := (hh.const_mul (AlphaZero.criticalForm r + η/8)).const_add 1
    exact hh'.eventually (lt_mem_nhds (by simp))
  obtain ⟨j, hja, hjb, hjc, hjd, hje, hjf, hjg⟩ :=
    ((hU _ he8).and ((ha.eventually hex).and
      ((ha.eventually (cost_small N p hx)).and ((ha.eventually (cost_small N p hy)).and
      ((ha.eventually (first_lower hN hp1 hf hr he8)).and
      ((ha.eventually (first_lower hN hp1 hg hr he8)).and hnon)))))).exists
  have hpos : 0 < a j := (hu j).isAdmissible.alpha_pos
  have hrest := original_centered_pairEnergy_ge_restored hN hp1 (hu j)
    hH.nonnegative hHm hH.memLp_two hH.square
  rw [restore hH] at hrest
  rw [recover hF p (a j) hx (hFq _), recover hG p (a j) hy (hGq _)] at hjb
  exact strict_clash hpos he (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)
    (Real.rpow_pos_of_pos hz _) hjc hjd (cost_mean hN hp1 hpos hx hy hz hm)
    hje hjf hja hrest hjg hjb

end TF33
end

noncomputable section
namespace TF33
open TfcTf000 TfcTf000.CriticalProfile MeasureTheory Filter Set
open scoped ENNReal Topology

variable {N : ℕ} {p : ℝ} {f g : Profile N}

open TfcTf000.CriticalAlphaZeroFullM1FinitePart20261013

def moments (m : ℝ) (u : Profile N) : Prop :=
  AEMeasurable u (lebesgue N) ∧ NonnegativeAE u ∧ localLq m u = 1 ∧ massL2 u = 1

theorem moments_iff {m : ℝ} (hm : 0 < m) : moments m f ↔ DensityClass N m f := by
  constructor
  · rintro ⟨hmeas, hn, h1, h2⟩
    refine ⟨hn, ?_, ?_, h1, h2⟩
    · apply (integrable_norm_rpow_iff hmeas.aestronglyMeasurable
        (ENNReal.ofReal_ne_zero_iff.mpr hm) ENNReal.ofReal_ne_top).mp
      apply Integrable.of_integral_ne_zero
      simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hm.le]
      exact ne_zero_of_eq_one h1
    · apply (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr
      apply Integrable.of_integral_ne_zero
      simpa only [massL2, sq_abs] using ne_zero_of_eq_one h2
  · intro h
    exact ⟨h.memLp_two.aestronglyMeasurable.aemeasurable, h.nonnegative, h.moment_m, h.moment_two⟩

def near (f : Profile N) : ℝ≥0∞ :=
  ∫⁻ z : Space N, if 0 < ‖z‖ ∧ ‖z‖ < 1 then
    ENNReal.ofReal (‖z‖^(-(N : ℝ)) * (∫ x : Space N, |f (x-z)-f x|^2)) else 0

def far (f : Profile N) : ℝ :=
  ∫ z : Space N, if 1 < ‖z‖ then ‖z‖^(-(N : ℝ)) * (∫ x : Space N, f x*f (x-z)) else 0

theorem near_eq (f : Profile N) : near f = AlphaZero.extendedNearTranslationIntegral 0 f := by
  unfold near AlphaZero.extendedNearTranslationIntegral lebesgue
  apply lintegral_congr
  intro z
  rw [zero_near_integrand_eq_punctured]
  by_cases hz : 0 < ‖z‖ ∧ ‖z‖ < 1
  · rw [if_pos hz, Set.indicator_of_mem (show z ∈ {w : Space N | 0 < ‖w‖ ∧ ‖w‖ < 1} from hz)]
    have he : (∫ x : Space N, |f (x-z)-f x|^2) = AlphaZero.translationError f z := by
      apply integral_congr_ae
      filter_upwards with x
      exact congrArg (fun r : ℝ => r^2) (abs_sub_comm (f (x-z)) (f x))
    rw [he]
  · rw [if_neg hz, Set.indicator_of_notMem (show z ∉ {w : Space N | 0 < ‖w‖ ∧ ‖w‖ < 1} from hz), ENNReal.ofReal_zero]

theorem far_eq (f : Profile N) : far f = AlphaZero.farCorrelationIntegral 0 f := by
  rw [farCorrelationIntegral_zero_eq_open]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : 1 < ‖z‖ <;> simp [Set.indicator, hz, AlphaZero.correlation, lebesgue]

def sigma (N : ℕ) := (N:ℝ) * (volume (Metric.ball (0 : Space N) 1)).toReal
def value (f : Profile N) :=
  kappa N * massL2 f - (near f).toReal / (2*sigma N) + far f / sigma N

theorem value_eq (hN : 1 ≤ N) (hi : FiniteNearForm f) :
    value f = AlphaZero.criticalForm f := by
  have he : ENNReal.ofReal (AlphaZero.nearTranslationIntegral 0 f) =
      AlphaZero.extendedNearTranslationIntegral 0 f :=
    ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun z => AlphaZero.criticalNearIntegrand_nonneg 0 f z)
  unfold value AlphaZero.criticalForm
  rw [firstCoefficient_eq_kappa hN, AlphaZero.sphereCoefficient_eq_dimension_ballVolume hN,
    near_eq, ← he, ENNReal.toReal_ofReal (AlphaZero.nearTranslationIntegral_nonneg 0 f), far_eq]
  rfl

def maximizer (m : ℝ) (f : Profile N) : Prop :=
  moments m f ∧ Center f ∧ near f ≠ ⊤ ∧
    ∀ g : Profile N, moments m g → near g ≠ ⊤ → value g ≤ value f

theorem max_iff (hN : 1 ≤ N) {m : ℝ} (hm : 0 < m) :
    maximizer m f ↔ Center f ∧ IsGlobalMaximizer N m f := by
  have hfin {u : Profile N} (hu : DensityClass N m u) : near u ≠ ⊤ ↔ FiniteNearForm u := by
    rw [near_eq]
    exact (TF039FullM1CaptureBridge20261016.finiteNearForm_iff_extendedNear_ne_top hu.memLp_two).symm
  constructor
  · rintro ⟨hf, hc, hh, hv⟩
    have hu := (moments_iff hm).mp hf
    have hi := (hfin hu).mp hh
    refine ⟨hc, hu, hi, ?_⟩
    intro g hg
    by_cases hj : FiniteNearForm g
    · have h := hv g ((moments_iff hm).mpr hg) ((hfin hg).mpr hj)
      rw [value_eq hN hj, value_eq hN hi] at h
      rw [extendedEnergy_eq_coe hj, extendedEnergy_eq_coe hi]
      exact WithBot.coe_le_coe.mpr h
    · rw [extendedEnergy_eq_bot hj]
      exact bot_le
  · rintro ⟨hc, hf, hi, hall⟩
    refine ⟨(moments_iff hm).mpr hf, hc, (hfin hf).mpr hi, ?_⟩
    intro g hg hh
    have hu := (moments_iff hm).mp hg
    have hj := (hfin hu).mp hh
    have h := hall g hu
    rw [extendedEnergy_eq_coe hj, extendedEnergy_eq_coe hi] at h
    rw [value_eq hN hj, value_eq hN hi]
    exact WithBot.coe_le_coe.mp h

end TF33
end

open TfcTf000 TfcTf000.CriticalProfile TF33

theorem Conjectures.Tfc.Tf033 : (by
    classical
    exact
    let target := fun (N : ℕ) (α p q : ℝ) =>
      let X := EuclideanSpace ℝ (Fin N);
      let K : X → ℝ := fun z => if z = 0 then 0 else
        Real.Gamma (((N : ℝ) - α) / 2) /
          (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
      let potential : (X → ℝ) → X → ℝ := fun u x =>
        ∫ y : X, K (x-y) * |u y|^p;
      let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
      let C : (X → ℝ) → ℝ := fun u =>
        (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
      let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
      let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
      let admissible : (X → ℝ) → Prop := fun u =>
        MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
          ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      ground;
    ∀ N : ℕ, 1 ≤ N → let X := EuclideanSpace ℝ (Fin N);
    let σ := (N : ℝ)*(MeasureTheory.volume (Metric.ball (0 : X) 1)).toReal;
    let ψ := fun x : ℝ => deriv Real.Gamma x / Real.Gamma x;
    let κ := -(ψ ((N : ℝ)/2)+ψ 1)/2-Real.log 2;
    let M := fun (m : ℝ) (f : X → ℝ) => AEMeasurable f MeasureTheory.volume ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ f x) ∧
      (∫ x : X, |f x|^m)=1 ∧ (∫ x : X, |f x|^2)=1;
    let H := fun (f : X → ℝ) => ∫⁻ z : X, if 0<‖z‖ ∧ ‖z‖<1 then
      ENNReal.ofReal (‖z‖^(-(N : ℝ))*(∫ x : X, |f (x-z)-f x|^2)) else 0;
    let J := fun (f : X → ℝ) => κ*(∫ x : X, |f x|^2) - (H f).toReal/(2*σ) +
      (∫ z : X, if 1 < ‖z‖ then ‖z‖^(-(N : ℝ))*(∫ x : X, f x*f (x-z)) else 0)/σ;
    let centered := fun (u : X → ℝ) => ∃ f : ℝ → ℝ, AntitoneOn f (Set.Ici 0) ∧ (∀ᵐ x ∂MeasureTheory.volume, u x=f ‖x‖);
    let maxer := fun (m : ℝ) (f : X → ℝ) => M m f ∧ centered f ∧ H f ≠ ⊤ ∧
      (∀ g, M m g → H g ≠ ⊤ → J g ≤ J f);
    let tend := fun (v : ℕ → ℝ) (a : ℝ) => Filter.Tendsto v Filter.atTop (nhds a);
    let strong := fun (s : ℝ) (v : ℕ → X → ℝ) (b : X → ℝ) =>
      Filter.Tendsto (fun j => MeasureTheory.eLpNorm (fun x => v j x-b x) (ENNReal.ofReal s) MeasureTheory.volume) Filter.atTop (nhds 0);
    let select := fun (m : ℝ) (f : X → ℝ) =>
      let p := 2/m;
      let bound := min (N : ℝ) ((N : ℝ)*(p-1));
      (∀ α : ℝ, 0 < α → α < bound → (∃ u, target N α p (2*p) u) ∧
        (∀ u, target N α p (2*p) u → ∃ z : X, centered (fun x => u (z+x)))) ∧
      ∀ (α : ℕ → ℝ) (u : ℕ → X → ℝ) (y : ℕ → X), tend α 0 →
      (∀ j, 0 < α j ∧ α j < bound ∧ target N (α j) p (2*p) (u j) ∧ centered (fun x => u j (y j+x))) →
      let A := fun j => ∫ x : X, |u j x|^2;
      let B := fun j => ∫ x : X, |u j x|^(2*p);
      let c := fun j => (A j / B j)^(1/(2-m));
      let d := fun j => (1/((c j)^2*B j))^(1/(N : ℝ));
      let ρ := fun (j : ℕ) (x : X) => c j*|u j (y j+(d j)⁻¹ • x)|^p;
      let w := fun (j : ℕ) (x : X) => (ρ j x)^(1/p);
      strong m ρ f ∧ strong 2 ρ f ∧ strong 2 w (fun x => |f x|^(1/p)) ∧ strong (2*p) w (fun x => |f x|^(1/p));
    let single := fun m => ∃ f, maxer m f ∧ (∀ g, maxer m g → g =ᵐ[MeasureTheory.volume] f) ∧ select m f;
    ∀ p : ℝ, 2 < p → single (2/p)) := by
  classical
  intro target N hN X σ ψ κ M H J centered maxer tend strong select single p hp
  have hp0 : 0 < p := two_pos.trans hp
  have hp1 : 1 < p := by linarith
  have hm := div_pos two_pos hp0
  obtain ⟨a, v, f, ha, hv, hc, hf, hlim, _⟩ := reference_seq hN hp1
  have hcenter := center_limit hN hc
    (limit_bounded hN hp (tendsto_nhdsWithin_iff.mp ha).1 hv hlim)
  have heq : ∀ g : Profile N, CenteredRadial g → IsGlobalMaximizer N (2/p) g →
      g =ᵐ[lebesgue N] f := fun _ hcg hg => TF33.unique hN hp hg hf hcg hc
  refine ⟨f, (max_iff hN hm).mpr ⟨hcenter, hf⟩, ?_, ?_⟩
  · intro g hg
    obtain ⟨hcg, hmg⟩ := (max_iff hN hm (f := g)).mp hg
    exact heq g (center_radial hN hcg hmg.1.nonnegative) hmg
  have hg (α : ℝ) (hα : 0 < α) (hb : α < min (N:ℝ) ((N:ℝ)*(p-1))) (u : X → ℝ) :
      target N α p (2*p) u ↔ IsGroundState (AlphaZero.zeroParameters N p (2*p) α) u := by
    let par := AlphaZero.zeroParameters N p (2*p) α
    have had := criticalParameters_isAdmissible hN hp1 hα
      (lt_min_iff.mp hb).1 (lt_min_iff.mp hb).2
    let adm (w : Profile N) :=
      MeasureTheory.MemLp w 2 (lebesgue N) ∧ MeasureTheory.MemLp w (ENNReal.ofReal (2*p)) (lebesgue N) ∧
      NonzeroAE w ∧ (N:ℝ)*localEnergy par w - ((N:ℝ)+α)*interaction par w/(2*p) = 0
    have hadm (w : Profile N) : adm w ↔ IsPohozaevCompetitor par w := by
      unfold adm IsPohozaevCompetitor AdmissibleFunction
      rw [pohozaev_eq_localEnergy par w]
      exact and_assoc.symm
    constructor
    · rintro ⟨hw, hpos, he, hmin⟩
      have hw' := (hadm u).mp hw
      exact ⟨had, ⟨hw'.1, hpos, hw'.2.1, he⟩, hw',
        fun z hz => hmin z ((hadm z).mpr hz)⟩
    · intro hw
      exact ⟨(hadm u).mpr hw.isPohozaevCompetitor, hw.isSolution.2.1,
        hw.isSolution.2.2.2, fun z hz => hw.minimizes z ((hadm z).mp hz)⟩
  unfold select
  rw [show 2 / (2 / p) = p by field_simp]
  intro bound
  constructor
  · intro α hα hb
    obtain ⟨u, hu⟩ := original_critical_ground_exists hN hp1 hα
      (lt_min_iff.mp hb).1 (lt_min_iff.mp hb).2
    exact ⟨⟨u, (hg α hα hb u).mpr hu⟩, fun w hw => center_ground ((hg α hα hb w).mp hw)⟩
  · intro α u y ht hu
    exact strong_all hN hp heq (a := α) (u := u) (y := y) ht
      (fun j => (hg (α j) (hu j).1 (hu j).2.1 (u j)).mp (hu j).2.2.1)
      (fun j => (hu j).2.2.2)
