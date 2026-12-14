import Conjectures.Tfc.Tf086SmoothTests.Upstream.Mellin
/-
SPDX-License-Identifier: Apache-2.0
Original author: kamyururi (KamyuRuri), Goldbach Proofs, PR 10170.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/lean/Conjectures/Tfc/Tf086Part03SmoothTests/Bubble.lean
Modified by mili-ux for TF086. Moved to a local module directory,
updated dependency paths and isolated names under Tf086LocalProof.
The mathematical proofs and original notices are preserved.
See the complete license at the root of this same repository, LICENSE.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/LICENSE
-/

namespace Tf086LocalProof

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace DotSpherical
open TF082 TF086compact

/-- Euclidean conformal family, with a genuine value even at radius zero. -/
def bubbleProfile (C R r : ℝ) := C / (Real.sqrt (R ^ 2 + r ^ 2)) ^ 3

def unitProfile : ℝ → ℝ := bubbleProfile (2 / Real.pi) 1

def unitBubble (x : X) := unitProfile ‖x‖

theorem bubbleProfile_pos {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (r : ℝ) :
    0 < bubbleProfile C R r := by unfold bubbleProfile; positivity

theorem bubbleProfile_anti {C R : ℝ} (hC : 0 < C) (hR : 0 < R) :
    AntitoneOn (bubbleProfile C R) (Ioi 0) := by
  intro r hr s _ hrs
  have hr' := mem_Ioi.mp hr
  unfold bubbleProfile
  gcongr

theorem logs_bubbleProfile (C R : ℝ) : logs (bubbleProfile C R) = TF086c.logBubble C R := by
  funext t
  unfold logs bubbleProfile TF086c.logBubble
  rw [two_mul, Real.exp_add, ← sq, Real.rpow_div_two_eq_sqrt (3:ℝ) (by positivity)]
  norm_cast

theorem unitProfile_eq (r : ℝ) :
    unitProfile r = (2/Real.pi) / (Real.sqrt (1 + r ^ 2)) ^ 3 := by
  simp [unitProfile,bubbleProfile]

theorem unitBubble_pos (x : X) : 0 < unitBubble x :=
  bubbleProfile_pos (by positivity) zero_lt_one _

theorem unitBubble_cont : Continuous unitBubble := by
  unfold unitBubble unitProfile bubbleProfile
  fun_prop (disch := intros; positivity)

theorem unitBubble_dec : decreasing unitBubble :=
  ⟨unitProfile,bubbleProfile_anti (by positivity) zero_lt_one, .of_forall (fun _ => rfl)⟩

theorem ampl_unit : ampl unitProfile = bubbleWeight := by
  funext t
  have ha : 0 < ampl unitProfile t := by
    unfold ampl
    rw [unitProfile_eq]
    positivity
  apply le_antisymm
  all_goals
    apply le_of_sq_le_sq _ (by first | exact (bubbleWeight_pos _).le | exact ha.le)
    rw [ampl_sq, bubbleWeight_sq,unitProfile_eq,div_pow,
      show ((Real.sqrt (1+Real.exp t^2))^3)^2 = ((Real.sqrt (1+Real.exp t^2))^2)^3 by ring,
      Real.sq_sqrt (by positivity), rim]
    field_simp
    norm_num

theorem unitBubble_mass : TF082.A unitBubble = 1 := by
  have hb := (transport_integral (f := unitBubble) (fr := unitProfile)
    (.of_forall fun _ => rfl) (fun _ => 1)).1
  simpa only [TF082.A,mul_one,ampl_unit,bubbleWeight_mass] using hb.symm

theorem unitBubble_mem : MemLp unitBubble 2 volume := by
  rw [memLp_two_iff_integrable_sq unitBubble_cont.aestronglyMeasurable]
  by_contra h
  have ha := unitBubble_mass
  unfold TF082.A at ha
  rw [integral_undef h] at ha
  exact zero_ne_one ha

private theorem sqrt_lift_le {r s d : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hd : 0 ≤ d) (hrs : r - s ≤ d) :
    Real.sqrt (1+r^2) - Real.sqrt (1+s^2) ≤ d := by
  have hl : s ≤ Real.sqrt (1+s^2) :=
    (Real.le_sqrt hs (by positivity)).mpr (le_add_of_nonneg_left zero_le_one)
  apply sub_le_iff_le_add.mpr
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hu := pow_le_pow_left₀ hr (show r ≤ s+d by linarith only [hrs]) 2
  nlinarith only [hu, Real.sq_sqrt (show 0 ≤ 1+s^2 by positivity),
    mul_le_mul_of_nonneg_left hl hd]

private theorem cube_diff {a b d C : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 0 ≤ d)
    (hC : 0 < C) (hab : a - b ≤ d) : C / b^3 - C / a^3 ≤ 3 * d * (C / b^3) := by
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have hb' : 0 < b := zero_lt_one.trans_le hb
  by_cases h : b ≤ a
  · have hc : a ^ 3 - b ^ 3 ≤ 3 * d * a ^ 3 := by
      calc
        _ = (a-b)*(a^2+a*b+b^2) := by ring
        _ ≤ d*(a^2+a^2+a^2) := by gcongr; nlinarith
        _ = 3*d*a^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (by decide : (2:ℕ) ≤ 3)) (by positivity)
    field_simp
    linarith only [hc]
  · exact (sub_nonpos.mpr (by have := le_of_not_ge h; gcongr)).trans (by positivity)

theorem unitBubble_increment (x z : X) :
    (unitBubble (x+z) - unitBubble x)^2 ≤
      9 * ‖z‖^2 * (unitBubble x ^ 2 + unitBubble (x+z) ^ 2) := by
  have hb := abs_norm_sub_norm_le (x+z) x
  rw [add_sub_cancel_left, abs_sub_le_iff] at hb
  have h (x y : X) (hxy : ‖x‖ - ‖y‖ ≤ ‖z‖) :
      unitBubble y - unitBubble x ≤ 3 * ‖z‖ * unitBubble y := by
    simp only [unitBubble,unitProfile_eq]
    exact cube_diff (Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖x‖]))
      (Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖y‖])) (norm_nonneg _) (by positivity)
      (sqrt_lift_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hxy)
  rcases le_total (unitBubble x) (unitBubble (x+z)) with hl|hl
  · apply (pow_le_pow_left₀ (sub_nonneg.mpr hl) (h _ _ hb.2) 2).trans
    rw [mul_pow,mul_pow]
    nlinarith only [mul_nonneg (sq_nonneg ‖z‖) (sq_nonneg (unitBubble x))]
  · rw [sub_sq_comm]
    apply (pow_le_pow_left₀ (sub_nonneg.mpr hl) (h _ _ hb.1) 2).trans
    rw [mul_pow,mul_pow]
    nlinarith only [mul_nonneg (sq_nonneg ‖z‖) (sq_nonneg (unitBubble (x+z)))]

theorem unitBubble_inc (z : X) : inc unitBubble z ≤ 18 * ‖z‖^2 := by
  have hf := unitBubble_mem.integrable_sq
  have he := hf.comp_add_right z
  have hi : Integrable (fun x => unitBubble x ^ 2 + unitBubble (x+z) ^ 2) volume :=
    hf.add he
  refine (integral_mono_of_nonneg (.of_forall (fun _ => sq_nonneg _))
    (hi.const_mul (9 * ‖z‖^2)) (.of_forall fun x => unitBubble_increment x z)).trans_eq ?_
  rw [integral_const_mul,integral_add hf he,integral_add_right_eq_self (fun x => unitBubble x^2)]
  change 9 * ‖z‖^2 * (TF082.A unitBubble + TF082.A unitBubble) = _
  rw [unitBubble_mass]
  ring

theorem unitBubble_energy : TF082.H unitBubble ≠ ⊤ := by
  apply (H_val (f := unitBubble) ?_).1
  apply (Smooth082.inv_ball_integrable.const_mul (18:ℝ)).mono'
    (nr_meas unitBubble_mem.aestronglyMeasurable _)
  filter_upwards with z
  rw [Real.norm_of_nonneg (nr_nn _ _ z),nr]
  split
  · next hz =>
    rw [indicator_of_mem (mem_ball_zero_iff.mpr hz.2)]
    apply (mul_le_mul_of_nonneg_left (unitBubble_inc z) (kpos z)).trans_eq
    have hp := hz.1
    rw [kernel_eq]
    field_simp
  · exact mul_nonneg (by norm_num) (indicator_nonneg (fun _ _ => by positivity) _)

end DotSpherical
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace DotSpherical
open TF082 TF086compact

theorem unitBubble_moment : Integrable (fun x => mom (unitBubble x)) volume := by
  let C : ℝ := 2/Real.pi
  let D := |Real.log C| + 3
  have hC : 0 < C := by unfold C; positivity
  have hD : 0 < D := by unfold D; positivity
  apply (TF086transfer.rw_inv_int.const_mul ((9*C*D)^2)).mono'
    (by apply Measurable.aestronglyMeasurable; have := unitBubble_cont.measurable; unfold mom; fun_prop)
  filter_upwards with x
  let a := Real.sqrt (1 + ‖x‖^2)
  have ha : 1 ≤ a := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have he : unitBubble x = C / a^3 := unitProfile_eq _
  have hℓ : |Real.log (unitBubble x)| ≤ D * a := by
    rw [he, Real.log_div hC.ne' (by positivity), Real.log_pow]
    push_cast
    have h0 := Real.log_nonneg ha
    have h1 := Real.log_le_sub_one_of_pos ha'
    have h2 := le_mul_of_one_le_right (abs_nonneg (Real.log C)) ha
    unfold D
    apply abs_le.mpr
    constructor <;> linarith only [h0,h1,h2,le_abs_self (Real.log C),neg_le_abs (Real.log C)]
  have hr : TF086transfer.rwgt x ≤ 3 * a := by
    have hu : ‖x‖ ≤ a := (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
      (le_add_of_nonneg_left zero_le_one)
    unfold TF086transfer.rwgt
    linarith only [ha,hu]
  have hr' : 0 < TF086transfer.rwgt x := by unfold TF086transfer.rwgt; positivity
  have hb : |unitBubble x * Real.log (unitBubble x)| ≤ 9 * C * D / TF086transfer.rwgt x ^ 2 := by
    rw [abs_mul,abs_of_pos (unitBubble_pos _)]
    apply (mul_le_mul_of_nonneg_left hℓ (unitBubble_pos x).le).trans
    rw [he]
    calc
      _ = 9*C*D / (3*a)^2 := by field_simp; ring
      _ ≤ _ := by gcongr
  rw [mom, Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, TF086transfer.rw_inv]
  apply (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans_eq
  rw [div_pow,← pow_mul]
  rfl

theorem unitBubble_ent_int : Integrable (fun x => ent (unitBubble x)) volume := by
  have hm : MemLp (fun x => unitBubble x * Real.log (unitBubble x)) 2 volume :=
    (memLp_two_iff_integrable_sq
      (unitBubble_mem.aemeasurable.mul unitBubble_mem.aemeasurable.log).aestronglyMeasurable).mpr
      unitBubble_moment
  apply (unitBubble_mem.integrable_mul hm).congr
  exact .of_forall fun x => by simp only [ent,Pi.mul_apply]; ring

theorem unitBubble_space : TF086transfer.Espace unitBubble := by
  refine ⟨unitBubble_mem,(TF086transfer.H_iff unitBubble_mem).mpr unitBubble_energy,?_⟩
  have h := weight_bound unitBubble_dec unitBubble_mem
    (.of_forall fun x => (unitBubble_pos x).le) unitBubble_mass unitBubble_ent_int
  exact h.congr (.of_forall fun x => mul_comm _ _)

/-- Entropy-zero physical bubble; no sharpness assumption in this construction. -/
def trialAmp : ℝ := Real.exp (-Ent unitBubble)
def trialScale : ℝ := Real.exp (-2 * Ent unitBubble / 3)
def trialBubble : X → ℝ := dilation trialAmp trialScale unitBubble

theorem trialAmp_pos : 0 < trialAmp := Real.exp_pos _
theorem trialScale_pos : 0 < trialScale := Real.exp_pos _

theorem trial_factor : trialAmp ^ 2 / trialScale ^ 3 = 1 := by
  unfold trialAmp trialScale
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_sub]
  push_cast
  ring_nf
  exact Real.exp_zero

theorem trialBubble_pos (x : X) : 0 < trialBubble x :=
  mul_pos trialAmp_pos (unitBubble_pos _)

theorem trialBubble_valid : valid trialBubble := by
  obtain ⟨he,hi,-⟩ := moment_formulas unitBubble_mem unitBubble_moment trialScale_pos trialAmp_pos
  have hm : Continuous trialBubble := by
    unfold trialBubble dilation
    have := unitBubble_cont
    fun_prop
  refine ⟨hm.aemeasurable, .of_forall fun x => (trialBubble_pos x).le,
    (J_exact unitBubble_space trialScale_pos trialAmp 0).1,
    weighted_dil unitBubble_space trialScale_pos trialAmp, ?_, ?_, hi⟩
  · rw [trialBubble,A_dil trialScale_pos,trial_factor,unitBubble_mass,mul_one]
  · rw [trialBubble,he,trial_factor,unitBubble_mass,trialAmp,Real.log_exp]
    ring

theorem trialBubble_admissible : TF086transfer.admissible trialBubble :=
  (TF086transfer.adm_iff _).mpr trialBubble_valid

theorem trialBubble_J (κ : ℝ) :
    J κ trialBubble = J κ unitBubble + 2/3 * Ent unitBubble := by
  rw [trialBubble,(J_exact unitBubble_space trialScale_pos trialAmp κ).2,
    trial_factor,unitBubble_mass,trialScale,Real.log_exp]
  ring

theorem trialBubble_M : M trialBubble = M unitBubble - (Ent unitBubble)^2 := by
  rw [trialBubble,(moment_formulas unitBubble_mem unitBubble_moment
    trialScale_pos trialAmp_pos).2.2,trial_factor,unitBubble_mass,trialAmp,Real.log_exp]
  ring

def trialC := trialAmp * (2/Real.pi) / trialScale ^ 3
def trialR := trialScale⁻¹
def trialProfile := bubbleProfile trialC trialR

theorem trialC_pos : 0 < trialC := by
  have := trialAmp_pos
  have := trialScale_pos
  unfold trialC
  positivity

theorem trialR_pos : 0 < trialR := inv_pos.mpr trialScale_pos

theorem dilated_bubble_profile {L : ℝ} (hL : 0 < L) (a : ℝ) (x : X) :
    dilation a L unitBubble x = bubbleProfile (a * (2/Real.pi) / L ^ 3) L⁻¹ ‖x‖ := by
  have he : 1 + (L * ‖x‖)^2 = L ^ 2 * ((L⁻¹)^2 + ‖x‖^2) := by field_simp
  rw [dilation,unitBubble,unitProfile_eq,norm_smul,Real.norm_of_nonneg hL.le,
    he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hL.le, bubbleProfile, mul_pow]
  ring

theorem trialBubble_profile (x : X) : trialBubble x = trialProfile ‖x‖ :=
  dilated_bubble_profile trialScale_pos trialAmp x

theorem trialBubble_dec : decreasing trialBubble :=
  ⟨trialProfile,bubbleProfile_anti trialC_pos trialR_pos,.of_forall trialBubble_profile⟩

theorem trialBubble_max {κ τ : ℝ} {f : X → ℝ}
    (hmax : ∀ j, valid j → J κ j - τ*M j/2 ≤ J κ f - τ*M f/2) :
    J κ trialBubble - τ * M trialBubble / 2 ≤ J κ f - τ * M f/2 :=
  hmax trialBubble trialBubble_valid

end DotSpherical
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace DotSpherical
open TF082 TF086compact
open EuclideanGeometry
open scoped RealInnerProductSpace

/-- The renormalised mass of one Euclidean bubble, in radial coordinates. -/
def euclidV (r : ℝ) := ((Real.sqrt (1+r^2))^3)⁻¹
def euclidCut (R r : ℝ) := euclidV r - if R < r then (r^3)⁻¹ else 0
def euclidPrim (r : ℝ) := Real.arsinh r - r / Real.sqrt (1+r^2)

theorem euclidPrim_deriv (r : ℝ) : HasDerivAt euclidPrim (r^2 * euclidV r) r := by
  have h : HasDerivAt (fun x : ℝ => Real.sqrt (1+x^2)) (2*r/(2*Real.sqrt (1+r^2))) r := by
    have hu : HasDerivAt (fun x : ℝ => 1+x^2) (2*r) r := by
      simpa using ((hasDerivAt_id' r).pow 2).const_add 1
    exact hu.sqrt (by positivity)
  apply ((Real.hasDerivAt_arsinh r).sub
    ((hasDerivAt_id' r).div h (by positivity))).congr_deriv
  unfold euclidV
  have hs : 0 < Real.sqrt (1+r^2) := by positivity
  field_simp
  ring

theorem euclidPrim_lim : Tendsto (fun r => euclidPrim r - Real.log r) atTop
    (𝓝 (Real.log 2 - 1)) := by
  have ht : Tendsto (fun r : ℝ => Real.sqrt (1+(r⁻¹)^2)) atTop (𝓝 1) := by
    have hi : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa using ((hi.pow 2).const_add 1).sqrt
  have hl : Tendsto (fun r : ℝ => Real.log (1+Real.sqrt (1+(r⁻¹)^2)) -
      (Real.sqrt (1+(r⁻¹)^2))⁻¹) atTop (𝓝 (Real.log 2 - 1)) := by
    simpa only [one_add_one_eq_two, inv_one] using
      (((ht.const_add 1).log (by norm_num)).sub (ht.inv₀ one_ne_zero))
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have he : Real.sqrt (1+r^2) = r * Real.sqrt (1+(r⁻¹)^2) := by
    rw [show 1+r^2 = r^2*(1+(r⁻¹)^2) by field_simp; ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hr.le]
  unfold euclidPrim Real.arsinh
  rw [he, show r + r * Real.sqrt (1+(r⁻¹)^2) = r*(1+Real.sqrt (1+(r⁻¹)^2)) by ring,
    Real.log_mul hr.ne' (by positivity), show r / (r * Real.sqrt (1+(r⁻¹)^2)) =
      (Real.sqrt (1+(r⁻¹)^2))⁻¹ by field_simp]; ring

theorem euclidCut_radial {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun r => r^2 * euclidCut R r) (Ioi 0) volume ∧
    (∫ r in Ioi 0, r^2 * euclidCut R r) = Real.log 2 - 1 + Real.log R := by
  let F := fun r => r^2 * euclidCut R r
  have h0 : Continuous (fun r => r^2 * euclidV r) := by
    unfold euclidV; fun_prop (disch := intros; positivity)
  have he : EqOn F (fun r => r^2 * euclidV r) (Icc 0 R) := by
    intro r hr
    simp only [F,euclidCut,not_lt.mpr hr.2,ite_false,sub_zero]
  have hn : IntegrableOn F (Ioc 0 R) volume := by
    refine (h0.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun ?_ measurableSet_Ioc
    exact (he.mono Ioc_subset_Icc_self).symm
  have hn' : (∫ r in (0:ℝ)..R, F r) = euclidPrim R := by
    rw [intervalIntegral.integral_congr (g := fun r => r^2 * euclidV r)
      (by rwa [uIcc_of_le hR.le]),intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => euclidPrim_deriv r) (h0.intervalIntegrable _ _)]
    simp [euclidPrim]
  have hc : ContinuousWithinAt (fun r => euclidPrim r - Real.log r) (Ici R) R :=
    ((euclidPrim_deriv R).continuousAt.sub (Real.continuousAt_log hR.ne')).continuousWithinAt
  have hd : ∀ r ∈ Ioi R, HasDerivAt (fun r => euclidPrim r - Real.log r) (F r) r := by
    intro r hr
    have hr' := hR.trans hr
    apply ((euclidPrim_deriv r).sub (Real.hasDerivAt_log hr'.ne')).congr_deriv
    unfold F euclidCut
    rw [ite_eq_left (mem_Ioi.mp hr)]
    field_simp
  have hneg : ∀ r ∈ Ioi R, F r ≤ 0 := by
    intro r hr
    have hr' := hR.trans hr
    unfold F euclidCut euclidV
    rw [ite_eq_left (mem_Ioi.mp hr)]
    refine mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr ?_)
    have h : r ≤ Real.sqrt (1 + r^2) :=
      (Real.le_sqrt hr'.le (by positivity)).mpr (le_add_of_nonneg_left zero_le_one)
    gcongr
  have ht := integrableOn_Ioi_deriv_of_nonpos hc hd hneg euclidPrim_lim
  have ht' := integral_Ioi_of_hasDerivAt_of_nonpos hc hd hneg euclidPrim_lim
  have hi : IntegrableOn F (Ioi 0) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi hR.le]
    exact hn.union ht
  refine ⟨hi,?_⟩
  change (∫ r in Ioi 0, F r) = _
  rw [← intervalIntegral.integral_interval_add_Ioi hi ht, hn', ht']
  ring

theorem euclidCut_integral {R : ℝ} (hR : 0 < R) :
    Integrable (fun z : X => euclidCut R ‖z‖) volume ∧
    (∫ z : X, euclidCut R ‖z‖) = σ * (Real.log 2 - 1 + Real.log R) := by
  obtain ⟨hi,hv⟩ := euclidCut_radial hR
  constructor
  · rw [integrable_fun_norm_addHaar volume (f := euclidCut R)]
    simpa only [X,finrank_euclideanSpace_fin,Nat.reduceSub,smul_eq_mul] using hi
  · rw [integral_fun_norm_addHaar volume (euclidCut R), ← sphere_factor]
    simp only [X,finrank_euclideanSpace_fin,Nat.reduceSub,smul_eq_mul,nsmul_eq_mul,
      Nat.cast_ofNat,hv]
    ring

end DotSpherical
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace DotSpherical
open TF082 TF086compact
open EuclideanGeometry
open scoped RealInnerProductSpace

/-- The 3D Kelvin Jacobian for the sphere of radius √R. -/
theorem kelvin_det {R : ℝ} (hR : 0 < R) (z : X) :
    |(fderiv ℝ (inversion (0:X) (Real.sqrt R)) z).det| = (R / ‖z‖^2)^3 := by
  rw [fderiv_inversion,dist_zero_right]
  let K := (ℝ ∙ (z - (0:X)))ᗮ
  change |LinearMap.det (((Real.sqrt R / ‖z‖)^2) •
    (K.reflection.toLinearMap : X →ₗ[ℝ] X))| = _
  rw [LinearMap.det_smul,Submodule.det_reflection,abs_mul,abs_pow,abs_of_nonneg (sq_nonneg _),abs_pow,
    abs_neg,abs_one,one_pow,mul_one,
    div_pow,Real.sq_sqrt hR.le]
  simp only [X,finrank_euclideanSpace_fin]

theorem kelvin_transport {R : ℝ} (hR : 0 < R) (g : X → ℝ) :
    (Integrable g volume ↔ Integrable (fun z =>
      (R / ‖z‖^2)^3 * g (inversion (0:X) (Real.sqrt R) z)) volume) ∧
    (∫ z, g z) = ∫ z, (R / ‖z‖^2)^3 * g (inversion (0:X) (Real.sqrt R) z) := by
  let T := inversion (0:X) (Real.sqrt R)
  let S := ({0} : Set X)ᶜ
  have hT := inversion_bijective (0:X) (Real.sqrt_pos_of_pos hR).ne'
  have hS : MeasurableSet S := (measurableSet_singleton _).compl
  have him : T '' S = S := by
    unfold T S
    rw [Set.image_compl_eq hT,image_singleton,inversion_self]
  have hr : (volume : Measure X).restrict S = volume :=
    Measure.restrict_eq_self_of_ae_mem (volume.ae_ne (0:X))
  have hd : ∀ z ∈ S, HasFDerivWithinAt T (fderiv ℝ T z) S z := by
    intro z hz
    unfold T
    rw [fderiv_inversion]
    exact (hasFDerivAt_inversion hz).hasFDerivWithinAt
  have hi := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hd hT.1.injOn g
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume hS hd hT.1.injOn g
  rw [him] at hi he
  simp only [IntegrableOn,hr,smul_eq_mul,T,kelvin_det hR] at hi he
  exact ⟨hi,he⟩

def kelvinSize (x : X) := 1 + ‖x‖^2
def kelvinAt (x : X) := inversion (0:X) (Real.sqrt (kelvinSize x))

theorem kelvinSize_pos (x : X) : 0 < kelvinSize x := by unfold kelvinSize; positivity

theorem kelvinAt_norm (x z : X) : ‖kelvinAt x z‖ = kelvinSize x / ‖z‖ := by
  unfold kelvinAt
  simpa only [dist_zero_right, Real.sq_sqrt (kelvinSize_pos x).le] using
    dist_inversion_center (0:X) z (Real.sqrt (kelvinSize x))

theorem kelvinAt_smul (x z : X) : kelvinAt x z = (kelvinSize x / ‖z‖^2) • z := by
  simp [kelvinAt,inversion_def,div_pow,Real.sq_sqrt (kelvinSize_pos x).le]

theorem kelvinAt_size (x : X) {z : X} (hz : z ≠ 0) :
    kelvinSize (x + kelvinAt x z) = kelvinSize x * kelvinSize (x+z) / ‖z‖^2 := by
  have hp := norm_pos_iff.mpr hz
  rw [kelvinSize,norm_add_sq_real,kelvinAt_norm,kelvinAt_smul,real_inner_smul_right]
  unfold kelvinSize
  rw [norm_add_sq_real]
  field_simp
  ring

theorem kelvinAt_ratio (x : X) {z : X} (hz : z ≠ 0) :
    unitBubble (x+kelvinAt x z) / unitBubble x = ‖z‖^3 * euclidV ‖x+z‖ := by
  have hp := norm_pos_iff.mpr hz
  have hs := kelvinSize_pos x
  have hs' := kelvinSize_pos (x+z)
  have hu (y : X) : unitBubble y = (2 / Real.pi) / (Real.sqrt (kelvinSize y))^3 :=
    unitProfile_eq _
  rw [hu,hu,kelvinAt_size x hz,Real.sqrt_div (by positivity),Real.sqrt_sq hp.le,
    Real.sqrt_mul hs.le]
  change _ = ‖z‖^3 * ((Real.sqrt (kelvinSize (x+z)))^3)⁻¹
  field_simp

/-- Desingularised Euclidean log-Riesz row for the conformal trial. -/
def euclidRow (x z : X) :=
  (unitBubble (x+z) / unitBubble x - if ‖z‖ < 1 then 1 else 0) / ‖z‖^3

def shiftedCut (x z : X) :=
  euclidV ‖x+z‖ - if kelvinSize x < ‖z‖ then (‖z‖^3)⁻¹ else 0

theorem kelvinAt_row (x : X) {z : X} (hz : z ≠ 0) :
    (kelvinSize x / ‖z‖^2)^3 * euclidRow x (kelvinAt x z) = shiftedCut x z := by
  have hp := norm_pos_iff.mpr hz
  have hs := kelvinSize_pos x
  simp only [euclidRow,kelvinAt_ratio x hz,kelvinAt_norm,div_lt_one hp,shiftedCut]
  split <;> field_simp
  ring

theorem shift_integral_zero (x : X) :
    (∫ z : X, euclidV ‖x+z‖ - euclidV ‖z‖) = 0 := by
  let g := fun z : X => euclidV ‖x+z‖ - euclidV ‖z‖
  have he : (fun z => g (-(z+x))) = fun z => - g z := by
    funext z
    unfold g
    rw [show x + -(z+x) = -z by abel,norm_neg,norm_neg,add_comm z x]
    ring
  have h := integral_add_right_eq_self (μ := volume) (fun z => g (-z)) x
  rw [he,integral_neg,integral_neg_eq_self] at h
  change (∫ z, g z) = 0
  linarith only [h]

theorem euclidRow_integral (x : X) (hi : Integrable (euclidRow x) volume) :
    (∫ z, euclidRow x z) = σ * (Real.log 2 - 1 + Real.log (kelvinSize x)) := by
  obtain ⟨hu,hv⟩ := kelvin_transport (kelvinSize_pos x) (euclidRow x)
  have he : (fun z => (kelvinSize x / ‖z‖^2)^3 * euclidRow x
      (inversion (0:X) (Real.sqrt (kelvinSize x)) z)) =ᵐ[volume] shiftedCut x := by
    filter_upwards [volume.ae_ne (0:X)] with z hz
    exact kelvinAt_row x hz
  have hs := (hu.mp hi).congr he
  obtain ⟨hc,hc'⟩ := euclidCut_integral (kelvinSize_pos x)
  have hdiff : (fun z : X => shiftedCut x z - euclidCut (kelvinSize x) ‖z‖) =
      fun z => euclidV ‖x+z‖ - euclidV ‖z‖ := by
    funext z
    unfold shiftedCut euclidCut
    ring
  have h := shift_integral_zero x
  rw [← hdiff,integral_sub hs hc,sub_eq_zero] at h
  rw [hv,integral_congr_ae he,h,hc']

end DotSpherical
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace DotSpherical
open TF082 TF086compact
open EuclideanGeometry
open scoped RealInnerProductSpace
open TF086transfer (μ shear mp far far_int far_fiber)

def kelvinMinor (z : X) :=
  (ball (0:X) 1).indicator (fun z => (‖z‖^2)⁻¹) z

theorem kelvinMinor_int : Integrable kelvinMinor volume := by
  unfold kelvinMinor
  rw [integrable_indicator_iff measurableSet_ball]
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2)
    (by simp [X]) (by norm_num [X]) (.of_forall fun z => ?_) (by fun_prop)
  rw [Real.norm_of_nonneg (by positivity),Real.rpow_neg (norm_nonneg _),one_mul]
  norm_cast

theorem kelvinMinor_nonneg (z : X) : 0 ≤ kelvinMinor z :=
  indicator_nonneg (fun _ _ => by positivity) _

/-- Integrable unsymmetrised near interaction. -/
def bareNear (p : X × X) :=
  if ‖p.2‖ < 1 then kernel p.2 *
    (unitBubble p.1 * unitBubble (p.1+p.2) - unitBubble p.1^2) else 0

theorem bareNear_bound (x z : X) :
    ‖bareNear (x,z)‖ ≤ 3 * (kelvinMinor z * unitBubble x^2 +
                          kelvinMinor z * unitBubble (x+z)^2) := by
  have hp := unitBubble_pos x
  have hp' := unitBubble_pos (x+z)
  have hT := kelvinMinor_nonneg z
  by_cases hz : ‖z‖ < 1
  · have hq : |unitBubble x * unitBubble (x+z) - unitBubble x^2| ≤
        3 * ‖z‖ * (unitBubble x^2 + unitBubble (x+z)^2) := by
      rw [show unitBubble x * unitBubble (x+z) - unitBubble x^2 =
        unitBubble x * (unitBubble (x+z)-unitBubble x) by ring]
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_abs,mul_pow]
      refine (mul_le_mul_of_nonneg_left (unitBubble_increment x z) (sq_nonneg _)).trans ?_
      calc
        _ ≤ (unitBubble x^2 + unitBubble (x+z)^2) *
            (9*‖z‖^2*(unitBubble x^2+unitBubble (x+z)^2)) := by
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
        _ = _ := by ring
    simp only [bareNear,hz,ite_true,Real.norm_eq_abs,abs_mul,abs_of_nonneg (kpos z)]
    apply (mul_le_mul_of_nonneg_left hq (kpos z)).trans_eq
    rw [kelvinMinor,indicator_of_mem (mem_ball_zero_iff.mpr hz),kernel_eq]
    by_cases he : z = 0
    · simp [he]
    have hn := norm_pos_iff.mpr he
    field_simp
  · simp only [bareNear,hz,ite_false,norm_zero]
    positivity

theorem bareNear_int : Integrable bareNear μ := by
  have hi := kelvinMinor_int.mul_prod unitBubble_mem.integrable_sq
  have hj := (mp.integrable_comp_of_integrable hi).swap
  have hme : Measurable bareNear := by
    have := unitBubble_cont.measurable
    unfold bareNear kernel
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const
  apply ((hi.swap.add hj).const_mul (3:ℝ)).mono' hme.aestronglyMeasurable
  filter_upwards with p
  rcases p with ⟨x,z⟩
  change ‖bareNear (x,z)‖ ≤ 3 * (kelvinMinor z * unitBubble x^2 +
                          kelvinMinor z * unitBubble (z+x)^2)
  rw [add_comm z x]
  exact bareNear_bound x z

theorem bareNear_fiber (z : X) :
    (∫ x, bareNear (x,z)) = -(nr 1 unitBubble z)/2 := by
  have hf := unitBubble_mem
  have hi : Integrable (fun x => unitBubble x * unitBubble (x+z)) volume :=
    hf.integrable_mul (hf.comp_measurePreserving (measurePreserving_add_right volume z))
  by_cases hz : z = 0
  · simp [hz,bareNear,nr,kernel_eq]
  have hp := norm_pos_iff.mpr hz
  by_cases h : ‖z‖ < 1
  · simp only [bareNear,nr,h,hp,ite_true,true_and,integral_const_mul,
      integral_sub hi hf.integrable_sq,inc_eq hf]
    unfold corr TF082.A
    ring
  · simp [bareNear,nr,h]

def fullRow (p : X × X) := unitBubble p.1 ^ 2 * euclidRow p.1 p.2

theorem fullRow_eq :
    fullRow = bareNear + (far unitBubble unitBubble ∘ shear) := by
  ext p
  rcases p with ⟨x,z⟩
  change unitBubble x ^ 2 * euclidRow x z = bareNear (x,z) + far unitBubble unitBubble (x,x+z)
  have hp := unitBubble_pos x
  simp only [euclidRow,bareNear,far,kernel_eq,show x-(x+z) = -z by abel,norm_neg]
  by_cases hz : ‖z‖ < 1
  · simp only [hz,hz.not_ge,ite_true,ite_false]
    rw [div_eq_mul_inv, sub_mul, div_eq_mul_inv]
    field_simp
    ring
  · simp only [hz,le_of_not_gt hz,ite_true,ite_false,sub_zero,zero_add]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    field_simp

theorem fullRow_int : Integrable fullRow μ := by
  rw [fullRow_eq]
  exact bareNear_int.add (mp.integrable_comp_of_integrable
    (far_int unitBubble_space unitBubble_space))

theorem fullRow_bal :
    (∫ p, fullRow p ∂μ) = ∫ z, bal 1 unitBubble z := by
  have hg := mp.integrable_comp_of_integrable (far_int unitBubble_space unitBubble_space)
  have hn := (TF086transfer.near_iff unitBubble_mem).mp unitBubble_space.2.1
  have hf := fr_all unitBubble_space
  rw [fullRow_eq]
  simp only [Pi.add_apply]
  rw [integral_add bareNear_int hg,
    integral_prod_symm _ bareNear_int,integral_prod_symm _ hg]
  have he : (fun z => ∫ x, bareNear (x,z)) = fun z => -(nr 1 unitBubble z)/2 :=
    funext bareNear_fiber
  simp only [Function.comp_apply]
  rw [he,integral_div,integral_neg,integral_congr_ae (far_fiber unitBubble)]
  unfold bal
  rw [integral_sub hf (hn.div_const _),integral_div]
  ring

theorem fullRow_fiber : ∀ᵐ x ∂volume, (∫ z, fullRow (x,z)) =
    unitBubble x^2 * (σ * (Real.log 2 - 1 + Real.log (kelvinSize x))) := by
  filter_upwards [fullRow_int.prod_right_ae] with x hx
  have hp := unitBubble_pos x
  have hi : Integrable (euclidRow x) volume := by
    refine (hx.const_mul ((unitBubble x^2)⁻¹)).congr ?_
    filter_upwards with z
    change (unitBubble x^2)⁻¹ * (unitBubble x^2 * euclidRow x z) = _
    rw [inv_mul_cancel_left₀ (by positivity)]
  change (∫ z, unitBubble x^2 * euclidRow x z) = _
  rw [integral_const_mul, euclidRow_integral x hi]

theorem unitBubble_log (x : X) :
    Real.log (kelvinSize x) = 2/3 * (Real.log (2/Real.pi) - Real.log (unitBubble x)) := by
  have hs := kelvinSize_pos x
  have hu : unitBubble x = (2/Real.pi) / (Real.sqrt (kelvinSize x))^3 := unitProfile_eq _
  rw [hu, Real.log_div (show (2:ℝ)/Real.pi ≠ 0 by positivity) (by positivity), Real.log_pow,Real.log_sqrt hs.le]
  push_cast
  ring

theorem fullRow_value :
    (∫ p, fullRow p ∂μ) = σ * (Real.log 2 - 1 + 2/3 * Real.log (2/Real.pi) -
                                2/3 * Ent unitBubble) := by
  let C := Real.log 2 - 1 + 2/3 * Real.log (2/Real.pi)
  have he (x : X) : unitBubble x^2 * (σ * (Real.log 2 - 1 + Real.log (kelvinSize x))) =
      σ * (C * unitBubble x^2 - 2/3 * ent (unitBubble x)) := by
    rw [unitBubble_log]
    unfold C ent
    ring
  rw [integral_prod _ fullRow_int,integral_congr_ae fullRow_fiber]
  simp only [he,integral_const_mul]
  rw [integral_sub (unitBubble_mem.integrable_sq.const_mul _) (unitBubble_ent_int.const_mul _),
    integral_const_mul,integral_const_mul]
  change σ * (C * TF082.A unitBubble - 2/3 * Ent unitBubble) = _
  rw [unitBubble_mass,mul_one]

theorem trialBubble_value (κ : ℝ) :
    J κ trialBubble = κ + Real.log 2 - 1 + 2/3 * Real.log (2/Real.pi) := by
  have hσ : 0 < σ := by unfold σ; positivity
  rw [trialBubble_J,J_bal ((TF086transfer.near_iff unitBubble_mem).mp unitBubble_space.2.1)
    (fr_all unitBubble_space),← fullRow_bal,fullRow_value,unitBubble_mass,
    mul_div_cancel_left₀ _ hσ.ne']
  ring

end DotSpherical
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace DotSpherical


/-- The exact constants appearing in the frozen three-dimensional endpoint statement. -/
def physicalKappa : ℝ := deriv (fun a : ℝ => Real.Gamma ((3-a)/2) /
  ((2:ℝ)^a * Real.Gamma (3/2) * Real.Gamma (1+a/2))) 0

def mellinConst : ℝ := 2*Real.log 2 + 2*(deriv Real.Gamma (3/4))/Real.Gamma (3/4)

theorem digamma_re_pos {s : ℝ} (hs : 0 < s) :
    (Complex.digamma s).re = deriv Real.Gamma s / Real.Gamma s := by
  have h := (Complex.hasDerivAt_Gamma_of_re_pos (s := (s:ℂ))
    (by simpa using hs)).differentiableAt.hasDerivAt.real_of_complex
  simp only [Complex.Gamma_ofReal,Complex.ofReal_re] at h
  rw [Complex.digamma_def, logDeriv_apply, Complex.Gamma_ofReal, Complex.div_ofReal_re,
    h.deriv]

private theorem complex_not_neg_nat {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (x:ℂ) ≠ -(n:ℂ) := by
  intro hn
  have hh := congrArg Complex.re hn
  simp only [Complex.ofReal_re,Complex.neg_re,Complex.natCast_re] at hh
  linarith only [hh,hx,Nat.cast_nonneg (α := ℝ) n]

private theorem complex_quarter_not_int (n : ℤ) : (1/4:ℂ) ≠ n := by
  intro hn
  have hh := congrArg Complex.re hn
  norm_num at hh
  rcases lt_or_ge n 1 with h|h
  · have h0 : (n:ℝ) ≤ 0 := by exact_mod_cast (show n ≤ 0 by omega)
    linarith
  · have h1 : (1:ℝ) ≤ n := by exact_mod_cast h
    linarith

private theorem cot_quarter :
    Complex.cot (↑Real.pi * (1/4:ℂ)) = 1 := by
  have h : Real.cot (Real.pi/4) = 1 := by
    rw [Real.cot_eq_cos_div_sin,Real.sin_pi_div_four,Real.cos_pi_div_four]
    exact div_self (by positivity)
  rw [show (↑Real.pi:ℂ) * (1/4) = ↑(Real.pi/4) by push_cast; ring,
    ← Complex.ofReal_cot, h,Complex.ofReal_one]

theorem digamma_three_quarters :
    deriv Real.Gamma (3/4) / Real.Gamma (3/4) =
      Real.pi/2 - 3 * Real.log 2 - Real.eulerMascheroniConstant := by
  have hr := Complex.digamma_one_sub complex_quarter_not_int
  rw [cot_quarter, mul_one,show (1:ℂ)-1/4 = 3/4 by norm_num] at hr
  have hq : ∀ n : ℕ, (2:ℂ)*(1/4) ≠ -(n:ℂ) := by
    rw [show (2:ℂ)*(1/4) = ↑((1:ℝ)/2) by push_cast; norm_num]
    exact complex_not_neg_nat (by positivity)
  have hd := Complex.digamma_two_mul hq
  rw [show (2:ℂ)*(1/4) = 1/2 by norm_num,show (1:ℂ)/4+1/2 = 3/4 by norm_num,
    Complex.digamma_one_half] at hd
  have hh : Complex.digamma ((3:ℂ)/4) =
      (↑Real.pi:ℂ)/2 - 3*Complex.log 2 - ↑Real.eulerMascheroniConstant := by
    linear_combination (1/2:ℂ)*hr - hd
  have he : Complex.digamma ↑((3:ℝ)/4) =
      ↑(Real.pi/2 - 3 * Real.log 2 - Real.eulerMascheroniConstant) := by
    push_cast
    rw [Complex.ofReal_log (by positivity)]
    norm_num
    exact hh
  rw [← digamma_re_pos (by norm_num : (0:ℝ) < 3/4),he,Complex.ofReal_re]

theorem digamma_three_halves :
    deriv Real.Gamma (3/2) / Real.Gamma (3/2) =
      2 - 2 * Real.log 2 - Real.eulerMascheroniConstant := by
  have hq : ∀ n : ℕ, (1/2:ℂ) ≠ -(n:ℂ) := by
    rw [show (1/2:ℂ) = ↑((1:ℝ)/2) by push_cast; norm_num]
    exact complex_not_neg_nat (by positivity)
  have hd := Complex.digamma_apply_add_one _ hq
  rw [show (1/2:ℂ)+1 = 3/2 by norm_num, Complex.digamma_one_half] at hd
  have he : Complex.digamma ↑((3:ℝ)/2) =
      ↑(2 - 2 * Real.log 2 - Real.eulerMascheroniConstant) := by
    push_cast
    rw [Complex.ofReal_log (by positivity)]
    norm_num
    rw [hd]
    ring
  rw [← digamma_re_pos (by norm_num : (0:ℝ) < 3/2),he,Complex.ofReal_re]

theorem physicalKappa_eq : physicalKappa = Real.eulerMascheroniConstant - 1 := by
  have hG := Real.Gamma_pos_of_pos (show 0 < (3/2:ℝ) by norm_num)
  have hd : HasDerivAt (fun a : ℝ => ((3-a)/2)) (-1/2) 0 :=
    ((hasDerivAt_id' (0:ℝ)).const_sub 3).div_const 2
  have hn : HasDerivAt (fun a : ℝ => Real.Gamma ((3-a)/2))
      (deriv Real.Gamma (3/2) * (-1/2)) 0 :=
    (Real.hasDerivAt_Gamma_of_pos (by norm_num : (0:ℝ)<3/2)).differentiableAt.hasDerivAt.comp_of_eq
      0 hd (by norm_num)
  have he : HasDerivAt (fun a : ℝ => Real.Gamma (1+a/2))
      (-Real.eulerMascheroniConstant * (1/2)) 0 :=
    Real.hasDerivAt_Gamma_one.comp_of_eq 0
      (((hasDerivAt_id' (0:ℝ)).div_const 2).const_add 1) (by norm_num)
  have hp : HasDerivAt (fun a : ℝ => (2:ℝ)^a) (Real.log 2) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_rpow (show (0:ℝ)<2 by norm_num)
  have h := (hn.div ((hp.mul_const (Real.Gamma (3/2))).mul he)
    (by simp [Real.Gamma_one,hG.ne'])).deriv
  unfold physicalKappa
  refine h.trans ?_
  simp only [Pi.mul_apply,zero_div,add_zero,sub_zero,Real.rpow_zero,one_mul,Real.Gamma_one,mul_one]
  have hg := (div_eq_iff hG.ne').mp digamma_three_halves
  rw [hg]
  field_simp
  ring

theorem kappa_mellin_identity :
    physicalKappa + mellinConst/2 = Real.pi/2 - 1 - 2*Real.log 2 := by
  rw [physicalKappa_eq,mellinConst,mul_div_assoc, digamma_three_quarters]
  ring

end DotSpherical
end
end

section
open MeasureTheory Set

namespace DotSpherical

noncomputable def rowDen (a y : ℝ) : ℝ := a+(1-a)*y
noncomputable def rowW (a y : ℝ) : ℝ := Real.sqrt (y/rowDen a y)
noncomputable def rowPrim (a y : ℝ) : ℝ :=
  (Real.log (1+rowW a y)-Real.log (1-rowW a y))/2-rowW a y

lemma rowDen_pos {a y : ℝ} (ha : 0 < a) (hy : y ∈ Ioo (0:ℝ) 1) :
    0 < rowDen a y := by
  unfold rowDen
  nlinarith [hy.1, mul_pos ha (sub_pos.mpr hy.2)]

lemma rowW_sq {a y : ℝ} (ha : 0 < a) (hy : y ∈ Ioo (0:ℝ) 1) :
    (rowW a y)^2 = y/rowDen a y :=
  Real.sq_sqrt (div_nonneg hy.1.le (rowDen_pos ha hy).le)

lemma rowW_bounds {a y : ℝ} (ha : 0 < a) (hy : y ∈ Ioo (0:ℝ) 1) :
    0 < rowW a y ∧ rowW a y < 1 := by
  have hQ := rowDen_pos ha hy
  have h0 : 0 < rowW a y := Real.sqrt_pos.mpr (div_pos hy.1 hQ)
  have hm : y/rowDen a y < 1 := by
    apply (div_lt_one hQ).2
    unfold rowDen
    nlinarith [mul_pos ha (sub_pos.mpr hy.2)]
  rw [← rowW_sq ha hy] at hm
  exact ⟨h0,by nlinarith [sq_nonneg (rowW a y-1)]⟩

lemma rowW_deriv {a y : ℝ} (ha : 0 < a) (hy : y ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (rowW a) (a/(2*rowW a y*(rowDen a y)^2)) y := by
  have hQ := rowDen_pos ha hy
  have hw := (rowW_bounds ha hy).1
  have hDen : HasDerivAt (rowDen a) (1-a) y := by
    change HasDerivAt (fun x : ℝ => a+(1-a)*x) (1-a) y
    simpa only [mul_one] using (((hasDerivAt_id' y).const_mul (1-a)).const_add a)
  have hd := (hasDerivAt_id' y).div hDen hQ.ne'
  have h := hd.sqrt (div_pos hy.1 hQ).ne'
  convert h using 1
  · rfl
  · change a/(2*rowW a y*(rowDen a y)^2) =
        ((1*rowDen a y-y*(1-a))/(rowDen a y)^2)/(2*rowW a y)
    rw [show 1*rowDen a y-y*(1-a)=a by unfold rowDen; ring]
    rw [div_div]
    congr 1
    ring

theorem rowPrim_deriv {a y : ℝ} (ha : 0 < a) (hy : y ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (rowPrim a) (rowW a y/(2*(1-y)*rowDen a y)) y := by
  let w := rowW a y
  let Q := rowDen a y
  have hQ : 0 < Q := rowDen_pos ha hy
  obtain ⟨hw0,hw1⟩ := rowW_bounds ha hy
  have hw0' : 0 < w := hw0
  have hw1' : w < 1 := hw1
  have hm : 0 < 1-w := sub_pos.mpr hw1'
  have hp : 0 < 1+w := by linarith
  have hxy : 0 < 1-y := sub_pos.mpr hy.2
  have hw2 : w^2*Q = y := (eq_div_iff hQ.ne').1 (rowW_sq ha hy)
  have h1w : (1-w)*(1+w)*Q = a*(1-y) := by
    calc
      _ = Q-w^2*Q := by ring
      _ = a*(1-y) := by rw [hw2]; dsimp [Q,rowDen]; ring
  have hW := rowW_deriv ha hy
  have H := (((((hW.const_add 1).log hp.ne').sub
      ((hW.const_sub 1).log hm.ne')).div_const 2).sub hW)
  convert H using 1
  · rfl
  · change w/(2*(1-y)*Q) =
        ((a/(2*w*Q^2))/(1+w) - (-(a/(2*w*Q^2)))/(1-w))/2-a/(2*w*Q^2)
    have hden : (1-w)*(1+w) ≠ 0 := (mul_pos hm hp).ne'
    calc
      _ = a*w/(2*((1-w)*(1+w))*Q^2) := by
        apply (div_eq_div_iff (by positivity) (by positivity)).2
        linear_combination (2*w*Q)*h1w
      _ = _ := by field_simp [hQ.ne',hw0'.ne',hm.ne',hp.ne',hden]; ring

theorem rowPrim_deflated {a y : ℝ} (ha : 0 < a) (hy : y ∈ Ioo (0:ℝ) 1) :
    rowPrim a y = Real.log (1+rowW a y) +
      (Real.log (rowDen a y) - Real.log a - Real.log (1-y))/2 - rowW a y := by
  let w := rowW a y
  let Q := rowDen a y
  have hQ : 0 < Q := rowDen_pos ha hy
  have hw0 : 0 < w := (rowW_bounds ha hy).1
  have hm : 0 < 1-w := sub_pos.mpr (rowW_bounds ha hy).2
  have hp : 0 < 1+w := by linarith
  have hxy : 0 < 1-y := sub_pos.mpr hy.2
  have hw2 : w^2*Q = y := (eq_div_iff hQ.ne').1 (rowW_sq ha hy)
  have h1w : (1-w)*(1+w)*Q = a*(1-y) := by
    calc
      _ = Q-w^2*Q := by ring
      _ = a*(1-y) := by rw [hw2]; dsimp [Q,rowDen]; ring
  have hlog := congrArg Real.log h1w
  rw [Real.log_mul (mul_pos hm hp).ne' hQ.ne', Real.log_mul hm.ne' hp.ne',
    Real.log_mul ha.ne' hxy.ne'] at hlog
  change (Real.log (1+w)-Real.log (1-w))/2-w = _
  linarith only [hlog]

end DotSpherical
end

section
open MeasureTheory Set Filter
open scoped Topology

namespace DotSpherical

noncomputable def rowReg (a y : ℝ) : ℝ :=
  Real.log (1+rowW a y)+(Real.log (rowDen a y)-Real.log a)/2-rowW a y

noncomputable def rowTerm (a y : ℝ) : ℝ :=
  rowW a y/(2*(1-y)*rowDen a y)

lemma rowDen_pos_closed {a y : ℝ} (ha : 0 < a) (hy : y ∈ Icc (0:ℝ) 1) :
    0 < rowDen a y := by
  rcases lt_or_eq_of_le hy.1 with hy' | hy'
  · unfold rowDen
    nlinarith [hy', mul_nonneg ha.le (sub_nonneg.2 hy.2)]
  · simp [rowDen, ← hy', ha]

theorem rowReg_continuous {a : ℝ} (ha : 0 < a) :
    ContinuousOn (rowReg a) (Icc (0:ℝ) 1) := by
  intro y hy
  have hden : Continuous (rowDen a) := by unfold rowDen; fun_prop
  have hdenp : 0 < rowDen a y := rowDen_pos_closed ha hy
  have hw : ContinuousAt (rowW a) y := by
    unfold rowW
    exact Real.continuous_sqrt.continuousAt.comp
      (continuous_id.continuousAt.div hden.continuousAt hdenp.ne')
  have hp : 1 + rowW a y ≠ 0 := by
    have : 0 ≤ rowW a y := Real.sqrt_nonneg _
    positivity
  have hh := (hw.const_add 1).log hp
  have hd := ((hden.continuousAt.log hdenp.ne').sub_const (Real.log a)).div_const 2
  exact ((hh.add hd).sub hw).continuousWithinAt

theorem rowReg_zero (a : ℝ) : rowReg a 0 = 0 := by simp [rowReg,rowW,rowDen]

theorem rowReg_one (a : ℝ) : rowReg a 1 = Real.log 2-Real.log a/2-1 := by
  have h : rowDen a 1 = 1 := by unfold rowDen; ring
  unfold rowReg rowW
  simp only [h,div_one,Real.sqrt_one,Real.log_one,zero_sub]
  ring

theorem rowReg_diff_deriv {a b y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hy : y ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun z => rowReg a z-rowReg b z) (rowTerm a y-rowTerm b y) y := by
  have H := (rowPrim_deriv ha hy).sub (rowPrim_deriv hb hy)
  apply H.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
  change rowReg a z-rowReg b z = rowPrim a z-rowPrim b z
  rw [rowPrim_deflated ha hz,rowPrim_deflated hb hz]
  unfold rowReg
  ring

/-- The difference of two individually divergent half-rows has a finite,
explicit value as soon as its local integrability is known. -/
theorem row_difference_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hi : IntervalIntegrable (fun y : ℝ => rowTerm a y-rowTerm b y) volume 0 1) :
    (∫ y in (0:ℝ)..1, rowTerm a y-rowTerm b y) =
      (Real.log b-Real.log a)/2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    ((rowReg_continuous ha).sub (rowReg_continuous hb))
    (fun y hy => rowReg_diff_deriv ha hb hy) hi]
  simp only [Pi.sub_apply,rowReg_zero,rowReg_one]
  ring

end DotSpherical
end

section
open MeasureTheory Set

namespace DotSpherical

noncomputable def rowMix (t : ℝ) : ℝ := Real.exp t^2/(1+Real.exp t^2)

lemma rowMix_pos (t : ℝ) : 0 < rowMix t := by unfold rowMix; positivity
lemma rowMix_lt_one (t : ℝ) : rowMix t < 1 := by
  unfold rowMix
  exact (div_lt_one (by positivity)).2 (by linarith)

lemma rim_pos (r : ℝ) (hr : 0 < r) : 0 < rim r := by unfold rim; positivity

theorem rim_plus (t s : ℝ) :
    rim (Real.exp (t+s))/rim (Real.exp t) =
      Real.exp (-s)/rowDen (rowMix t) (Real.exp (-2*s)) := by
  have hr := Real.exp_pos t
  have hs := Real.exp_pos s
  have haux : Real.exp (-2*s) = (Real.exp s ^ 2)⁻¹ := by
    rw [show -2*s = -(((2:ℕ):ℝ)*s) by push_cast; ring, Real.exp_neg, Real.exp_nat_mul]
  rw [haux,Real.exp_add,Real.exp_neg]
  unfold rim rowDen rowMix
  field_simp
  ring_nf
  field_simp [show 1 + Real.exp t ^ 2 * Real.exp s ^ 2 ≠ 0 by positivity]
  ring

theorem rim_minus (t s : ℝ) :
    rim (Real.exp (t-s))/rim (Real.exp t) =
      Real.exp (-s)/rowDen (1-rowMix t) (Real.exp (-2*s)) := by
  have hr := Real.exp_pos t
  have hs := Real.exp_pos s
  have haux : Real.exp (-2*s) = (Real.exp s ^ 2)⁻¹ := by
    rw [show -2*s = -(((2:ℕ):ℝ)*s) by push_cast; ring, Real.exp_neg, Real.exp_nat_mul]
  rw [haux,Real.exp_sub,Real.exp_neg]
  unfold rim rowDen rowMix
  field_simp
  ring_nf
  field_simp [show Real.exp s ^ 2 + Real.exp t ^ 2 ≠ 0 by positivity]

private lemma bubble_ratio (t u : ℝ) :
    bubbleWeight u / bubbleWeight t =
      (Real.sqrt (rim (Real.exp u)/rim (Real.exp t)))^3 := by
  rw [Real.sqrt_div (by exact (rim_pos _ (Real.exp_pos u)).le),div_pow]
  unfold bubbleWeight polarWeight
  rw [mul_div_mul_left _ _ (Real.sqrt_pos.2 (by positivity : (0:ℝ) < 2/Real.pi)).ne']

/-- The two translated halves use the same elementary beta-type primitive.
`a` is one of the complementary values `rowMix t` and `1-rowMix t`. -/
theorem weighted_row_change {t u s a : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hd : |t-u| = s)
    (hR : rim (Real.exp u)/rim (Real.exp t) =
      Real.exp (-s)/rowDen a (Real.exp (-2*s))) :
    cylinderKernel t u * (bubbleWeight u/bubbleWeight t) =
      (2*Real.exp (-2*s)) * rowTerm a (Real.exp (-2*s)) := by
  let y := Real.exp (-2*s)
  let x := Real.exp (-s)
  let q := rowDen a y
  have hy : y ∈ Ioo (0:ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
  have hx : 0 < x := Real.exp_pos _
  have hq : 0 < q := rowDen_pos ha hy
  have hxy : x^2=y := by
    dsimp [x,y]
    rw [← Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  have hK : cylinderKernel t u = (Real.sqrt x)^3/(1-y) := by
    unfold cylinderKernel
    rw [hd]
    dsimp [x,y]
    rw [← Real.exp_half, ← Real.exp_nat_mul]
    push_cast
    congr 2
    ring
  rw [hK,bubble_ratio,hR]
  change (Real.sqrt x)^3/(1-y)*(Real.sqrt (x/q))^3 =
    (2*y)*rowTerm a y
  have he : (Real.sqrt x)*(Real.sqrt (x/q)) = rowW a y := by
    rw [Real.sqrt_div hx.le, ← mul_div_assoc, ← pow_two, Real.sq_sqrt hx.le]
    unfold rowW
    change x / Real.sqrt q = Real.sqrt (y/q)
    rw [Real.sqrt_div hy.1.le, ← hxy, Real.sqrt_sq hx.le]
  have hw : (rowW a y)^2*q=y := (eq_div_iff hq.ne').1 (rowW_sq ha hy)
  calc
    _ = (rowW a y)^3 / (1-y) := by rw [← he,mul_pow]; ring
    _ = _ := by
      unfold rowTerm
      change _ = 2*y*(rowW a y/(2*(1-y)*q))
      have hy1 : 0 < 1-y := sub_pos.2 hy.2
      field_simp [hy1.ne',hq.ne']
      linear_combination (rowW a y)*hw

end DotSpherical
end

section
open MeasureTheory Set

namespace DotSpherical

private lemma plus_image (t : ℝ) :
    (fun s : ℝ => t+s) '' Ioi (0:ℝ) = Ioi t := by
  ext u; constructor
  · rintro ⟨s,hs,rfl⟩
    change t < t+s
    have hs' : 0 < s := hs
    linarith
  · intro hu
    refine ⟨u-t, ?_,by ring⟩
    change 0 < u-t
    exact sub_pos.mpr (show t<u from hu)

private lemma minus_image (t : ℝ) :
    (fun s : ℝ => t-s) '' Ioi (0:ℝ) = Iio t := by
  ext u; constructor
  · rintro ⟨s,hs,rfl⟩
    change t-s < t
    have hs' : 0 < s := hs
    linarith
  · intro hu
    refine ⟨t-u, ?_,by ring⟩
    change 0 < t-u
    exact sub_pos.mpr (show u<t from hu)

lemma halfPlus (t : ℝ) :
    IntegrableOn (fun s : ℝ => groundRow t (t+s)) (Ioi (0:ℝ)) ∧
    (∫ s in Ioi (0:ℝ), groundRow t (t+s)) = (∫ u in Ioi t, groundRow t u) := by
  have hs (s : ℝ) (_ : s ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (fun v : ℝ => t+v) 1 (Ioi 0) s :=
    ((hasDerivAt_id' s).const_add t).hasDerivWithinAt
  have hI : InjOn (fun v : ℝ => t+v) (Ioi 0) := fun _ _ _ _ h => add_left_cancel h
  have h1 := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hs hI (groundRow t)
  have h2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hs hI (groundRow t)
  rw [plus_image] at h1 h2
  simp only [abs_one,one_smul] at h1 h2
  exact ⟨h1.1 (groundRow_int t).integrableOn,h2.symm⟩

lemma halfMinus (t : ℝ) :
    IntegrableOn (fun s : ℝ => groundRow t (t-s)) (Ioi (0:ℝ)) ∧
    (∫ s in Ioi (0:ℝ), groundRow t (t-s)) = (∫ u in Iio t, groundRow t u) := by
  have hs (s : ℝ) (_ : s ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (fun v : ℝ => t-v) (-1) (Ioi 0) s :=
    ((hasDerivAt_id' s).const_sub t).hasDerivWithinAt
  have hI : InjOn (fun v : ℝ => t-v) (Ioi 0) := fun _ _ _ _ h => sub_right_inj.mp h
  have h1 := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hs hI (groundRow t)
  have h2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hs hI (groundRow t)
  rw [minus_image] at h1 h2
  simp only [abs_neg,abs_one,one_smul] at h1 h2
  exact ⟨h1.1 (groundRow_int t).integrableOn,h2.symm⟩

theorem whole_halves (t : ℝ) :
    (∫ u : ℝ, groundRow t u) =
    (∫ s in Ioi (0:ℝ), groundRow t (t+s)) +
    (∫ s in Ioi (0:ℝ), groundRow t (t-s)) := by
  rw [(halfPlus t).2,(halfMinus t).2,← integral_Iic_eq_integral_Iio,← compl_Ioi,
    integral_add_compl measurableSet_Ioi (groundRow_int t)]

private lemma expHalf_image :
    (fun s : ℝ => Real.exp (-2*s)) '' Ioi (0:ℝ) = Ioo (0:ℝ) 1 := by
  ext y; constructor
  · rintro ⟨s,hs,rfl⟩
    exact ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (by linarith [show 0 < s from hs])⟩
  · intro hy
    refine ⟨-(Real.log y)/2, ?_,?_⟩
    · change 0 < -Real.log y/2
      exact div_pos (neg_pos.mpr (Real.log_neg hy.1 hy.2)) (by norm_num)
    · change Real.exp (-2*(-Real.log y/2)) = y
      rw [show -2*(-Real.log y/2)=Real.log y by ring, Real.exp_log hy.1]

theorem expHalf_integrals (g : ℝ → ℝ) :
    ((∫ y in Ioo (0:ℝ) 1, g y) =
      (∫ s in Ioi (0:ℝ), 2*Real.exp (-2*s)*g (Real.exp (-2*s)))) ∧
    (IntegrableOn g (Ioo (0:ℝ) 1) ↔
      IntegrableOn (fun s : ℝ => 2*Real.exp (-2*s)*g (Real.exp (-2*s))) (Ioi (0:ℝ))) := by
  have hanti : StrictAnti (fun s : ℝ => Real.exp (-2*s)) := by
    intro x y hxy
    exact Real.exp_lt_exp.mpr (by linarith)
  have hd (s : ℝ) (_ : s ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (fun s : ℝ => Real.exp (-2*s))
        (-2*Real.exp (-2*s)) (Ioi (0:ℝ)) s := by
    have h := ((hasDerivAt_id' s).const_mul (-2)).exp
    convert h.hasDerivWithinAt using 1
    simp [mul_comm]
  have h1 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hanti.injective.injOn g
  have h2 := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hanti.injective.injOn g
  rw [expHalf_image] at h1 h2
  simp only [abs_mul,abs_neg,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),
    abs_of_pos (Real.exp_pos _), smul_eq_mul] at h1 h2
  exact ⟨h1,h2⟩

end DotSpherical
end

section
open MeasureTheory Set Filter

namespace DotSpherical

private lemma rowMix_zero : rowMix 0 = 1/2 := by norm_num [rowMix]

private theorem half_difference {F G : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hF : IntegrableOn F (Ioi (0:ℝ))) (hG : IntegrableOn G (Ioi (0:ℝ)))
    (hpt : ∀ s : ℝ, 0 < s → F s-G s =
      2*Real.exp (-2*s)*(rowTerm (1/2) (Real.exp (-2*s))-rowTerm a (Real.exp (-2*s)))) :
    (∫ s in Ioi (0:ℝ), F s) - (∫ s in Ioi (0:ℝ), G s) = (Real.log a-Real.log (1/2))/2 := by
  let g : ℝ → ℝ := fun y => rowTerm (1/2) y-rowTerm a y
  have hb (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) : F s-G s =
      2*Real.exp (-2*s)*g (Real.exp (-2*s)) := hpt s hs
  have hex := expHalf_integrals g
  have hg := hex.2.2 ((hF.sub hG).congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using hb s hs))
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0:ℝ) ≤ 1)).2 hg
  have hf := row_difference_integral (by norm_num : (0:ℝ) < 1/2) ha hi
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),integral_Ioc_eq_integral_Ioo] at hf
  rw [← integral_sub hF hG]
  calc
    _ = (∫ s in Ioi (0:ℝ), 2*Real.exp (-2*s)*g (Real.exp (-2*s))) :=
      setIntegral_congr_fun measurableSet_Ioi hb
    _ = (∫ y in Ioo (0:ℝ) 1, g y) := hex.1.symm
    _ = _ := hf

private lemma ground_plus_pt (t s : ℝ) (hs : 0 < s) :
    groundRow t (t+s)-groundRow 0 s =
      2*Real.exp (-2*s)*(rowTerm (1/2) (Real.exp (-2*s))-rowTerm (rowMix t) (Real.exp (-2*s))) := by
  let y := Real.exp (-2*s)
  have hA : |t-(t+s)|=s := by rw [show t-(t+s)=-s by ring,abs_neg,abs_of_pos hs]
  have h0 := weighted_row_change hs (rowMix_pos 0)
    (show |(0:ℝ)-(0+s)|=s by simpa using (abs_of_pos hs)) (rim_plus 0 s)
  rw [zero_add,rowMix_zero] at h0
  have h1 := weighted_row_change hs (rowMix_pos t) hA (rim_plus t s)
  have he : cylinderKernel t (t+s) = cylinderKernel 0 s := by
    unfold cylinderKernel
    rw [hA,zero_sub,abs_neg,abs_of_pos hs]
  unfold groundRow
  simp only [mul_sub,mul_one]
  rw [h1,h0,he]
  ring

private lemma ground_minus_pt (t s : ℝ) (hs : 0 < s) :
    groundRow t (t-s)-groundRow 0 (-s) =
      2*Real.exp (-2*s)*(rowTerm (1/2) (Real.exp (-2*s))-rowTerm (1-rowMix t) (Real.exp (-2*s))) := by
  let y := Real.exp (-2*s)
  have hA : |t-(t-s)|=s := by rw [show t-(t-s)=s by ring,abs_of_pos hs]
  have h0 := weighted_row_change hs (sub_pos.mpr (rowMix_lt_one 0))
    (show |(0:ℝ)-(0-s)|=s by simpa using (abs_of_pos hs)) (rim_minus 0 s)
  rw [zero_sub,rowMix_zero,show (1:ℝ)-1/2=1/2 by norm_num] at h0
  have h1 := weighted_row_change hs (sub_pos.mpr (rowMix_lt_one t)) hA (rim_minus t s)
  have he : cylinderKernel t (t-s) = cylinderKernel 0 (-s) := by
    unfold cylinderKernel
    rw [hA,zero_sub,neg_neg,abs_of_pos hs]
  unfold groundRow
  simp only [mul_sub,mul_one]
  rw [h1,h0,he]
  ring

private lemma rim_log_mix (t : ℝ) :
    Real.log (rim (Real.exp t)) =
      (Real.log (rowMix t)+Real.log (1-rowMix t)-2*Real.log (1/2))/2 := by
  have he : rim (Real.exp t)^2=4*rowMix t*(1-rowMix t) := by
    unfold rim rowMix
    field_simp
    ring
  have h := congrArg Real.log he
  rw [Real.log_pow, Real.log_mul (mul_ne_zero (by norm_num) (rowMix_pos t).ne') (sub_pos.mpr (rowMix_lt_one t)).ne',
    Real.log_mul (by norm_num) (rowMix_pos t).ne',show (4:ℝ)=2^2 by norm_num,
    Real.log_pow] at h
  rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0),Real.log_one]
  push_cast at h
  linarith only [h]

/-- Exact variation of the full ground-state row, without an unnamed
digamma constant or a principal-value integral. -/
theorem ground_row_variation (t : ℝ) :
    (∫ u : ℝ, groundRow t u) = (∫ u : ℝ, groundRow 0 u) + Real.log (rim (Real.exp t)) := by
  have hp0 : IntegrableOn (fun s : ℝ => groundRow 0 s) (Ioi (0:ℝ)) := by
    simpa only [zero_add] using (halfPlus 0).1
  have hm0 : IntegrableOn (fun s : ℝ => groundRow 0 (-s)) (Ioi (0:ℝ)) := by
    simpa only [zero_sub] using (halfMinus 0).1
  have hp := half_difference (rowMix_pos t) (halfPlus t).1 hp0 (ground_plus_pt t)
  have hm := half_difference (sub_pos.mpr (rowMix_lt_one t)) (halfMinus t).1 hm0 (ground_minus_pt t)
  rw [whole_halves t,whole_halves 0,rim_log_mix]
  simp only [zero_add,zero_sub]
  linarith only [hp,hm]

end DotSpherical
end

section
open MeasureTheory Set Filter
open scoped Topology

namespace DotSpherical

noncomputable def centerPrim (v : ℝ) : ℝ :=
  Real.log (1+v) - Real.log (1-v) - 2*Real.arctan v

noncomputable def centerReg (v : ℝ) : ℝ :=
  2*Real.log (1+v) + Real.log (1+v^2) - 2*Real.arctan v

noncomputable def centerTerm (v : ℝ) : ℝ :=
  4*v^2/(1-v^4) - 8*v^3 * rowTerm (1/2) (v^4)

private lemma fourth_mem {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    v^4 ∈ Ioo (0:ℝ) 1 := by
  refine ⟨pow_pos hv.1 4,?_⟩
  simpa using (pow_lt_pow_left₀ hv.2 hv.1.le (by decide : (4:ℕ) ≠ 0))

private lemma centerPrim_deriv {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    HasDerivAt centerPrim (4*v^2/(1-v^4)) v := by
  have hp : 0 < 1+v := by linarith [hv.1]
  have hm : 0 < 1-v := sub_pos.mpr hv.2
  have h := ((((hasDerivAt_id' v).const_add 1).log hp.ne').sub
    (((hasDerivAt_id' v).const_sub 1).log hm.ne')).sub ((Real.hasDerivAt_arctan v).const_mul 2)
  convert h using 1
  · rfl
  · change 4*v^2/(1-v^4) = 1/(1+v)-(-1)/(1-v)-2*(1/(1+v^2))
    have hN : 1-v^4 ≠ 0 := (sub_pos.mpr (fourth_mem hv).2).ne'
    field_simp [hN,hp.ne',hm.ne']
    ring

private lemma centerReg_eq {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    centerReg v = centerPrim v + Real.log (1-v^4) := by
  have hp : 0 < 1+v := by linarith [hv.1]
  have hm : 0 < 1-v := sub_pos.mpr hv.2
  have hq : 0 < 1+v^2 := by positivity
  rw [show 1-v^4=(1-v)*(1+v)*(1+v^2) by ring,
    Real.log_mul (mul_pos hm hp).ne' hq.ne', Real.log_mul hm.ne' hp.ne']
  unfold centerReg centerPrim
  ring

theorem center_term_interval (hi : IntervalIntegrable centerTerm volume 0 1) :
    (∫ v in (0:ℝ)..1, centerTerm v) = 2-Real.pi/2 := by
  let F := fun v : ℝ => centerReg v-2*rowReg (1/2) (v^4)
  have hder (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) :
      HasDerivAt F (centerTerm v) v := by
    have hh := ((rowPrim_deriv (by norm_num : (0:ℝ)<1/2) (fourth_mem hv)).comp v
      (hasDerivAt_pow 4 v)).const_mul 2
    have hD : HasDerivAt (fun v : ℝ => centerPrim v-2*rowPrim (1/2) (v^4)) (centerTerm v) v := by
      convert (centerPrim_deriv hv).sub hh using 1
      · rfl
      · unfold centerTerm rowTerm
        norm_num
        ring
    apply hD.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hv.1 hv.2] with y hy
    change centerReg y-2*rowReg (1/2) (y^4) = centerPrim y-2*rowPrim (1/2) (y^4)
    rw [centerReg_eq hy, rowPrim_deflated (by norm_num) (fourth_mem hy)]
    unfold rowReg
    ring
  have hc : ContinuousOn F (Icc (0:ℝ) 1) := by
    have hn : ContinuousOn centerReg (Icc (0:ℝ) 1) := by
      intro v hv
      have hp : (1+v) ≠ 0 := (show 0 < 1+v by linarith [hv.1]).ne'
      have hq : (1+v^2) ≠ 0 := by positivity
      have h1 : ContinuousAt (fun y : ℝ => 1+y) v := by fun_prop
      have h2 : ContinuousAt (fun y : ℝ => 1+y^2) v := by fun_prop
      have h3 : ContinuousAt Real.arctan v := by fun_prop
      exact ((((h1.log hp).const_mul 2).add (h2.log hq)).sub (h3.const_mul 2)).continuousWithinAt
    have hc' : MapsTo (fun v : ℝ => v^4) (Icc (0:ℝ) 1) (Icc (0:ℝ) 1) := by
      intro v hv
      exact ⟨pow_nonneg hv.1 _,pow_le_one₀ hv.1 hv.2⟩
    have hw := (rowReg_continuous (by norm_num : (0:ℝ)<1/2)).comp
      (show ContinuousOn (fun v : ℝ => v^4) (Icc (0:ℝ) 1) by fun_prop) hc'
    exact hn.sub (hw.const_mul 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hder hi]
  unfold F centerReg
  rw [show (1:ℝ)^4=1 by norm_num,show (0:ℝ)^4=0 by norm_num,rowReg_one,rowReg_zero,
    Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0),
    Real.arctan_one, Real.arctan_zero]
  norm_num only [one_pow, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, add_zero, zero_mul, sub_zero, zero_sub, Real.log_one]
  ring

end DotSpherical
end

section
open MeasureTheory Set Filter

namespace DotSpherical

private lemma expQuarter_image :
    (fun s : ℝ => Real.exp (-s/2)) '' Ioi (0:ℝ) = Ioo (0:ℝ) 1 := by
  ext y; constructor
  · rintro ⟨s,hs,rfl⟩
    exact ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (by linarith [show 0 < s from hs])⟩
  · intro hy
    refine ⟨-2*Real.log y, ?_,?_⟩
    · change 0 < -2*Real.log y
      linarith [Real.log_neg hy.1 hy.2]
    · change Real.exp (-(-2*Real.log y)/2) = y
      rw [show -(-2*Real.log y)/2=Real.log y by ring,Real.exp_log hy.1]

private theorem expQuarter_integrals (g : ℝ → ℝ) :
    ((∫ y in Ioo (0:ℝ) 1, g y) =
       (∫ s in Ioi (0:ℝ), (Real.exp (-s/2)/2)*g (Real.exp (-s/2)))) ∧
    (IntegrableOn g (Ioo (0:ℝ) 1) ↔
      IntegrableOn (fun s : ℝ => (Real.exp (-s/2)/2)*g (Real.exp (-s/2))) (Ioi (0:ℝ))) := by
  let f : ℝ → ℝ := fun s=> Real.exp (-s/2)
  have hanti : StrictAnti f := by
    intro x y hxy
    exact Real.exp_lt_exp.mpr (by linarith)
  have hd (s : ℝ) (_ : s ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt f (-(f s/2)) (Ioi (0:ℝ)) s := by
    have h := (((hasDerivAt_id' s).neg).div_const 2).exp
    convert h.hasDerivWithinAt using 1
    change -(Real.exp (-s/2)/2) = Real.exp (-s/2)*(-1/2)
    ring
  have h1 := integral_image_eq_integral_abs_deriv_smul (f := f) measurableSet_Ioi hd hanti.injective.injOn g
  have h2 := integrableOn_image_iff_integrableOn_abs_deriv_smul (f := f) measurableSet_Ioi hd hanti.injective.injOn g
  have he : f '' Ioi (0:ℝ) = Ioo (0:ℝ) 1 := expQuarter_image
  rw [he] at h1 h2
  have hp (s : ℝ) : 0 < f s/2 := by dsimp [f]; positivity
  simpa only [abs_neg,abs_of_pos (hp _), smul_eq_mul,f] using And.intro h1 h2

private theorem ground_zero_even (s : ℝ) :
    groundRow 0 (-s) = groundRow 0 s := by
  have hz : rim (Real.exp (-s)) = rim (Real.exp s) := by
    rw [Real.exp_neg]
    unfold rim
    field_simp [(Real.exp_pos s).ne']
    ring
  unfold groundRow cylinderKernel bubbleWeight polarWeight
  simp only [zero_sub,neg_neg,abs_neg,hz]

private theorem center_point (s : ℝ) (hs : 0 < s) :
    (Real.exp (-s/2)/2)*centerTerm (Real.exp (-s/2)) = 2*groundRow 0 s := by
  let v := Real.exp (-s/2)
  have hy : Real.exp (-2*s) = v^4 := by
    dsimp [v]
    rw [← Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  have h3 : Real.exp (-(3/2:ℝ)*s) = v^3 := by
    dsimp [v]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hC : cylinderKernel 0 s = v^3/(1-v^4) := by
    unfold cylinderKernel
    rw [zero_sub,abs_neg,abs_of_pos hs,hy,h3]
  have hw := weighted_row_change hs (rowMix_pos 0)
    (show |(0:ℝ)-(0+s)|=s by simpa using (abs_of_pos hs)) (rim_plus 0 s)
  have hM : rowMix 0=1/2 := by norm_num [rowMix]
  rw [zero_add,hM,hy] at hw
  unfold groundRow
  rw [mul_sub,mul_one,hw,hC]
  change v/2*centerTerm v = _
  unfold centerTerm
  ring

/-- Explicit center value for the full normalized Mellin row. -/
theorem ground_row_center :
    (∫ u : ℝ, groundRow 0 u) = 2-Real.pi/2 := by
  let t := centerTerm
  have h0 : IntegrableOn (groundRow 0) (Ioi (0:ℝ)) := (groundRow_int 0).integrableOn
  have heq : (fun s => 2 * groundRow 0 s) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun s => Real.exp (-s/2)/2 * t (Real.exp (-s/2))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using (center_point s hs).symm
  have hi := (expQuarter_integrals t).2.2 ((h0.const_mul 2).congr heq)
  have hI := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hi
  have hc := center_term_interval hI
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at hc
  rw [whole_halves 0]
  simp only [zero_add,zero_sub,ground_zero_even]
  rw [← two_mul,← integral_const_mul,integral_congr_ae heq,← (expQuarter_integrals t).1]
  exact hc

end DotSpherical
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace DotSpherical
open TF082 TF086compact

/-- A purely radial endpoint input. The optimizers need not yet be normalised in
the classification conclusion. This proposition is not assumed by any proof
of the trial itself. -/
def RadialSharp : Prop := ∀ f : X → ℝ, valid f → decreasing f →
    J physicalKappa f ≤ J physicalKappa trialBubble ∧
    (J physicalKappa f = J physicalKappa trialBubble →
      ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ᵐ x ∂volume, f x = bubbleProfile C R ‖x‖)

theorem unique_dilation {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    (hm : TF082.A (dilation a L unitBubble) = 1)
    (he : Ent (dilation a L unitBubble) = 0) : a = trialAmp ∧ L = trialScale := by
  rw [A_dil hL,unitBubble_mass,mul_one] at hm
  rw [(moment_formulas unitBubble_mem unitBubble_moment hL ha).1,hm,unitBubble_mass,
    one_mul,mul_one] at he
  have ha' : a = trialAmp := by
    rw [trialAmp,show - Ent unitBubble = Real.log a by linarith only [he],Real.exp_log ha]
  have hh : a^2 = L^3 := (div_eq_one_iff_eq (by positivity : L^3 ≠ 0)).mp hm
  have hh' := congrArg Real.log hh
  rw [Real.log_pow,Real.log_pow] at hh'
  push_cast at hh'
  have hL' : L = trialScale := by
    rw [trialScale,show -2*Ent unitBubble/3 = Real.log L by linarith only [he,hh'],
      Real.exp_log hL]
  exact ⟨ha',hL'⟩

theorem unique_bubble {f : X → ℝ} {C R : ℝ} (hf : valid f)
    (hC : 0 < C) (hR : 0 < R) (he : ∀ᵐ x ∂volume, f x = bubbleProfile C R ‖x‖) :
    f =ᵐ[volume] trialBubble := by
  let L := R⁻¹
  let a := C * L^3 / (2 / Real.pi)
  have hL : 0 < L := inv_pos.mpr hR
  have ha : 0 < a := by unfold a; positivity
  have hC' : a * (2/Real.pi) / L ^ 3 = C := by unfold a; field_simp
  have hd : f =ᵐ[volume] dilation a L unitBubble := by
    filter_upwards [he] with x hx
    rw [hx,dilated_bubble_profile hL,hC',show L⁻¹ = R by simp [L]]
  have hm : TF082.A (dilation a L unitBubble) = TF082.A f :=
    integral_congr_ae (hd.symm.mono fun x hx => by simp only [hx])
  have hn : Ent (dilation a L unitBubble) = Ent f :=
    integral_congr_ae (hd.symm.mono fun x hx => by simp only [hx])
  obtain ⟨ha',hL'⟩ := unique_dilation ha hL (hm.trans hf.2.2.2.2.1)
    (hn.trans hf.2.2.2.2.2.1)
  rw [ha',hL'] at hd
  exact hd

theorem trialBubble_mellin :
    MemLp (ampl trialProfile) 2 volume ∧
    MemLp (fun t => ampl trialProfile t * logs trialProfile t) 2 volume ∧
    (∫ t, ampl trialProfile t ^ 2) = 1 ∧
    (∫ t, ampl trialProfile t ^ 2 * logs trialProfile t) = 0 ∧
    (∫ t, (ampl trialProfile t * logs trialProfile t)^2) = M trialBubble := by
  have h := trialBubble_admissible
  rw [← TF086transfer.M_eq]
  exact transport_moments (.of_forall trialBubble_profile) (bubbleProfile_anti trialC_pos trialR_pos)
    h.1.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem trialBubble_exp :
    ∀ t, ampl trialProfile t =
      Real.exp (Real.log (Real.sqrt σ) + 3/2*t + logs trialProfile t) :=
  (transport_log (show 0 < σ by unfold σ; positivity) (fr := trialProfile)
    (fun _ _ => bubbleProfile_pos trialC_pos trialR_pos _)
    (bubbleProfile_anti trialC_pos trialR_pos)).1

theorem trialBubble_centered (t : ℝ) :
    ampl trialProfile (t+Real.log trialR) = bubbleWeight t := by
  refine bubble_centered (c := Real.log (Real.sqrt σ)) trialC_pos trialR_pos ?_
    trialBubble_mellin.2.2.1 t
  rw [← logs_bubbleProfile]
  exact trialBubble_exp

theorem trialBubble_defect :
    groundDefect (Real.log (Real.sqrt σ)) mellinConst (J physicalKappa trialBubble) = 0 := by
  have hp := Real.pi_pos
  rw [groundDefect,ground_row_center, trialBubble_value, σ, Real.log_sqrt (by positivity),
    Real.log_mul (by norm_num : (4:ℝ) ≠ 0) hp.ne',Real.log_div (by norm_num) hp.ne',
    show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
  push_cast
  linarith only [kappa_mellin_identity]

theorem trialBubble_exact :
    trialValue mellinConst (ampl trialProfile) = J physicalKappa trialBubble := by
  obtain ⟨ha,haL,hm,he,-⟩ := trialBubble_mellin
  have hh := (defect_identity mellinConst (J physicalKappa trialBubble)
    ha haL trialBubble_exp trialBubble_centered hm he (.of_forall ground_row_variation)).2
  rw [trialBubble_defect] at hh
  unfold trialValue
  linarith only [hh]

end DotSpherical
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace DotSpherical
open TF082 TF086compact

def physicalValue (τ : ℝ) (f : X → ℝ) :=
  TF086transfer.J physicalKappa f - τ * TF086transfer.M f / 2

def unitNull (V a ℓ h : ℝ → ℝ) : Prop :=
  MemLp h 2 volume ∧ (∫ t, h t ^ 2) = 1 ∧ Integrable (E h) ν ∧
  Integrable (fun t => V t * h t ^ 2) volume ∧
  ((∫ z, E h z ∂ν) + (∫ t, V t * h t ^ 2) = 0) ∧
  ((∫ t, a t * h t) = 0) ∧ ((∫ t, a t * (2*ℓ t+1) * h t) = 0)

def physicalCounter (τ : ℝ) : Prop :=
  ∃ (f : X → ℝ) (r h : ℝ → ℝ), TF086transfer.admissible f ∧
    (∀ g, TF086transfer.admissible g → physicalValue τ g ≤ physicalValue τ f) ∧
    (∀ᵐ x ∂volume, f x = r ‖x‖) ∧ AntitoneOn r (Ioi 0) ∧
    unitNull (pot mellinConst (physicalValue τ f) τ (logs r)) (ampl r) (logs r) h

theorem physicalValue_eq {f : X → ℝ} (hf : TF086transfer.admissible f) (τ : ℝ) :
    physicalValue τ f = J physicalKappa f - τ * M f / 2 := by
  rw [physicalValue, TF086transfer.J_eq hf.1, TF086transfer.M_eq]

theorem no_physical_countersequence (hs : RadialSharp) {τ : ℕ → ℝ}
    (hτ : ∀ n, 0 < τ n ∧ τ n ≤ 1) (ht : Tendsto τ atTop (𝓝 0))
    (hc : ∀ n, physicalCounter (τ n)) : False := by
  unfold physicalCounter at hc
  choose f r h hf hm hr hd hu using hc
  have hv (n : ℕ) := (TF086transfer.adm_iff _).mp (hf n)
  have hdec (n : ℕ) : decreasing (f n) := ⟨r n,hd n,hr n⟩
  have hb (n : ℕ) : J physicalKappa trialBubble - τ n * M trialBubble / 2 ≤
      J physicalKappa (f n) - τ n * M (f n) / 2 := by
    rw [← physicalValue_eq trialBubble_admissible,← physicalValue_eq (hf n)]
    exact hm n _ trialBubble_admissible
  obtain ⟨j,g,hj,hg,hdg,hJ,hl⟩ := sharp_subsequence hτ ht hv hdec
    (fun v hv' hvd => (hs v hv' hvd).1) hb
  obtain ⟨C,R,hC,hR,hg'⟩ := (hs g hg hdg).2 hJ
  have hge : ∀ᵐ x ∂volume, g x = trialProfile ‖x‖ := by
    filter_upwards [unique_bubble hg hC hR hg'] with x hx
    exact hx.trans (trialBubble_profile x)
  have hlog := radial_log_pass (fun n => hr (j n)) hge
    (fun _ _ => bubbleProfile_pos trialC_pos trialR_pos _) hl
  have hmom (n : ℕ) := transport_moments (hr n) (hd n) (hf n).1.1 (hf n).2.2.1
    (hf n).2.2.2.1 (hf n).2.2.2.2
  have hpos (n : ℕ) := TF086transfer.profile_pos (κ := physicalKappa) (hτ n).1.le (hf n)
    (hm n) (hr n) (hd n)
  have hexp (n : ℕ) := transport_log (show 0 < σ by unfold σ; positivity) (hpos n) (hd n)
  obtain ⟨ha,haL,han,hen,hM⟩ := trialBubble_mellin
  refine no_mellin_sequence (A := fun n => ampl (r (j n))) (L := fun n => logs (r (j n)))
    (H := fun n => h (j n)) (F := fun n => physicalValue (τ (j n)) (f (j n)))
    (J := fun n => TF082.J physicalKappa (f (j n))) (fun n => hτ (j n))
    (ht.comp hj.tendsto_atTop) (fun n => (hmom (j n)).1) (fun n => (hmom (j n)).2.1)
    ha haL (fun n => (hexp (j n)).1) trialBubble_exp (fun n => (hexp (j n)).2) hlog
    (fun n => (hmom (j n)).2.2.1) (fun n => (hmom (j n)).2.2.2.1) han hen ?_
    (fun n => (hs _ (hv (j n)) (hdec (j n))).1) ?_
    (fun n => (hu (j n)).1) (fun n => (hu (j n)).2.1)
    (fun n => (hu (j n)).2.2.1) (fun n => (hu (j n)).2.2.2.1)
    (fun n => (hu (j n)).2.2.2.2.1) (fun n => (hu (j n)).2.2.2.2.2.1)
    (fun n => (hu (j n)).2.2.2.2.2.2) trialBubble_centered
    (.of_forall ground_row_variation) trialBubble_exact.le
  · intro n
    rw [physicalValue_eq (hf _),(hmom (j n)).2.2.2.2]
    exact congrArg (fun v => J physicalKappa (f (j n)) - τ (j n) * v / 2)
      (TF086transfer.M_eq _).symm
  · intro n
    rw [physicalValue_eq (hf _),hM]
    exact hb (j n)

theorem no_small_physical_counter (hs : RadialSharp) :
    ∃ β : ℝ, 0 < β ∧ ∀ τ : ℝ, 0 < τ → τ < β → ¬ physicalCounter τ := by
  by_contra! h
  choose τ hτ0 hτb hc using fun n : ℕ => h (1/((n:ℝ)+1)) (by positivity)
  have hτ (n : ℕ) : 0 < τ n ∧ τ n ≤ 1 :=
    ⟨hτ0 n,(hτb n).le.trans (div_le_self zero_le_one (by simp))⟩
  have ht : Tendsto τ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hτ0 n).le) (fun n => (hτb n).le)
  exact no_physical_countersequence hs hτ ht hc

end DotSpherical
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace DotSpherical
open TF082 TF086compact

theorem normalized_null {a ℓ h V : ℝ → ℝ} (hh : MemLp h 2 volume)
    (hi : Integrable (E h) ν) (hm : Measurable V)
    (hv : Integrable (fun t => |V t| * h t^2) volume)
    (he : (∫ z, E h z ∂ν) + (∫ t, V t * h t^2) = 0)
    (h0 : (∫ t, a t * h t) = 0) (h1 : (∫ t, a t * (2*ℓ t+1) * h t) = 0)
    (hne : ¬ h =ᵐ[volume] fun _ => 0) : ∃ k, unitNull V a ℓ k := by
  let B := ∫ t, h t^2
  have hB : 0 < B := by
    apply lt_of_le_of_ne (integral_nonneg fun t => sq_nonneg _)
    intro hB'
    have hh' := (integral_eq_zero_iff_of_nonneg (f := fun t => h t^2)
      (fun _ => sq_nonneg _) hh.integrable_sq).mp hB'.symm
    exact hne (hh'.mono fun t ht => sq_eq_zero_iff.mp ht)
  let c := (Real.sqrt B)⁻¹
  have hnorm : c^2 * B = 1 := by
    rw [show c = (Real.sqrt B)⁻¹ by rfl,inv_pow,Real.sq_sqrt hB.le,inv_mul_cancel₀ hB.ne']
  have hv' : Integrable (fun t => V t * h t^2) volume := by
    apply (integrable_norm_iff (hm.aestronglyMeasurable.mul hh.integrable_sq.aestronglyMeasurable)).mp
    simpa only [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_pow,sq_abs] using hv
  let k := fun t => c * h t
  have hK : E k = fun z => c^2 * E h z := by
    funext z
    unfold E k
    ring
  have hV (t : ℝ) : V t * k t^2 = c^2 * (V t * h t^2) := by unfold k; ring
  refine ⟨k,hh.const_mul _,?_,?_,?_,?_,?_,?_⟩
  · simp only [k,mul_pow,integral_const_mul]
    exact hnorm
  · rw [hK]
    exact hi.const_mul _
  · simp only [hV]
    exact hv'.const_mul _
  · simp only [hV,hK,integral_const_mul,← mul_add,he,mul_zero]
  · simp only [k,mul_left_comm (a _) c,integral_const_mul,h0,mul_zero]
  · simp only [k,mul_left_comm (a _ * _) c,integral_const_mul,h1,mul_zero]


end DotSpherical
end
end

end Tf086LocalProof
