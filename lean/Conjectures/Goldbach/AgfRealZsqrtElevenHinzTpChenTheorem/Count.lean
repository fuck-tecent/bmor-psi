import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part006
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Transfer
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.ZS3Lattice

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Count.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
namespace Zsqrt3Chen.HinzMitsuiUnweightedSector

open HinzVaughan HinzDivisorMoment ZS3Mitsui
open scoped Classical BigOperators

private noncomputable instance : IsDomain GI :=
  QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square

theorem normI_prin_toOrder (z : ZS3) :
    normI (prin (toOrder z)) = (qnorm z : ℝ) := by
  rw [normI,prin,GoldenModulus.golden_quotient_card,norm_toOrder,qnorm]

theorem prin_toOrder_injOn (X : ℕ) :
    Set.InjOn (fun z => prin (toOrder z)) (qRepBall X) := by
  intro a ha b hb h
  have he : Associated (toOrder a) (toOrder b) :=
    Ideal.span_singleton_eq_span_singleton.mp h
  have h' : Associated a b := by
    simpa only [RingEquiv.symm_apply_apply] using Associated.map toOrder.symm he
  have hrep := toRep_eq_iff_associated.mpr h'
  rwa [toRep_eq_of_isRep (mem_qRepBall.mp ha).1,
    toRep_eq_of_isRep (mem_qRepBall.mp hb).1] at hrep

theorem bounded_eq_image {t : ℝ} (ht : 0 ≤ t) :
    bounded t = (qRepBall ⌊t⌋₊).image (fun z => prin (toOrder z)) := by
  let : IsPrincipalIdealRing GI := HinzBridge.golden_principal_ideals
  ext I
  rw [mem_bounded ht,Finset.mem_image]
  constructor
  · rintro ⟨hi,hN⟩
    obtain ⟨a,ha⟩ := (inferInstance : I.IsPrincipal).principal
    change I = prin a at ha
    have ha0 : a ≠ 0 := by
      intro h
      exact hi (ha.trans (Ideal.span_singleton_eq_bot.mpr h))
    let z := toOrder.symm a
    have hz : z ≠ 0 := by
      intro h
      have hh := congrArg toOrder h
      exact ha0 (by simpa [z] using hh)
    have hp : prin (toOrder (toRep z)) = I := by
      rw [ha]
      apply Ideal.span_singleton_eq_span_singleton.mpr
      simpa only [z,RingEquiv.apply_symm_apply] using
        Associated.map toOrder (toRep_associated z)
    refine ⟨toRep z,mem_qRepBall.mpr ⟨toRep_isRep hz,(Nat.le_floor_iff ht).mpr ?_⟩,hp⟩
    rwa [←normI_prin_toOrder,hp]
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨hr,hN⟩ := mem_qRepBall.mp hz
    rw [normI_prin_toOrder]
    refine ⟨prin_ne ?_, (Nat.le_floor_iff ht).mp hN⟩
    intro h
    exact hr.ne_zero (toOrder.injective (h.trans (map_zero toOrder).symm))

theorem bounded_card_eq {t : ℝ} (ht : 0 ≤ t) :
    (bounded t).card = (qRepBall ⌊t⌋₊).card := by
  rw [bounded_eq_image ht,Finset.card_image_of_injOn (prin_toOrder_injOn _)]

theorem sum_bounded_eq {t : ℝ} (ht : 0 ≤ t) {A : Type*} [AddCommMonoid A]
    (f : Ideal GI → A) :
    (∑ I ∈ bounded t, f I) = ∑ z ∈ qRepBall ⌊t⌋₊, f (prin (toOrder z)) := by
  rw [bounded_eq_image ht,Finset.sum_image (prin_toOrder_injOn _)]

theorem idealDensity_eq {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r) :
    idealDensity r s = Real.log etaR / Real.sqrt 11 := by
  have hh : (r-3)^2 = 11 := by linear_combination r*htr - hnm
  have he : r-3 = Real.sqrt 11 := by
    rw [←hh,Real.sqrt_sq (sub_nonneg.mpr hr1.le)]
  have h1 : 1+3*r = etaR := by unfold etaR; linarith
  have h2 : r-s = 2*Real.sqrt 11 := by linarith
  rw [idealDensity,h1,h2,Real.log_pow]
  push_cast
  field_simp [sqrt3_pos.ne'] <;> ring

theorem ideal_count_error {r s t : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hr1 : 3<r) (ht : 1≤t) :
    |((bounded t).card:ℝ)-idealDensity r s*t| ≤ 102*Real.sqrt t := by
  have ht0 := zero_le_one.trans ht
  rw [bounded_card_eq ht0,idealDensity_eq htr hnm hr1]
  have h := card_qRepBall_approx ⌊t⌋₊
  have hfl := Nat.floor_le ht0
  have hlo := Nat.lt_floor_add_one t
  have hs := Real.sqrt_le_sqrt hfl
  have hs1 : 1 ≤ Real.sqrt t := by simpa using Real.sqrt_le_sqrt ht
  have hc : 0 ≤ Real.log etaR / Real.sqrt 11 :=
    div_nonneg log_etaR_pos.le sqrt3_pos.le
  have hc' : Real.log etaR / Real.sqrt 11 ≤ 2 := by
    rw [div_le_iff₀ sqrt3_pos]
    linarith only [sqrt3_gt,log_etaR_lt_three]
  have h1 := mul_le_mul_of_nonneg_left hfl hc
  have h2 := mul_le_mul_of_nonneg_left hlo.le hc
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,hs,hs1,hc',h1,h2]

end Zsqrt3Chen.HinzMitsuiUnweightedSector

namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzMitsuiNormGrouping HinzMitsuiUnweightedSector
open MeasureTheory
open scoped Classical BigOperators Interval

set_option maxHeartbeats 900000 in
noncomputable def idealCountCoeff (n : ℕ) : ℝ := (normFiber n).card
set_option maxHeartbeats 900000 in
noncomputable def idealHarmonic (x : ℝ) : ℝ := ∑ I∈bounded x,(normI I)⁻¹

set_option maxHeartbeats 900000 in
private theorem zero_count_coeff : idealCountCoeff 0=0 := by
  have h : normFiber 0=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    exact (mem_normFiber.mp hq).1 (Ideal.absNorm_eq_zero_iff.mp (mem_normFiber.mp hq).2)
  simp [idealCountCoeff,h]

set_option maxHeartbeats 900000 in
private theorem count_prefix_group {x : ℝ} (hx : 0≤x) :
    (∑ n∈Finset.Icc 0 ⌊x⌋₊,idealCountCoeff n) = ((bounded x).card:ℝ) := by
  have hcc : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
    ext n
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  rw [hcc,Finset.sum_insert (by simp),zero_count_coeff,zero_add]
  have hh := group_by_norm hx (fun _ => (1:ℂ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hh
  unfold idealCountCoeff
  exact_mod_cast hh

set_option maxHeartbeats 900000 in
private theorem idealHarmonic_grouped {x : ℝ} (hx : 0≤x) :
    idealHarmonic x = ∑ n∈Finset.Icc 1 ⌊x⌋₊,(n:ℝ)⁻¹*idealCountCoeff n := by
  have hh := group_by_norm hx (fun I=>(((normI I)⁻¹:ℝ):ℂ))
  simp only [←Complex.ofReal_sum] at hh
  have hR := Complex.ofReal_injective hh
  unfold idealHarmonic
  rw [←hR]
  refine Finset.sum_congr rfl (fun n hn=> ?_)
  calc
    _ = ∑ _q∈normFiber n,(n:ℝ)⁻¹ := Finset.sum_congr rfl (fun q hq=>by
      rw [normI_eq_absNorm,(mem_normFiber.mp hq).2])
    _ = _ := by simp [idealCountCoeff,mul_comm]

set_option maxHeartbeats 900000 in
theorem idealHarmonic_abel {x : ℝ} (hx : 1≤x) :
    idealHarmonic x = ((bounded x).card:ℝ)/x + ∫ t in (1:ℝ)..x, ((bounded t).card:ℝ)/t^2 := by
  let f (t : ℝ) := t⁻¹
  let P (t : ℝ) := ∑ n∈Finset.Icc 0 ⌊t⌋₊,idealCountCoeff n
  have hd (t : ℝ) (ht : t∈Set.Icc (1:ℝ) x) : HasDerivAt f (-1/t^2) t :=
    by simpa only [neg_div,one_div] using hasDerivAt_inv (zero_lt_one.trans_le ht.1).ne'
  have hc : ContinuousOn (deriv f) (Set.Icc (1:ℝ) x) := by
    have hg : ContinuousOn (fun t : ℝ=>-1/t^2) (Set.Icc 1 x) := by
      intro t ht
      have hh : Continuous (fun t : ℝ=>t^2) := continuous_id.pow 2
      exact (continuousAt_const.div hh.continuousAt
        (pow_ne_zero _ (zero_lt_one.trans_le ht.1).ne')).continuousWithinAt
    exact hg.congr (fun t ht => (hd t ht).deriv)
  have hab := sum_mul_eq_sub_sub_integral_mul (f:=f) idealCountCoeff zero_le_one hx
    (fun t ht=>(hd t ht).differentiableAt) hc.integrableOn_Icc
  rw [←intervalIntegral.integral_of_le hx] at hab
  change (∑ n∈Finset.Ioc ⌊(1:ℝ)⌋₊ ⌊x⌋₊,f n*idealCountCoeff n) =
    f x*P x-f 1*P 1-(∫ t in (1:ℝ)..x, deriv f t*P t) at hab
  rw [Nat.floor_one] at hab
  have hI : (∫ t in (1:ℝ)..x,deriv f t*P t) =
      -(∫ t in (1:ℝ)..x,((bounded t).card:ℝ)/t^2) := by
    rw [←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    change deriv f t * P t = -(((bounded t).card:ℝ)/t^2)
    rw [(hd t ht).deriv,show P t=((bounded t).card:ℝ) from count_prefix_group (zero_le_one.trans ht.1)]
    ring
  have hPrefix1 : P 1=idealCountCoeff 1 := by
    dsimp [P]
    rw [Nat.floor_one,show Finset.Icc 0 1 = {0,1} by decide, Finset.sum_insert (by simp),zero_count_coeff,
      Finset.sum_singleton,zero_add]
  have hSet : Finset.Icc 1 ⌊x⌋₊ = insert 1 (Finset.Ioc 1 ⌊x⌋₊) := by
    have hn : (1:ℕ)≤⌊x⌋₊ := Nat.le_floor hx
    ext n
    simp only [Finset.mem_insert,Finset.mem_Icc,Finset.mem_Ioc]
    omega
  rw [idealHarmonic_grouped (zero_le_one.trans hx),hSet,Finset.sum_insert (by simp)]
  change f 1*idealCountCoeff 1 + (∑ n∈Finset.Ioc 1 ⌊x⌋₊,f n*idealCountCoeff n) = _
  rw [hab,hPrefix1,hI,show P x=((bounded x).card:ℝ) from count_prefix_group (zero_le_one.trans hx)]
  unfold f
  ring

set_option maxHeartbeats 900000 in
theorem idealHarmonic_eval_bound {r s x : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r)
    (hx : 1≤x) :
    |idealHarmonic x-idealDensity r s*(1+Real.log x)|≤306 := by
  let κ := idealDensity r s
  let R (t : ℝ) := ((bounded t).card:ℝ)/t^2-κ*t⁻¹
  have hx₀ := zero_lt_one.trans_le hx
  have hErr (t : ℝ) (ht : 1≤t) :
      |((bounded t).card:ℝ)-κ*t|≤102*Real.sqrt t := by
    exact ideal_count_error htr hnm hr1 ht
  have hRat (t : ℝ) (ht : 1≤t) :
      R t = (((bounded t).card:ℝ)-κ*t)/t^2 := by
    dsimp only [R]
    field_simp [(zero_lt_one.trans_le ht).ne']
  have hInt (t : ℝ) (ht : t∈Set.Icc (1:ℝ) x) :
      |R t|≤102*t^(-3/2:ℝ) := by
    have ht₀ := zero_lt_one.trans_le ht.1
    rw [hRat t ht.1,abs_div,abs_of_pos (sq_pos_of_pos ht₀)]
    calc
      _ ≤ (102*Real.sqrt t)/t^2 := div_le_div_of_nonneg_right (hErr t ht.1) (sq_nonneg _)
      _ = _ := by
        rw [mul_div_assoc,Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_sub ht₀]
        congr 1; norm_num
  have hG : ContinuousOn (fun t : ℝ=>(1/t^2)) (Set.Icc (1:ℝ) x) := by
    intro t ht
    have hh : Continuous (fun t : ℝ=>t^2) := continuous_id.pow 2
    exact (continuousAt_const.div hh.continuousAt
      (pow_ne_zero _ (zero_lt_one.trans_le ht.1).ne')).continuousWithinAt
  let P (t : ℝ) := ∑ n∈Finset.Icc 0 ⌊t⌋₊,idealCountCoeff n
  have hpInt : IntegrableOn (fun t : ℝ => (1/t^2)*P t) (Set.Icc 1 x) :=
    integrableOn_mul_sum_Icc idealCountCoeff zero_le_one hG.integrableOn_Icc
  have hpEq : Set.EqOn (fun t : ℝ=> (1/t^2)*P t) (fun t=>((bounded t).card:ℝ)/t^2) (Set.Icc 1 x) := by
    intro t ht
    change (1/t^2)*P t = ((bounded t).card:ℝ)/t^2
    rw [show P t=((bounded t).card:ℝ) from count_prefix_group (zero_le_one.trans ht.1)]
    ring
  have hpI : IntervalIntegrable (fun t=>((bounded t).card:ℝ)/t^2) volume 1 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr (hpInt.congr_fun hpEq measurableSet_Icc)
  have hi : IntervalIntegrable (fun t : ℝ=>t⁻¹) volume 1 x := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    exact (continuousAt_id.inv₀ (zero_lt_one.trans_le ht.1).ne').continuousWithinAt
  have hRI : IntervalIntegrable R volume 1 x := hpI.sub (hi.const_mul κ)
  have hILog : (∫ t in (1:ℝ)..x,t⁻¹)=Real.log x := by
    rw [integral_inv (by rw [Set.uIcc_of_le hx]; simp),div_one]
  have hRieq : (∫ t in (1:ℝ)..x,R t) = (∫ t in (1:ℝ)..x,((bounded t).card:ℝ)/t^2)-κ*Real.log x := by
    dsimp only [R]
    rw [intervalIntegral.integral_sub hpI (hi.const_mul κ),intervalIntegral.integral_const_mul,hILog]
  have hRI' : |∫ t in (1:ℝ)..x,R t|≤204 := by
    apply (intervalIntegral.abs_integral_le_integral_abs hx).trans
    have hn : (0:ℝ)∉Set.uIcc (1:ℝ) x := by rw [Set.uIcc_of_le hx]; simp
    have hp : IntervalIntegrable (fun t : ℝ => 102*t^(-3/2:ℝ)) volume 1 x :=
      (intervalIntegral.intervalIntegrable_rpow (Or.inr hn)).const_mul _
    refine (intervalIntegral.integral_mono_on hx hRI.abs hp hInt).trans ?_
    rw [intervalIntegral.integral_const_mul,integral_rpow (b:=x) (a:=1) (r:=-3/2) (Or.inr ⟨by norm_num,hn⟩)]
    norm_num
    have h := Real.rpow_nonneg hx₀.le (-1/2:ℝ)
    linarith
  have hEndpoint : |(((bounded x).card:ℝ)-κ*x)/x|≤102 := by
    rw [abs_div,abs_of_pos hx₀]
    apply (div_le_iff₀ hx₀).mpr
    exact (hErr x hx).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr hx)) (by norm_num))
  have he : idealHarmonic x-κ*(1+Real.log x) =
      (((bounded x).card:ℝ)-κ*x)/x + ∫ t in (1:ℝ)..x,R t := by
    rw [idealHarmonic_abel hx,hRieq]
    field_simp; ring
  change |idealHarmonic x-κ*(1+Real.log x)|≤_
  rw [he]
  exact (abs_add_le _ _).trans (by linarith)

end Zsqrt3Chen.HinzSwitch
