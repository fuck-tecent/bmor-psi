import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part024
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part036
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part025
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part029
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part015
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part030

section
namespace GoldbachDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open scoped Classical BigOperators Interval
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

noncomputable def logPrimeRows (x a b : ℝ) : Finset Id :=
  (bounded x).filter (fun p => Prime p ∧ a≤pairLogCoordinate x p ∧ pairLogCoordinate x p<b)

private theorem coord_ge_iff {x a : ℝ} (hx : 1<x) {p : Id} (hp : 0<normI p) :
    a≤pairLogCoordinate x p ↔ x^a≤normI p := by
  have hx₀ := zero_lt_one.trans hx
  rw [pairLogCoordinate,le_div_iff₀ (Real.log_pos hx),
    ←Real.log_rpow hx₀,Real.log_le_log_iff (Real.rpow_pos_of_pos hx₀ _) hp]

private theorem coord_lt_iff {x b : ℝ} (hx : 1<x) {p : Id} (hp : 0<normI p) :
    pairLogCoordinate x p<b ↔ normI p<x^b := by
  have hx₀ := zero_lt_one.trans hx
  rw [pairLogCoordinate,div_lt_iff₀ (Real.log_pos hx),
    ←Real.log_rpow hx₀,Real.log_lt_log_iff hp (Real.rpow_pos_of_pos hx₀ _)]

theorem mem_logPrimeRows {x a b : ℝ} (hx : 1<x) (hb : b≤1) {p : Id} :
    p∈logPrimeRows x a b ↔ Prime p ∧ a≤pairLogCoordinate x p ∧ pairLogCoordinate x p<b := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro h
    have hp := h.1
    have hp₀ := zero_lt_one.trans_le (normI_ge_one hp.ne_zero)
    have hN := (coord_lt_iff hx hp₀).mp h.2.2
    have hbx : x^b≤x := by simpa using Real.rpow_le_rpow_of_exponent_le hx.le hb
    exact Finset.mem_filter.mpr ⟨(mem_bounded (zero_lt_one.trans hx).le).mpr ⟨hp.ne_zero,hN.le.trans hbx⟩,h⟩

theorem logPrimeRows_sum_eq {x a b : ℝ} (hx : 1<x) (hb : b≤1) :
    (∑ p∈logPrimeRows x a b,(normI p)⁻¹) = primeIdealHarmonicIco (x^a) (x^b) := by
  have hpX := Real.rpow_pos_of_pos (zero_lt_one.trans hx) b
  unfold primeIdealHarmonicIco
  congr 1
  ext p
  rw [mem_logPrimeRows hx hb,Finset.mem_filter]
  constructor
  · rintro ⟨hp,ha,hb'⟩
    have hp₀ := zero_lt_one.trans_le (normI_ge_one hp.ne_zero)
    have hupper := (coord_lt_iff hx hp₀).mp hb'
    exact ⟨(mem_bounded hpX.le).mpr ⟨hp.ne_zero,hupper.le⟩,hp,(coord_ge_iff hx hp₀).mp ha,hupper⟩
  · rintro ⟨_,hp,ha,hb'⟩
    have hp₀ := zero_lt_one.trans_le (normI_ge_one hp.ne_zero)
    exact ⟨hp,(coord_ge_iff hx hp₀).mpr ha,(coord_lt_iff hx hp₀).mpr hb'⟩

theorem logPrimeRows_prefix_eq {x a b t : ℝ} (hx : 1<x) (ht : t≤b) (hb : b≤1) :
    logAtomicPrefix (logPrimeRows x a b) (pairLogCoordinate x) (fun p=>(normI p)⁻¹) t =
      primeIdealHarmonicIco (x^a) (x^t) := by
  rw [←logPrimeRows_sum_eq hx (ht.trans hb)]
  unfold logAtomicPrefix
  congr 1
  ext p
  rw [Finset.mem_filter,mem_logPrimeRows hx hb,mem_logPrimeRows hx (ht.trans hb)]
  constructor
  · rintro ⟨⟨hp,ha,_⟩,ht'⟩; exact ⟨hp,ha,ht'⟩
  · rintro ⟨hp,ha,ht'⟩; exact ⟨⟨hp,ha,ht'.trans_le ht⟩,ht'⟩

 

theorem log_prime_weighted_compare {x a b δ D : ℝ} (hx : 1<x) (ha : 1/10≤a) (hab : a≤b)
    (hb : b≤1/2) (hδ : 0≤δ)
    (hu : ∀ a b : ℝ, 1/10≤a → a≤b → b≤1/2 →
        |primeIdealHarmonicIco (x^a) (x^b) - Real.log (b/a)|≤δ)
    (F F' : ℝ→ℝ) (hd : ∀ t∈Set.Icc a b, HasDerivAt F (F' t) t)
    (hc : ContinuousOn F' (Set.Icc a b)) (hD : ∀ t∈Set.Icc a b, |F' t|≤D) :
    |(∑ p∈logPrimeRows x a b,(normI p)⁻¹*F (pairLogCoordinate x p))-(∫ t in a..b,F t/t)|≤
      δ*(|F b|+D*(b-a)) := by
  have ha₀ : 0<a := by linarith
  have hb' : b≤1 := by linarith
  apply log_atom_weighted_compare (logPrimeRows x a b) (pairLogCoordinate x) (fun p=>(normI p)⁻¹)
    ha₀ hab hδ (fun p hp => (mem_logPrimeRows hx hb').mp hp |>.2) _ F F' hd hc hD
  intro t ht
  rw [logPrimeRows_prefix_eq hx ht.2 hb',
    ←Real.log_div (ha₀.trans_le ht.1).ne' ha₀.ne']
  exact hu a t ha ht.1 (ht.2.trans hb)

theorem paperPairNormSum_log_nested {ξ : GZ} {x : ℝ} (hx : 1<x) :
    Real.log x * paperPairNormSum ξ x =
      ∑ p∈logPrimeRows x (1/10) (1/3), (normI p)⁻¹*
        (∑ q∈logPrimeRows x (1/3) ((1-pairLogCoordinate x p)/2),
          (normI q)⁻¹*(1-pairLogCoordinate x p-pairLogCoordinate x q)⁻¹) := by
  let P := logPrimeRows x (1/10) (1/3)
  let Q (p : Id) := logPrimeRows x (1/3) ((1-pairLogCoordinate x p)/2)
  let f (e : (_:Id) × Id) : Pair := (e.1,e.2)
  have hinj : Function.Injective f := by
    intro e e' hh
    exact Sigma.ext (congrArg Prod.fst hh) (heq_of_eq (congrArg Prod.snd hh))
  have hcarrier : (P.sigma Q).image f = paperPairs ξ x := by
    ext m
    rw [Finset.mem_image,mem_paperPairs_log_range hx]
    constructor
    · rintro ⟨⟨p,q⟩,he,rfl⟩
      obtain ⟨hp,hq⟩ := Finset.mem_sigma.mp he
      obtain ⟨hp',ha,hb⟩ := (mem_logPrimeRows hx (by norm_num)).mp hp
      obtain ⟨hq',hc,hd⟩ := (mem_logPrimeRows hx (by linarith)).mp hq
      exact ⟨hp',hq',ha,hb,hc,hd⟩
    · rintro ⟨hp,hq,ha,hb,hc,hd⟩
      refine ⟨⟨m.1,m.2⟩,Finset.mem_sigma.mpr ⟨?_,?_⟩,rfl⟩
      · exact (mem_logPrimeRows hx (by norm_num)).mpr ⟨hp,ha,hb⟩
      · exact (mem_logPrimeRows hx (by linarith)).mpr ⟨hq,hc,hd⟩
  rw [paperPairNormSum_log_eq hx,←hcarrier,Finset.sum_image hinj.injOn,Finset.sum_sigma]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun q _ => by simp [f,mul_assoc])

end GoldbachDot.HinzSwitch

end

section
namespace GoldbachDot.HinzSwitch
open MeasureTheory
open scoped Classical BigOperators Interval

set_option maxHeartbeats 1700000 in
noncomputable def pairUpper (u : ℝ) : ℝ := (1-u)/2
set_option maxHeartbeats 1700000 in
noncomputable def pairInnerWeight (u v : ℝ) : ℝ := (1-u-v)⁻¹
set_option maxHeartbeats 1700000 in
noncomputable def pairInnerSlope (u v : ℝ) : ℝ := 1/(1-u-v)^2
set_option maxHeartbeats 1700000 in
noncomputable def pairOuterWeight (u : ℝ) : ℝ := Real.log (2-3*u)/(1-u)
set_option maxHeartbeats 1700000 in
noncomputable def pairOuterSlope (u : ℝ) : ℝ :=
  -3/((2-3*u)*(1-u))+Real.log (2-3*u)/(1-u)^2

set_option maxHeartbeats 1700000 in
private theorem pairUpper_bounds {u : ℝ} (hu : u∈Set.Icc (1/10:ℝ) (1/3)) :
    1/3≤pairUpper u ∧ pairUpper u≤1/2 := by
  unfold pairUpper
  constructor <;> linarith [hu.1,hu.2]

set_option maxHeartbeats 1700000 in
private theorem pairInner_gap {u v : ℝ} (hu : u∈Set.Icc (1/10:ℝ) (1/3))
    (hv : v∈Set.Icc (1/3:ℝ) (pairUpper u)) : (1/3:ℝ)≤1-u-v := by
  have hh := hv.2
  unfold pairUpper at hh
  linarith [hu.2]

set_option maxHeartbeats 1700000 in
theorem pair_inner_weight_bounds {u : ℝ} (hu : u∈Set.Icc (1/10:ℝ) (1/3)) :
    let b := pairUpper u
    (∀ v∈Set.Icc (1/3:ℝ) b, HasDerivAt (pairInnerWeight u) (pairInnerSlope u v) v) ∧
    ContinuousOn (pairInnerSlope u) (Set.Icc (1/3:ℝ) b) ∧
    (∀ v∈Set.Icc (1/3:ℝ) b, |pairInnerSlope u v|≤9) ∧
    |pairInnerWeight u b|≤3 := by
  dsimp only
  have h3 (v : ℝ) (hv : v∈Set.Icc (1/3:ℝ) (pairUpper u)) : 0<1-u-v :=
    (by norm_num : (0:ℝ)<1/3).trans_le (pairInner_gap hu hv)
  refine ⟨?_,?_,?_,?_⟩
  · intro v hv
    have hd0 : HasDerivAt (fun y : ℝ => 1-u-y) (-1) v := (hasDerivAt_id v).const_sub (1-u)
    have hd : HasDerivAt (pairInnerWeight u) (-(-1:ℝ)/(1-u-v)^2) v := hd0.inv (h3 v hv).ne'
    simpa only [pairInnerSlope,neg_neg] using hd
  · intro v hv
    have hC : Continuous (fun y : ℝ => (1-u-y)^2) := by fun_prop
    exact (continuousAt_const.div hC.continuousAt (pow_ne_zero _ (h3 v hv).ne')).continuousWithinAt
  · intro v hv
    unfold pairInnerSlope
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (pow_pos (h3 v hv) _)]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/3) (pairInner_gap hu hv) 2
    linarith
  · have hv : pairUpper u∈Set.Icc (1/3:ℝ) (pairUpper u) := ⟨(pairUpper_bounds hu).1,le_rfl⟩
    unfold pairInnerWeight
    rw [abs_of_nonneg (inv_nonneg.mpr (h3 _ hv).le),inv_eq_one_div,div_le_iff₀ (h3 _ hv)]
    linarith [pairInner_gap hu hv]

set_option maxHeartbeats 1700000 in
private theorem pairOuter_den {u : ℝ} (hu : u∈Set.Icc (1/10:ℝ) (1/3)) : 0<1-u := by
  linarith [hu.2]

set_option maxHeartbeats 1700000 in
private theorem pairOuter_log {u : ℝ} (hu : u∈Set.Icc (1/10:ℝ) (1/3)) : 0<2-3*u := by
  linarith [hu.2]

set_option maxHeartbeats 1700000 in
private theorem pairOuter_deriv {u : ℝ} (hu : u∈Set.Icc (1/10:ℝ) (1/3)) :
    HasDerivAt pairOuterWeight (pairOuterSlope u) u := by
  have hd0 : HasDerivAt (fun y : ℝ=>2-3*y) (-3) u := by
    have hh := ((hasDerivAt_id u).const_mul (3:ℝ)).const_sub 2
    change HasDerivAt (fun y : ℝ=>2-3*y) (-(3*1)) u at hh
    simpa only [mul_one] using hh
  have hN := (Real.hasDerivAt_log (pairOuter_log hu).ne').comp u hd0
  have hD : HasDerivAt (fun y : ℝ=>1-y) (-1) u := (hasDerivAt_id u).const_sub 1
  have hd : HasDerivAt pairOuterWeight
      (((2-3*u)⁻¹*(-3)*(1-u)-Real.log (2-3*u)*(-1))/(1-u)^2) u :=
    hN.div hD (pairOuter_den hu).ne'
  convert hd using 1
  unfold pairOuterSlope
  field_simp [(pairOuter_den hu).ne',(pairOuter_log hu).ne']; ring

set_option maxHeartbeats 1700000 in
theorem pair_outer_weight_bounds :
    (∀ u∈Set.Icc (1/10:ℝ) (1/3), HasDerivAt pairOuterWeight (pairOuterSlope u) u) ∧
    ContinuousOn pairOuterSlope (Set.Icc (1/10:ℝ) (1/3)) ∧
    (∀ u∈Set.Icc (1/10:ℝ) (1/3), |pairOuterSlope u|≤9) ∧
    |pairOuterWeight (1/3)|≤2 := by
  refine ⟨fun u hu => pairOuter_deriv hu,?_,?_,?_⟩
  · intro u hu
    have h₁ : Continuous (fun t : ℝ=>(2-3*t)*(1-t)) := by fun_prop
    have h₂ : Continuous (fun t : ℝ=>(1-t)^2) := by fun_prop
    have h₃ : Continuous (fun t : ℝ=>2-3*t) := by fun_prop
    have hlog : ContinuousAt (fun t : ℝ => Real.log (2-3*t)) u :=
      (Real.continuousAt_log (pairOuter_log hu).ne').comp (f:=fun t : ℝ => 2-3*t) h₃.continuousAt
    have ha : ContinuousAt (fun t : ℝ=> -3/((2-3*t)*(1-t))) u :=
      continuousAt_const.div h₁.continuousAt (mul_ne_zero (pairOuter_log hu).ne' (pairOuter_den hu).ne')
    have hb : ContinuousAt (fun t : ℝ=> Real.log (2-3*t)/(1-t)^2) u :=
      hlog.div h₂.continuousAt (pow_ne_zero _ (pairOuter_den hu).ne')
    exact (ha.add hb).continuousWithinAt
  · intro u hu
    have hd : (2/3:ℝ)≤1-u := by linarith [hu.2]
    have hg : (1:ℝ)≤2-3*u := by linarith [hu.2]
    have hl : Real.log (2-3*u)≤1 := by
      have hh := Real.log_le_sub_one_of_pos (pairOuter_log hu)
      linarith [hu.1]
    have hl₀ := Real.log_nonneg hg
    have hA : |-3/((2-3*u)*(1-u))|≤ (9/2:ℝ) := by
      rw [abs_div,abs_of_pos (mul_pos (pairOuter_log hu) (pairOuter_den hu))]
      norm_num
      apply (div_le_iff₀ (mul_pos (pairOuter_log hu) (pairOuter_den hu))).mpr
      have hm := mul_le_mul hg hd (by norm_num : (0:ℝ)≤2/3) (zero_le_one.trans hg)
      linarith
    have hB : |Real.log (2-3*u)/(1-u)^2|≤ (9/4:ℝ) := by
      rw [abs_of_nonneg (div_nonneg hl₀ (sq_nonneg _)),div_le_iff₀ (sq_pos_of_pos (pairOuter_den hu))]
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2/3) hd 2
      linarith
    unfold pairOuterSlope
    exact (abs_add_le _ _).trans (by linarith)
  · norm_num [pairOuterWeight]

set_option maxHeartbeats 1700000 in
theorem pair_inner_integral_eq_outer {u : ℝ} (hu : u∈Set.Icc (1/10:ℝ) (1/3)) :
    (∫ v in (1/3:ℝ)..pairUpper u,pairInnerWeight u v/v)=pairOuterWeight u := by
  let b := pairUpper u
  have hab := (pairUpper_bounds hu).1
  let P (v : ℝ) := (Real.log v-Real.log (1-u-v))/(1-u)
  have hp (v : ℝ) (hv : v∈Set.uIcc (1/3:ℝ) b) : 0<v ∧ 0<1-u-v := by
    rw [Set.uIcc_of_le hab] at hv
    exact ⟨(by norm_num : (0:ℝ)<1/3).trans_le hv.1, (by norm_num : (0:ℝ)<1/3).trans_le (pairInner_gap hu hv)⟩
  have hd (v : ℝ) (hv : v∈Set.uIcc (1/3:ℝ) b) :
      HasDerivAt P (pairInnerWeight u v/v) v := by
    have h := hp v hv
    have hA := Real.hasDerivAt_log h.1.ne'
    have hAff := (hasDerivAt_id v).const_sub (1-u)
    have hB := (Real.hasDerivAt_log h.2.ne').comp v hAff
    have hh : HasDerivAt P ((v⁻¹ - (1-u-v)⁻¹*(-1))/(1-u)) v :=
      (hA.sub hB).div_const (1-u)
    convert hh using 1
    unfold pairInnerWeight
    field_simp [h.1.ne', h.2.ne',(pairOuter_den hu).ne']; ring
  have hC : ContinuousOn (fun v : ℝ=>pairInnerWeight u v/v) (Set.uIcc (1/3:ℝ) b) := by
    intro v hv
    have hl : Continuous (fun y : ℝ => 1-u-y) := by fun_prop
    have h0 : ContinuousAt (pairInnerWeight u) v := hl.continuousAt.inv₀ (hp v hv).2.ne'
    exact (h0.div continuousAt_id (hp v hv).1.ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hC.intervalIntegrable]
  have hTop : P b=0 := by
    dsimp only [P,b,pairUpper]
    rw [show 1-u-(1-u)/2=(1-u)/2 by ring,sub_self,zero_div]
  have hBot : P (1/3) = -pairOuterWeight u := by
    have hpos : (0:ℝ)<1-u-1/3 := by linarith [hu.2]
    have h := Real.log_div hpos.ne' (by norm_num : (1/3:ℝ) ≠0)
    rw [show (1-u-1/3)/(1/3)=2-3*u by ring] at h
    dsimp [P,pairOuterWeight]
    rw [h]
    ring
  rw [hTop,hBot,zero_sub,neg_neg]

set_option maxHeartbeats 1700000 in
theorem pair_outer_integral_eq :
    (∫ u in (1/10:ℝ)..(1/3:ℝ),pairOuterWeight u/u) = paperPairIntegral := by
  unfold paperPairIntegral pairOuterWeight
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le (by norm_num)] at hu
  change Real.log (2-3*u)/(1-u)/u=Real.log (2-3*u)/(u*(1-u))
  rw [div_div,mul_comm (1-u) u]

end GoldbachDot.HinzSwitch

end

section
namespace GoldbachDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open scoped Classical BigOperators Interval
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

 


theorem paper_pair_log_error_of_intervals {ξ : GZ} {x δ : ℝ} (hx : 1<x)
    (hδ : 0≤δ) (hδ₁ : δ≤1)
    (hu : ∀ a b : ℝ, 1/10≤a → a≤b → b≤1/2 →
      |primeIdealHarmonicIco (x^a) (x^b)-Real.log (b/a)|≤δ) :
    |Real.log x*paperPairNormSum ξ x-paperPairIntegral|≤72*δ := by
  let P := logPrimeRows x (1/10) (1/3)
  let r := pairLogCoordinate x
  let S (u : ℝ) := ∑ q∈logPrimeRows x (1/3) (pairUpper u),
      (normI q)⁻¹ * pairInnerWeight u (r q)
  let A := ∑ p∈P,(normI p)⁻¹*S (r p)
  let B := ∑ p∈P,(normI p)⁻¹*pairOuterWeight (r p)
  have hmass : (∑ p∈P,(normI p)⁻¹)≤5 := by
    change (∑ p∈logPrimeRows x (1/10) (1/3),(normI p)⁻¹)≤5
    rw [logPrimeRows_sum_eq hx (by norm_num)]
    have h := (le_abs_self _).trans (hu (1/10) (1/3) (by norm_num) (by norm_num) (by norm_num))
    have hg := Real.log_le_sub_one_of_pos (show 0<(1/3:ℝ)/(1/10) by norm_num)
    linarith only [h,hδ₁,hg]
  have hpnon (p : Id) (hp : p∈P) : 0≤(normI p)⁻¹ := by
    have hp' := ((mem_logPrimeRows hx (by norm_num)).mp hp).1
    exact inv_nonneg.mpr (zero_le_one.trans (normI_ge_one hp'.ne_zero))
  have hInner (p : Id) (hp : p∈P) : |S (r p)-pairOuterWeight (r p)|≤12*δ := by
    obtain ⟨_,hl,hh⟩ := (mem_logPrimeRows hx (by norm_num)).mp hp
    have hpI : r p∈Set.Icc (1/10:ℝ) (1/3) := ⟨hl,hh.le⟩
    have hu₀ : 1/3≤pairUpper (r p) := by dsimp [pairUpper]; linarith
    have hu₁ : pairUpper (r p)≤1/2 := by dsimp [pairUpper]; linarith
    obtain ⟨hd,hc,hD,hend⟩ := pair_inner_weight_bounds hpI
    have h := log_prime_weighted_compare hx (a:=1/3) (D:=9) (by norm_num) hu₀ hu₁ hδ hu
      (pairInnerWeight (r p)) (pairInnerSlope (r p)) hd hc hD
    rw [pair_inner_integral_eq_outer hpI] at h
    exact h.trans (by
      rw [mul_comm (12:ℝ) δ]
      apply mul_le_mul_of_nonneg_left _ hδ
      linarith only [hend,hu₁])
  have hOuter : |B-paperPairIntegral|≤12*δ := by
    obtain ⟨hd,hc,hD,hend⟩ := pair_outer_weight_bounds
    have h := log_prime_weighted_compare hx (a:=1/10) (b:=1/3) (D:=9)
      (by norm_num) (by norm_num) (by norm_num) hδ hu pairOuterWeight pairOuterSlope hd hc hD
    rw [pair_outer_integral_eq] at h
    exact h.trans (by
      rw [mul_comm (12:ℝ) δ]
      apply mul_le_mul_of_nonneg_left _ hδ
      linarith only [hend])
  have hStep : |A-B|≤60*δ := by
    have hAB : A-B = ∑ p∈P,(normI p)⁻¹*(S (r p)-pairOuterWeight (r p)) := by
      unfold A B
      simp only [mul_sub,Finset.sum_sub_distrib]
    rw [hAB]
    calc
      _ ≤ ∑ p∈P,|(normI p)⁻¹*(S (r p)-pairOuterWeight (r p))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p∈P,(normI p)⁻¹*(12*δ) := Finset.sum_le_sum (fun p hp => by
        rw [abs_mul,abs_of_nonneg (hpnon p hp)]
        exact mul_le_mul_of_nonneg_left (hInner p hp) (hpnon p hp))
      _ = (∑ p∈P,(normI p)⁻¹)*(12*δ) := (Finset.sum_mul ..).symm
      _ ≤ 5*(12*δ) := mul_le_mul_of_nonneg_right hmass (by positivity)
      _ = _ := by ring
  rw [paperPairNormSum_log_nested hx]
  change |A-paperPairIntegral|≤_
  rw [show A-paperPairIntegral = (A-B)+(B-paperPairIntegral) by ring]
  exact (abs_add_le _ _).trans (by linarith only [hStep,hOuter])

theorem paper_pair_norm_limit_of_PNT (hPNT : PrimeIdealThetaPNT) :
    ∀ η>0, ∃ X : ℝ, 1<X ∧ ∀ x≥X, ∀ ξ : GZ,
      |Real.log x*paperPairNormSum ξ x-paperPairIntegral|≤η := by
  intro η hη
  let δ := min 1 (η/72)
  have hδ : 0<δ := lt_min zero_lt_one (by positivity)
  obtain ⟨X,hX,h⟩ := prime_ideal_harmonic_Ico_uniform_of_PNT hPNT δ hδ
  have hX₁ : 1<X := (Real.one_lt_exp_iff.mpr (by norm_num)).trans_le hX
  refine ⟨X,hX₁,?_⟩
  intro x hx ξ
  apply (paper_pair_log_error_of_intervals (ξ:=ξ) (hX₁.trans_le hx) hδ.le (min_le_left _ _) (h x hx)).trans
  have hδ' : δ≤η/72 := min_le_right _ _
  linarith

 

theorem paper_lemma_five_tight {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1) (hr1 : 1<r) :
    ∃ X : ℝ, 1<X ∧ ∀ x≥X, ∀ ξ : GZ,
      paperPairNormSum ξ x < (49201/100000:ℝ)/Real.log x := by
  obtain ⟨X,hX,h⟩ := paper_pair_norm_limit_of_PNT
    (HinzPrimePsiBridge.golden_primeIdealThetaPNT htr hnm hr1) (1/100000) (by norm_num)
  refine ⟨X,hX,?_⟩
  intro x hx ξ
  apply (lt_div_iff₀ (Real.log_pos (hX.trans_le hx))).mpr
  rw [mul_comm]
  have he := (le_abs_self _).trans (h x hx ξ)
  linarith only [he,paperPairIntegral_lt]

theorem paper_lemma_five {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1) (hr1 : 1<r) :
    ∃ X : ℝ, 1<X ∧ ∀ x≥X, ∀ ξ : GZ,
      paperPairNormSum ξ x < (493/1000:ℝ)/Real.log x := by
  obtain ⟨X,hX,h⟩ := paper_lemma_five_tight htr hnm hr1
  refine ⟨X,hX,?_⟩
  intro x hx ξ
  exact (h x hx ξ).trans (div_lt_div_of_pos_right (by norm_num) (Real.log_pos (hX.trans_le hx)))

end GoldbachDot.HinzSwitch

end

section
namespace GoldbachDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzAssociateBound HinzBadPrimePowers
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

private theorem strict_box_weak {r s W H : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) {b : GZ} (hb : b∈strictBox htr hnm hW hH) :
    0<σ r b ∧ σ r b≤W ∧ 0<σ s b ∧ σ s b≤H := by
  obtain ⟨h1,h2,h3,h4⟩ := (mem_strictBox htr hnm hW hH).mp hb
  exact ⟨h1,h2.le,h3,h4.le⟩

private theorem strict_box_ideal_norm {r s W H : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) {b : GZ} (hb : b∈strictBox htr hnm hW hH) :
    prin b ≠ ⊥ ∧ normI (prin b) ≤ W*H := by
  obtain ⟨h1,h2,h3,h4⟩ := strict_box_weak htr hnm hW hH hb
  have h0 : b≠0 := by rintro rfl; simp [σ] at h1
  refine ⟨prin_ne h0,?_⟩
  rw [norm_prin htr hnm h1.le h3.le]
  exact mul_le_mul h2 h4 h3.le hW.le

private theorem rowQuotient_norm_le {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    {ξ b : GZ} (hr : 0<σ r ξ) (hs : 0<σ s ξ)
    (hb : b∈strictBox htr hnm hr hs) {m : Pair}
    (hI : pairIdeal m ≠ ⊥) (hd : pairIdeal m ∣ prin b) :
    let x := σ r ξ*σ s ξ
    quotI (prin b) (pairIdeal m) ≠ ⊥ ∧
    normI (quotI (prin b) (pairIdeal m)) ≤ x/normI (pairIdeal m) := by
  obtain ⟨hb0,hbN⟩ := strict_box_ideal_norm htr hnm hr hs hb
  have he := quotI_spec (Ideal.dvd_iff_le.mp hd)
  refine ⟨fun h => hb0 (he.trans (by rw [h,←Ideal.zero_eq_bot,mul_zero])),?_⟩
  apply (le_div_iff₀ (zero_lt_one.trans_le (normI_ge_one hI))).mpr
  rw [mul_comm,←normI_mul,←he]
  exact hbN

theorem rowWeight_le_one_in_box {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    {ξ b : GZ} (hr : 0<σ r ξ) (hs : 0<σ s ξ)
    (hx : 1<σ r ξ*σ s ξ) {m : Pair} (hm : m∈paperPairs ξ (σ r ξ*σ s ξ))
    (hb : b∈strictBox htr hnm hr hs) :
    rowWeight (σ r ξ*σ s ξ) m b ≤ 1 := by
  unfold rowWeight
  split_ifs with h
  · have hJ := rowQuotient_norm_le htr hnm hr hs hb (pair_norm_lt hx hm).1 h
    apply (div_le_iff₀ (pair_log_pos hx hm)).mpr
    rw [one_mul]
    apply (le_abs_self _).trans ((abs_lambdaI_le_log hJ.1).trans ?_)
    exact Real.log_le_log (zero_lt_one.trans_le (normI_ge_one hJ.1)) hJ.2
  · norm_num

private theorem ratio_gt_one {ξ : GZ} {x : ℝ} (hx : 1<x) {m : Pair}
    (hm : m∈paperPairs ξ x) : 1 < x/normI (pairIdeal m) := by
  obtain ⟨h0,hN⟩ := pair_norm_lt hx hm
  exact (lt_div_iff₀ (zero_lt_one.trans_le (normI_ge_one h0))).mpr (by simpa using hN)

 

theorem rowWeight_sum_box_le {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1) (hr1 : 1<r)
    {ξ : GZ} (hr : 0<σ r ξ) (hs : 0<σ s ξ)
    (hx : 1<σ r ξ*σ s ξ) {m : Pair} (hm : m∈paperPairs ξ (σ r ξ*σ s ξ))
    (S : Finset GZ) (hS : S ⊆ strictBox htr hnm hr hs) :
    let x := σ r ξ*σ s ξ
    (∑ b∈S, rowWeight x m b) ≤ 2*(x/normI (pairIdeal m)) := by
  let x := σ r ξ*σ s ξ
  let Y := x/normI (pairIdeal m)
  let A := S.filter (fun b => pairIdeal m ∣ prin b)
  have hY : 1≤Y := (ratio_gt_one hx hm).le
  have hcard := ideal_box_pack htr hnm hr1 hr hs (pairIdeal m) (pair_norm_lt hx hm).1 A (by
    intro b hb
    obtain ⟨hbS,hD⟩ := Finset.mem_filter.mp hb
    obtain ⟨h1,h2,h3,h4⟩ := strict_box_weak htr hnm hr hs (hS hbS)
    exact ⟨(Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hD),h1.le,h2,h3.le,h4⟩)
  have hEq : ∑ b∈A,rowWeight x m b = ∑ b∈S,rowWeight x m b :=
    Finset.sum_subset (Finset.filter_subset _ _) (by
      intro b hb hnb
      have hd : ¬pairIdeal m ∣ prin b := fun h => hnb (Finset.mem_filter.mpr ⟨hb,h⟩)
      rw [rowWeight,ite_eq_right hd])
  have hcast : (A.card:ℝ) ≤ (⌊Y⌋₊:ℝ)+1 := by exact_mod_cast hcard
  change _ ≤ 2*Y
  rw [←hEq]
  calc
    _ ≤ ∑ _b∈A,(1:ℝ) := Finset.sum_le_sum (fun b hb =>
      rowWeight_le_one_in_box htr hnm hr hs hx hm (hS (Finset.mem_filter.mp hb).1))
    _ = (A.card:ℝ) := by simp
    _ ≤ _ := by linarith [Nat.floor_le (zero_le_one.trans hY)]

private theorem prime_eq_of_dvd_prime {p q : Id} (hp : Prime p) (hq : Prime q) (h : p∣q) :
    p=q := associated_iff_eq.mp (hp.irreducible.associated_of_dvd hq.irreducible h)

 



theorem rowWeight_prime_dvd_le_depth {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    {ξ : GZ} (hr : 0<σ r ξ) (hs : 0<σ s ξ)
    (hx : 1<σ r ξ*σ s ξ) (K : ℕ) (hK : σ r ξ*σ s ξ<(2:ℝ)^K)
    {m : Pair} (hm : m∈paperPairs ξ (σ r ξ*σ s ξ))
    {p : Id} (hp : Prime p) (hp1 : p≠m.1) (hp2 : p≠m.2) :
    let x := σ r ξ*σ s ξ
    (∑ b∈strictBox htr hnm hr hs with p∣prin b, rowWeight x m b) ≤ (K:ℝ) := by
  let x := σ r ξ*σ s ξ
  let I := pairIdeal m
  let Y := x/normI I
  let B := (strictBox htr hnm hr hs).filter (fun b => p∣prin b)
  let L := Real.log (normI p)
  let D := Real.log Y
  let E := Finset.range ⌊D/L⌋₊
  let cost (k : ℕ) (b : GZ) : ℝ := if prin b=I*p^(k+1) then L/D else 0
  have hL : 0<L := Real.log_pos (lt_of_lt_of_le (by norm_num) (two_le_prime_norm hp))
  have hD : 0<D := pair_log_pos hx hm
  have hLD : 0≤L/D := div_nonneg hL.le hD.le
  have hcost (k : ℕ) (b : GZ) : 0≤cost k b := by
    unfold cost
    split
    · exact hLD
    · exact le_rfl
  obtain ⟨h₁,h₂,_,_,_,_⟩ := (mem_paperPairs hx).mp hm
  have hpoint (b : GZ) (hb : b∈B) : rowWeight x m b ≤ ∑ k∈E,cost k b := by
    obtain ⟨hbB,hpb⟩ := Finset.mem_filter.mp hb
    unfold rowWeight
    split_ifs with hd
    · let J := quotI (prin b) I
      have he : prin b=I*J := quotI_spec (Ideal.dvd_iff_le.mp hd)
      by_cases hpow : ∃ q : Id, Prime q ∧ ∃ k : ℕ, J=q^(k+1)
      · obtain ⟨q,hq,k,hk⟩ := hpow
        have hdJ : p∣J := by
          have hpI : ¬p∣I := by
            intro h
            obtain h|h := hp.dvd_mul.mp h
            · exact hp1 (prime_eq_of_dvd_prime hp h₁ h)
            · exact hp2 (prime_eq_of_dvd_prime hp h₂ h)
          exact (hp.dvd_mul.mp (he ▸ hpb)).resolve_left hpI
        have hpq : p=q := prime_eq_of_dvd_prime hp hq (hp.dvd_of_dvd_pow (hk ▸ hdJ))
        subst q
        have hNJ := (rowQuotient_norm_le htr hnm hr hs hbB (pair_norm_lt hx hm).1 hd).2
        change normI J ≤ Y at hNJ
        rw [hk,normI_pow] at hNJ
        have hLp := Real.log_le_log (pow_pos (zero_lt_one.trans_le (normI_ge_one hp.ne_zero)) _) hNJ
        rw [Real.log_pow] at hLp
        have hindex : k+1 ≤ ⌊D/L⌋₊ := (Nat.le_floor_iff (div_nonneg hD.le hL.le)).mpr
          ((le_div_iff₀ hL).mpr hLp)
        have hmem : k∈E := Finset.mem_range.mpr (by omega)
        have hval : cost k b = L/D := ite_eq_left (he.trans (congrArg (I*·) hk))
        have hh := Finset.single_le_sum (f:=fun j => cost j b) (fun j _ => hcost j b) hmem
        rw [hval] at hh
        change lambdaI J / D ≤ _
        rwa [hk,lambdaI_power p hp k]
      · change lambdaI J / D ≤ _
        rw [lambdaI,dite_eq_right hpow,zero_div]
        exact Finset.sum_nonneg (fun k _ => hcost k b)
    · exact Finset.sum_nonneg (fun k _ => hcost k b)
  have hrow (k : ℕ) : ∑ b∈B,cost k b ≤ (K:ℝ)*(L/D) := by
    let A := B.filter (fun b => prin b=I*p^(k+1))
    have hc := equal_ideal_box_count htr hnm hs K hK A (I*p^(k+1)) (by
      intro b hb
      obtain ⟨hbB,hbe⟩ := Finset.mem_filter.mp hb
      exact ⟨hbe,strict_box_weak htr hnm hr hs (Finset.mem_filter.mp hbB).1⟩)
    calc
      _ = ∑ _b∈A,L/D := (Finset.sum_filter _ _).symm
      _ = (A.card:ℝ)*(L/D) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hLD
  change ∑ b∈B,rowWeight x m b ≤ _
  calc
    _ ≤ ∑ b∈B,∑ k∈E,cost k b := Finset.sum_le_sum hpoint
    _ = ∑ k∈E,∑ b∈B,cost k b := Finset.sum_comm
    _ ≤ ∑ _∈E,(K:ℝ)*(L/D) := Finset.sum_le_sum (fun k _ => hrow k)
    _ = (⌊D/L⌋₊:ℝ)*((K:ℝ)*(L/D)) := by simp [E]
    _ ≤ (D/L)*((K:ℝ)*(L/D)) :=
      mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hD.le hL.le)) (by positivity)
    _ = _ := by field_simp

end GoldbachDot.HinzSwitch

end

section
namespace GoldbachDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

private theorem prime_ideal_eq {p q : Id} (hp : Prime p) (hq : Prime q) (h : p∣q) :
    p=q := associated_iff_eq.mp (hp.irreducible.associated_of_dvd hq.irreducible h)

theorem paperPairs_card_le {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1) (hr1 : 1<r)
    {ξ : GZ} {x : ℝ} (hx : 1<x) :
    ((paperPairs ξ x).card:ℝ) ≤ 3*x^(2/3:ℝ)+1 := by
  let P := paperPairs ξ x
  have hinj : Set.InjOn pairIdeal P := by
    intro a ha b hb he
    obtain ⟨ha₁,ha₂,_,haN,_,_⟩ := (mem_paperPairs hx).mp ha
    obtain ⟨hb₁,hb₂,_,_,hbN,_⟩ := (mem_paperPairs hx).mp hb
    have hd' : a.1 ∣ b.1*b.2 := by
      change a.1 ∣ pairIdeal b
      rw [←he]
      exact ⟨a.2,rfl⟩
    have h1 : a.1=b.1 := by
      obtain ha' | ha' := ha₁.dvd_mul.mp hd'
      · exact prime_ideal_eq ha₁ hb₁ ha'
      · exact False.elim ((not_lt_of_ge ((prime_ideal_eq ha₁ hb₂ ha').symm ▸ hbN)) haN)
    have h2 : a.2=b.2 :=
      mul_left_cancel₀ ha₁.ne_zero (by simpa only [pairIdeal,←h1] using he)
    exact Prod.ext h1 h2
  have hcard := card_real htr hnm hr1 (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _)
    (P.image pairIdeal) (by
      intro i hi
      obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hi
      exact ⟨(pair_norm_lt hx hm).1,(pair_norm_lt_two_thirds hx hm).le⟩)
  rwa [Finset.card_image_of_injOn hinj] at hcard

noncomputable def primeSwitchedMass {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x : ℝ) (p : Id) : ℝ :=
  ∑ β ∈ strictBox htr hnm hr hs with p∣prin β, paperA₀ ξ x β

 

theorem primeSwitchedMass_le {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1) (hr1 : 1<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ)
    {p : Id} (hp : Prime p) (hpN : normI p < (σ r ξ*σ s ξ)^(1/3:ℝ)) :
    let x := σ r ξ*σ s ξ
    primeSwitchedMass htr hnm ξ hr hs x p ≤ 20*(3+1/Real.log 2)*(1+Real.log x)*x^(9/10:ℝ) := by
  let x := σ r ξ*σ s ξ
  let H := (3+1/Real.log 2)*(1+Real.log x)
  let B := (strictBox htr hnm hr hs).filter (fun b => p∣prin b)
  let P := paperPairs ξ x
  let F := P.filter (fun m => m.1=p)
  let G := P.filter (fun m => m.1≠p)
  let R (m : Pair) := ∑ b∈B,rowWeight x m b
  have hx₀ := zero_lt_one.trans hx
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hxlog := Real.log_nonneg hx.le
  have hH : 0≤H := by dsimp [H]; positivity
  obtain ⟨K,hK,hK'⟩ := choose_dyadic_depth x hx.le
  have hk : (K:ℝ) ≤ H := by change (K:ℝ)+1 ≤ H at hK'; linarith
  have hP₂ {m : Pair} (hm : m∈P) : m.2∈bounded x :=
    (Finset.mem_product.mp (Finset.mem_filter.mp hm).1).2
  have hFinj : Set.InjOn Prod.snd (F:Set Pair) := by
    intro a ha b hb he
    exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) he
  have hHarm : (∑ m∈F,(normI m.2)⁻¹) ≤ 8*H := by
    have hsub : F.image Prod.snd ⊆ bounded x := by
      intro q hq
      obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hq
      exact hP₂ (Finset.mem_filter.mp hm).1
    have hm := harmonic_ideal htr hnm hr1 hx.le (bounded x) (fun q hq => (mem_bounded hx₀.le).mp hq)
    calc
      _ = ∑ a∈F.image Prod.snd,(normI a)⁻¹ := (Finset.sum_image hFinj).symm
      _ ≤ ∑ a∈bounded x,(normI a)⁻¹ := Finset.sum_le_sum_of_subset_of_nonneg hsub (by
        intro q hq _
        exact inv_nonneg.mpr (zero_le_one.trans (normI_ge_one ((mem_bounded hx₀.le).mp hq).1)))
      _ ≤ _ := by dsimp [H]; linarith
  have hF : (∑ m∈F,R m) ≤ 16*H*x^(9/10:ℝ) := by
    have hrow (m) (hm : m∈F) : R m ≤ (2*x^(9/10:ℝ))*(normI m.2)⁻¹ := by
      have hm' := (Finset.mem_filter.mp hm).1
      obtain ⟨ha,hb,haN,_,_,_⟩ := (mem_paperPairs hx).mp hm'
      have hM := rowWeight_sum_box_le htr hnm hr1 hr hs hx hm' B (Finset.filter_subset _ _)
      apply hM.trans
      have hD : x/normI m.1 ≤ x^(9/10:ℝ) := calc
        _ ≤ x/(x^(1/10:ℝ)) := div_le_div_of_nonneg_left hx₀.le (Real.rpow_pos_of_pos hx₀ _) haN
        _ = _ := by rw [show (9/10:ℝ) = 1-1/10 by norm_num,Real.rpow_sub hx₀,Real.rpow_one]
      rw [pairIdeal,normI_mul,←div_div,div_eq_mul_inv (x/normI m.1),mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD
        (inv_nonneg.mpr (zero_le_one.trans (normI_ge_one hb.ne_zero)))) (by norm_num)
    calc
      _ ≤ ∑ m∈F, (2*x^(9/10:ℝ))*(normI m.2)⁻¹ := Finset.sum_le_sum hrow
      _ = (2*x^(9/10:ℝ))*(∑ m∈F,(normI m.2)⁻¹) := (Finset.mul_sum ..).symm
      _ ≤ (2*x^(9/10:ℝ))*(8*H) := mul_le_mul_of_nonneg_left hHarm (by positivity)
      _ = _ := by ring
  have hG : (∑ m∈G,R m) ≤ 4*H*x^(9/10:ℝ) := by
    have hcard : (G.card:ℝ) ≤ 4*x^(9/10:ℝ) := calc
      _ ≤ (P.card:ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      _ ≤ 3*x^(2/3:ℝ)+1 := paperPairs_card_le htr hnm hr1 hx
      _ ≤ 4*x^(2/3:ℝ) := by linarith [Real.one_le_rpow hx.le (show (0:ℝ)≤2/3 by norm_num)]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)) (by norm_num)
    calc
      _ ≤ ∑ _m∈G,(K:ℝ) := Finset.sum_le_sum (by
        intro m hm
        obtain ⟨hm',hm₁⟩ := Finset.mem_filter.mp hm
        have hm₂ := ((mem_paperPairs hx).mp hm').2.2.2.2.1
        have hne₂ : p≠m.2 := by intro he; exact (not_lt_of_ge (he.symm ▸ hm₂)) hpN
        exact rowWeight_prime_dvd_le_depth htr hnm hr hs hx K hK hm' (show Prime p from hp)
          (Ne.symm hm₁) hne₂)
      _ = (G.card:ℝ)*(K:ℝ) := by simp
      _ ≤ (4*x^(9/10:ℝ))*H := mul_le_mul hcard hk (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  calc
    _ = ∑ m∈P,R m := by unfold primeSwitchedMass paperA₀ R B P; exact Finset.sum_comm
    _ = (∑ m∈F,R m)+(∑ m∈G,R m) := (Finset.sum_filter_add_sum_filter_not P (fun m=>m.1=p) _).symm
    _ ≤ 20*H*x^(9/10:ℝ) := by linarith only [hF,hG]
    _ = _ := by dsimp [H]; ring

 

theorem selberg_big_prime_norm_lt {ξ : GZ} {q p : Id} {z : ℝ}
    (hq : q ∈ selbergBigLevel ξ z) (hp : Prime p) (hpd : p∣q) : normI p < z := by
  have hV : p∣paperPrimorial ξ z := hpd.trans (mem_selbergBigLevel.mp hq).1
  have hf : normalizedFactors (paperPrimorial ξ z) = (paperSmallPrimes ξ z).val :=
    normalizedFactors_prod_of_prime (fun p hp' => (Finset.mem_filter.mp (Finset.mem_filter.mp
      (show p ∈ paperSmallPrimes ξ z from hp')).1).2.1)
  have hmem := (Ideal.mem_normalizedFactors_iff (paperPrimorial_ne (ξ:=ξ) (z:=z))).mpr
    ⟨Ideal.isPrime_of_prime hp,Ideal.dvd_iff_le.mp hV⟩
  rw [hf] at hmem
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp
    (show p∈paperSmallPrimes ξ z from hmem)).1).2.2

noncomputable def principalNonunitMass {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x : ℝ) (q : Id) : ℝ :=
  ∑ β ∈ strictBox htr hnm hr hs with ¬IsCoprime (prin β) q, paperA₀ ξ x β

private theorem exists_prime_of_not_ideal_coprime {q I : Id} (hQ : q≠⊥)
    (h : ¬IsCoprime I q) : ∃ p∈(normalizedFactors q).toFinset, p∣I := by
  have hs := mt Ideal.isCoprime_iff_sup_eq.mpr h
  obtain ⟨p,hp,hle⟩ := Ideal.exists_le_maximal _ hs
  have hq : q≤p := le_sup_right.trans hle
  exact ⟨p,Multiset.mem_toFinset.mpr ((Ideal.mem_normalizedFactors_iff hQ).mpr ⟨hp.isPrime,hq⟩),
    Ideal.dvd_iff_le.mpr (le_sup_left.trans hle)⟩

theorem principalNonunitMass_le {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1) (hr1 : 1<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ)
    {z : ℝ} (hz : z≤(σ r ξ*σ s ξ)^(1/3:ℝ)) {q : Id} (hq : q∈selbergBigLevel ξ z) :
    let x := σ r ξ*σ s ξ
    principalNonunitMass htr hnm ξ hr hs x q ≤
      (20*(3+1/Real.log 2)*(1+Real.log x)*x^(9/10:ℝ))*(omegaI q:ℝ) := by
  let x := σ r ξ*σ s ξ
  let B := strictBox htr hnm hr hs
  let U := (normalizedFactors q).toFinset
  let A := paperA₀ ξ x
  let C := 20*(3+1/Real.log 2)*(1+Real.log x)*x^(9/10:ℝ)
  have hq' := selberg_big_squarefree hq
  have hA (b : GZ) : 0≤A b := Finset.sum_nonneg (fun m hm => rowWeight_nonneg hx hm b)
  have hpoint (b : GZ) :
      (if ¬IsCoprime (prin b) q then A b else 0) ≤
        ∑ p∈U, if p∣prin b then A b else 0 := by
    by_cases h : IsCoprime (prin b) q
    · rw [ite_eq_right (not_not_intro h)]
      exact Finset.sum_nonneg (fun p _ => by split <;> simp [hA b])
    · rw [ite_eq_left h]
      obtain ⟨p,hp,hpd⟩ := exists_prime_of_not_ideal_coprime hq'.1 h
      have hp' : p∈U := hp
      calc
        _ = (if p∣prin b then A b else 0) := (ite_eq_left hpd).symm
        _ ≤ _ := Finset.single_le_sum (f:=fun t : Id => if t∣prin b then A b else 0)
          (fun t _ => by split <;> simp [hA b]) hp'
  have hp (p : Id) (h : p∈U) : Prime p := prime_of_normalized_factor p (Multiset.mem_toFinset.mp h)
  have hpk (p : Id) (h : p∈U) : p∣q :=
    Ideal.dvd_iff_le.mpr ((Ideal.mem_normalizedFactors_iff hq'.1).mp (Multiset.mem_toFinset.mp h)).2
  have hcard : U.card=omegaI q := Multiset.toFinset_card_of_nodup hq'.2
  change _ ≤ C*(omegaI q:ℝ)
  calc
    _ = ∑ b∈B, if ¬IsCoprime (prin b) q then A b else 0 := Finset.sum_filter _ _
    _ ≤ ∑ b∈B,∑ p∈U,if p∣prin b then A b else 0 := Finset.sum_le_sum (fun b _ => hpoint b)
    _ = ∑ p∈U,∑ b∈B,if p∣prin b then A b else 0 := Finset.sum_comm
    _ ≤ ∑ _p∈U,C := Finset.sum_le_sum (by
      intro p hpU
      rw [←Finset.sum_filter]
      exact primeSwitchedMass_le htr hnm hr1 ξ hr hs hx (hp p hpU)
        ((selberg_big_prime_norm_lt hq (hp p hpU) (hpk p hpU)).trans_le hz))
    _ = _ := by simp [hcard,mul_comm]

end GoldbachDot.HinzSwitch

end
