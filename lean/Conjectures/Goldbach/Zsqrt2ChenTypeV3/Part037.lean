import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part024
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Ring.GeomSum

section
namespace RootTwoDot.HinzSwitch
open MeasureTheory intervalIntegral
open scoped Interval

set_option maxHeartbeats 3000000 in
noncomputable def paperPairIntegral : ℝ :=
  ∫ u in (1/10:ℝ)..(1/3:ℝ), Real.log (2-3*u)/(u*(1-u))

set_option maxHeartbeats 3000000 in
private noncomputable def pairKernel (v : ℝ) : ℝ := 3/((1-v)*(2+v))
set_option maxHeartbeats 3000000 in
private noncomputable def pairLogPoly (v : ℝ) : ℝ := v - v^2/2 + v^3/3 - v^4/4 + v^5/5 - v^6/6 + v^7/7 - v^8/8 + v^9/9
set_option maxHeartbeats 3000000 in
private noncomputable def pairLogSlope (v : ℝ) : ℝ := 1-v+v^2-v^3+v^4-v^5+v^6-v^7+v^8
set_option maxHeartbeats 3000000 in
private noncomputable def pairRecipA (v : ℝ) : ℝ :=
  1+v+v^2+v^3+v^4+v^5+v^6+v^7+v^8+v^9+(10/3)*v^10
set_option maxHeartbeats 3000000 in
private noncomputable def pairRecipB (v : ℝ) : ℝ :=
  1/2-v/4+v^2/8-v^3/16+v^4/32
set_option maxHeartbeats 3000000 in
private noncomputable def pairPolyPrimitive (v : ℝ) : ℝ :=
  3* v^2/4 + 5* v^4/16 + v^5/20 + 7* v^6/40 + 19* v^7/320 + 2069* v^8/17920 + 1331* v^9/24192 + 971* v^10/11200 + 289* v^11/4620 + 4637* v^12/17920 - 38489* v^13/349440 + 10351* v^14/141120 - 1691* v^15/37800 + 317* v^16/8064 - 215* v^17/8568 + 233* v^18/9072 - 11* v^19/684 + v^20/54

set_option maxHeartbeats 3000000 in
private theorem pairLog_le_poly {v : ℝ} (hv : 0≤v) :
    Real.log (1+v) ≤ pairLogPoly v := by
  have hc : ContinuousOn (fun y : ℝ => (1+y)⁻¹) (Set.uIcc 0 v) := by
    intro y hy
    rw [Set.uIcc_of_le hv] at hy
    have h : (1:ℝ)+y ≠ 0 := by linarith [hy.1]
    exact ((continuousAt_const.add continuousAt_id).inv₀ h).continuousWithinAt
  have hp : Continuous pairLogSlope := by unfold pairLogSlope; fun_prop
  have hI : (∫ y in (0:ℝ)..v, (1+y)⁻¹) = Real.log (1+v) := by
    rw [show (∫ y in (0:ℝ)..v, (1+y)⁻¹) = ∫ y in (1:ℝ)..(1+v), y⁻¹ from by simp]
    rw [integral_inv,div_one]
    rw [Set.uIcc_of_le (by linarith)]
    simp
  have hI' : (∫ y in (0:ℝ)..v, pairLogSlope y) = pairLogPoly v := by
    have h' (y : ℝ) (_ : y∈Set.uIcc (0:ℝ) v) : HasDerivAt pairLogPoly (pairLogSlope y) y := by
      have hd := hasDerivAt_id y
      unfold pairLogPoly pairLogSlope
      convert ((((((((hd.sub ((hd.pow 2).div_const 2)).add ((hd.pow 3).div_const 3)).sub ((hd.pow 4).div_const 4)).add ((hd.pow 5).div_const 5)).sub ((hd.pow 6).div_const 6)).add ((hd.pow 7).div_const 7)).sub ((hd.pow 8).div_const 8)).add ((hd.pow 9).div_const 9)) using 1 <;> norm_num
      funext u
      simp only [Pi.add_apply,Pi.sub_apply,id_eq]
    simpa [pairLogPoly] using intervalIntegral.integral_eq_sub_of_hasDerivAt h' (hp.intervalIntegrable _ _)
  rw [←hI,←hI']
  refine intervalIntegral.integral_mono_on hv hc.intervalIntegrable (hp.intervalIntegrable _ _) (fun y hy => ?_)
  rw [inv_eq_one_div,div_le_iff₀ (by linarith [hy.1])]
  unfold pairLogSlope
  nlinarith only [pow_nonneg hy.1 9]

set_option maxHeartbeats 3000000 in
private theorem pairKernel_le_poly {v : ℝ} (hv : v∈Set.Icc (0:ℝ) (7/10)) :
    pairKernel v ≤ pairRecipA v+pairRecipB v := by
  have ha : 0<1-v := by linarith [hv.2]
  have hb : 0<2+v := by linarith [hv.1]
  have hA : (1-v)⁻¹ ≤ pairRecipA v := by
    rw [inv_eq_one_div,div_le_iff₀ ha]
    unfold pairRecipA
    have hh := mul_nonneg (pow_nonneg hv.1 10) (show 0≤(10/3:ℝ)*(1-v)-1 by linarith [hv.2])
    nlinarith only [hh]
  have hB : (2+v)⁻¹ ≤ pairRecipB v := by
    rw [inv_eq_one_div,div_le_iff₀ hb]
    unfold pairRecipB
    nlinarith only [pow_nonneg hv.1 5]
  rw [show pairKernel v=(1-v)⁻¹+(2+v)⁻¹ by unfold pairKernel; field_simp [ha.ne',hb.ne']; ring]
  exact add_le_add hA hB

set_option maxHeartbeats 3000000 in
private theorem paperPairIntegral_substitution :
    paperPairIntegral = ∫ v in (0:ℝ)..(7/10), pairKernel v*Real.log (1+v) := by
  let f (v : ℝ) := pairKernel v*Real.log (1+v)
  have h := intervalIntegral.integral_comp_mul_add (a:=1/10) (b:=1/3) f
    (c:=-3) (by norm_num) 1
  rw [show (-3:ℝ)*(1/10)+1=7/10 by norm_num,show (-3:ℝ)*(1/3)+1=0 by norm_num] at h
  calc
    _ = ∫ u in (1/10:ℝ)..(1/3:ℝ), 3*f ((-3)*u+1) := by
      unfold paperPairIntegral
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le (by norm_num)] at hu
      have hu₀ : u≠0 := by linarith [hu.1]
      have hu₁ : 1-u≠0 := by linarith [hu.2]
      dsimp [f,pairKernel]
      rw [show 1+(-3*u+1)=2-3*u by ring, show 1-(-3*u+1)=3*u by ring,
        show 2+(-3*u+1)=3*(1-u) by ring]
      field_simp [hu₀,hu₁]
    _ = 3*(∫ u in (1/10:ℝ)..(1/3:ℝ),f ((-3)*u+1)) := intervalIntegral.integral_const_mul _ _
    _ = 3*((-3:ℝ)⁻¹*(∫ v in (7/10:ℝ)..0,f v)) := by rw [h,smul_eq_mul]
    _ = _ := by rw [integral_symm]; ring



set_option maxHeartbeats 3000000 in
theorem paperPairIntegral_lt : paperPairIntegral < (123/250:ℝ) := by
  let P (v : ℝ) := (pairRecipA v+pairRecipB v)*pairLogPoly v
  have hp : Continuous P := by dsimp [P,pairRecipA,pairRecipB,pairLogPoly]; fun_prop
  have hC : ContinuousOn (fun v => pairKernel v*Real.log (1+v))
      (Set.uIcc (0:ℝ) (7/10)) := by
    intro v hv
    rw [Set.uIcc_of_le (by norm_num)] at hv
    have hA : (1-v)*(2+v)≠0 := mul_ne_zero (by linarith [hv.2]) (by linarith [hv.1])
    have hL : 1+v≠0 := by linarith [hv.1]
    have hd : Continuous (fun y : ℝ => (1-y)*(2+y)) := by fun_prop
    have hk : ContinuousAt pairKernel v := by
      unfold pairKernel
      exact continuousAt_const.div hd.continuousAt hA
    exact (hk.mul ((Real.continuousAt_log hL).comp (continuousAt_const.add continuousAt_id))).continuousWithinAt
  have hPI : (∫ v in (0:ℝ)..(7/10),P v) = pairPolyPrimitive (7/10) := by
    have hd' (y : ℝ) (_ : y ∈ Set.uIcc (0:ℝ) (7/10)) : HasDerivAt pairPolyPrimitive (P y) y := by
      have hd := hasDerivAt_id y
      unfold pairPolyPrimitive P pairRecipA pairRecipB pairLogPoly
      convert ((((((((((((((((((((hd.pow 2).const_mul 3).div_const 4).add (((hd.pow 4).const_mul 5).div_const 16)).add ((hd.pow 5).div_const 20)).add (((hd.pow 6).const_mul 7).div_const 40)).add (((hd.pow 7).const_mul 19).div_const 320)).add (((hd.pow 8).const_mul 2069).div_const 17920)).add (((hd.pow 9).const_mul 1331).div_const 24192)).add (((hd.pow 10).const_mul 971).div_const 11200)).add (((hd.pow 11).const_mul 289).div_const 4620)).add (((hd.pow 12).const_mul 4637).div_const 17920)).sub (((hd.pow 13).const_mul 38489).div_const 349440)).add (((hd.pow 14).const_mul 10351).div_const 141120)).sub (((hd.pow 15).const_mul 1691).div_const 37800)).add (((hd.pow 16).const_mul 317).div_const 8064)).sub (((hd.pow 17).const_mul 215).div_const 8568)).add (((hd.pow 18).const_mul 233).div_const 9072)).sub (((hd.pow 19).const_mul 11).div_const 684)).add ((hd.pow 20).div_const 54)) using 1 <;> norm_num
      · funext u
        simp only [Pi.add_apply,Pi.sub_apply]
      · ring
    simpa [pairPolyPrimitive] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd' (hp.intervalIntegrable _ _)
  rw [paperPairIntegral_substitution]
  refine (intervalIntegral.integral_mono_on (by norm_num) hC.intervalIntegrable (hp.intervalIntegrable _ _) ?_).trans_lt ?_
  · intro v hv
    have hk : 0≤pairKernel v := by
      unfold pairKernel
      exact div_nonneg (by norm_num) (mul_nonneg (by linarith [hv.2]) (by linarith [hv.1]))
    have hl : 0≤Real.log (1+v) := Real.log_nonneg (by linarith [hv.1])
    exact mul_le_mul (pairKernel_le_poly hv) (pairLog_le_poly hv.1) hl (hk.trans (pairKernel_le_poly hv))
  · rw [hPI]
    norm_num [pairPolyPrimitive]




set_option maxHeartbeats 3000000 in
theorem paperPairIntegral_switch_constant {a : ℝ} (ha : a≤1/1000) :
    paperPairIntegral/(1/4-a/2) < (1972/1000:ℝ) := by
  apply (div_lt_iff₀ (by linarith)).mpr
  linarith only [paperPairIntegral_lt,ha]





set_option maxHeartbeats 3000000 in
noncomputable def paperPairDoubleIntegral : ℝ :=
  ∫ u in (1/10:ℝ)..(1/3:ℝ),
    ∫ v in (1/3:ℝ)..((1-u)/2), 1/(u*v*(1-u-v))

set_option maxHeartbeats 3000000 in
theorem paperPairDoubleIntegral_eq : paperPairDoubleIntegral = paperPairIntegral := by
  unfold paperPairDoubleIntegral paperPairIntegral
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le (by norm_num)] at hu
  have hu₀ : 0<u := by linarith [hu.1]
  have hu₁ : 0<1-u := by linarith [hu.2]
  have hu₂ : (1/3:ℝ) ≤ (1-u)/2 := by linarith [hu.2]
  let P (v : ℝ) := (Real.log v-Real.log (1-u-v))/(u*(1-u))
  have hp (v : ℝ) (hv : v ∈ Set.uIcc (1/3:ℝ) ((1-u)/2)) :
      0<v ∧ 0<1-u-v := by
    rw [Set.uIcc_of_le hu₂] at hv
    constructor <;> linarith [hv.1,hv.2]
  have hd (v : ℝ) (hv : v ∈ Set.uIcc (1/3:ℝ) ((1-u)/2)) :
      HasDerivAt P (1/(u*v*(1-u-v))) v := by
    have h := hp v hv
    have hA := Real.hasDerivAt_log h.1.ne'
    have hAff := (hasDerivAt_id v).const_sub (1-u)
    have hB := (Real.hasDerivAt_log h.2.ne').comp v hAff
    have hh : HasDerivAt P ((v⁻¹ - (1-u-v)⁻¹*(-1))/(u*(1-u))) v :=
      (hA.sub hB).div_const (u*(1-u))
    convert hh using 1
    field_simp [ne_of_gt hu₀, ne_of_gt hu₁, ne_of_gt h.1, ne_of_gt h.2]
    ring
  have hC : ContinuousOn (fun v : ℝ => 1/(u*v*(1-u-v)))
      (Set.uIcc (1/3:ℝ) ((1-u)/2)) := by
    intro v hv
    have hd₀ : Continuous (fun v : ℝ => u*v*(1-u-v)) := by fun_prop
    exact (continuousAt_const.div hd₀.continuousAt
      (mul_ne_zero (mul_ne_zero hu₀.ne' (hp v hv).1.ne') (hp v hv).2.ne')).continuousWithinAt
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hC.intervalIntegrable
  change (∫ v in (1/3:ℝ)..((1-u)/2), 1/(u*v*(1-u-v))) = _
  rw [hInt]
  have hTop : P ((1-u)/2)=0 := by
    dsimp [P]
    rw [show 1-u-(1-u)/2=(1-u)/2 by ring,sub_self,zero_div]
  have hBot : P (1/3) = -Real.log (2-3*u)/(u*(1-u)) := by
    have hpos : (0:ℝ)<1-u-1/3 := by linarith [hu.2]
    have h := Real.log_div hpos.ne' (by norm_num : (1/3:ℝ) ≠0)
    rw [show (1-u-1/3)/(1/3)=2-3*u by ring] at h
    dsimp [P]
    rw [h]
    ring
  rw [hTop,hBot]
  ring

set_option maxHeartbeats 3000000 in
theorem paperPairDoubleIntegral_lt : paperPairDoubleIntegral < (123/250:ℝ) :=
  by rw [paperPairDoubleIntegral_eq]; exact paperPairIntegral_lt


end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzSwitch
open Set MeasureTheory
open scoped Classical BigOperators Interval

noncomputable def logAtomicPrefix {α : Type*} (S : Finset α) (r w : α→ℝ) (t : ℝ) : ℝ :=
  ∑ p∈S with r p<t,w p

private theorem log_weighted_tail {a b t : ℝ} (hab : a≤b) (ht : t∈Icc a b) (F : ℝ→ℝ) :
    (∫ u in a..b, (Ioc t b).indicator F u) = ∫ u in t..b,F u := by
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le ht.2,
    MeasureTheory.integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc_left ht.1)]




theorem log_atom_weighted_compare {α : Type*} (S : Finset α) (r w : α→ℝ)
    {a b δ D : ℝ} (ha : 0<a) (hab : a≤b) (hδ : 0≤δ)
    (hr : ∀ p∈S,r p∈Ico a b)
    (hdis : ∀ t∈Icc a b, |logAtomicPrefix S r w t-(Real.log t-Real.log a)|≤δ)
    (F F' : ℝ→ℝ) (hd : ∀ t∈Icc a b, HasDerivAt F (F' t) t)
    (hc : ContinuousOn F' (Icc a b)) (hD : ∀ t∈Icc a b, |F' t|≤D) :
    |(∑ p∈S,w p*F (r p))-(∫ t in a..b,F t/t)|≤δ*(|F b|+D*(b-a)) := by
  let ρ (t : ℝ) := Real.log t-Real.log a
  let H (p : α) := (Ioc (r p) b).indicator (fun t=>w p*F' t)
  let W := ∑ p∈S,w p
  have hFI : IntervalIntegrable F' volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hab]
  have hH (p : α) : IntervalIntegrable (H p) volume a b :=
    intervalIntegrable_iff.mpr ((hFI.const_mul (w p)).def'.indicator measurableSet_Ioc)
  have hSum : IntervalIntegrable (fun t=>∑ p∈S,H p t) volume a b := by
    have he : (fun t => ∑ p∈S,H p t) = (∑ p∈S,H p) := by
      funext; simp only [Finset.sum_apply]
    rw [he]
    exact IntervalIntegrable.sum S (fun p _ => hH p)
  have hTerm (p : α) (hp : p∈S) : (∫ t in a..b,H p t)=w p*(F b-F (r p)) := by
    rw [log_weighted_tail hab (Ico_subset_Icc_self (hr p hp)),intervalIntegral.integral_const_mul]
    have hh := hr p hp
    refine congrArg (w p*·) ?_
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [uIcc_of_le hh.2.le] at ht
      exact hd t ⟨hh.1.trans ht.1,ht.2⟩
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hh.2.le).mpr
        (hc.integrableOn_Icc.mono_set (Icc_subset_Icc_left hh.1))
  have hEval (t : ℝ) (ht : t∈Ioc a b) :
      (∑ p∈S,H p t) = logAtomicPrefix S r w t * F' t := by
    unfold logAtomicPrefix
    rw [Finset.sum_mul,Finset.sum_filter]
    refine Finset.sum_congr rfl (fun p _=>?_); simp [H,Set.indicator,ht.2]
  have hInt : (∫ t in a..b,∑ p∈S,H p t) = W*F b-∑ p∈S,w p*F (r p) := by
    rw [intervalIntegral.integral_finsetSum (fun p _=>hH p)]
    rw [show (∑ p∈S,∫ t in a..b,H p t)=∑ p∈S,w p*(F b-F (r p))
      from Finset.sum_congr rfl hTerm]
    simp only [mul_sub,Finset.sum_sub_distrib,Finset.sum_mul,W]
  have hρ : ContinuousOn ρ (Icc a b) := by
    intro t ht
    exact ((Real.continuousAt_log (ha.trans_le ht.1).ne').sub continuousAt_const).continuousWithinAt
  have hF : ContinuousOn F (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hFdiv : ContinuousOn (fun t=> F t/t) (Icc a b) :=
    hF.div continuousOn_id (fun t ht => (ha.trans_le ht.1).ne')
  have hρI : IntervalIntegrable (fun t=>ρ t*F' t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hρ.mul hc).integrableOn_Icc
  have hFDI : IntervalIntegrable (fun t=>F t/t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hFdiv.integrableOn_Icc
  have hparts : (∫ t in a..b,ρ t*F' t) = ρ b * F b-(∫ t in a..b,F t/t) := by
    have h' (t : ℝ) (ht : t∈uIcc a b) :
        HasDerivAt (fun u=>ρ u*F u) (ρ t*F' t+F t/t) t := by
      rw [uIcc_of_le hab] at ht
      have h := (Real.hasDerivAt_log (ha.trans_le ht.1).ne').sub_const (Real.log a)
      have hd' : HasDerivAt ρ t⁻¹ t := h
      convert hd'.mul (hd t ht) using 1
      ring
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt h' (hρI.add hFDI)
    rw [intervalIntegral.integral_add hρI hFDI,show ρ a=0 by simp [ρ],zero_mul,sub_zero] at hh
    exact eq_sub_of_add_eq hh
  let R (t : ℝ) := (∑ p∈S,H p t)-ρ t*F' t
  have hR (t : ℝ) (ht : t∈Ioc a b) : |R t|≤δ*D := by
    have hE : R t = (logAtomicPrefix S r w t-ρ t)*F' t := by
      dsimp only [R]; rw [hEval t ht]; ring
    rw [hE,abs_mul]
    exact mul_le_mul (hdis t (Ioc_subset_Icc_self ht)) (hD t (Ioc_subset_Icc_self ht)) (abs_nonneg _) hδ
  have hRB : |∫ t in a..b,R t|≤(δ*D)*(b-a) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b) (f:=R) (C:=δ*D) (by
      rw [uIoc_of_le hab]
      intro t ht
      simpa only [Real.norm_eq_abs] using hR t ht)
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] using h
  have hRI : (∫ t in a..b,R t) =
      (W-ρ b)*F b - ((∑ p∈S,w p*F (r p))-(∫ t in a..b,F t/t)) := by
    dsimp only [R]
    rw [intervalIntegral.integral_sub hSum hρI,hInt,hparts]
    ring
  have hWd : |W-ρ b|≤δ := by
    have hh := hdis b ⟨hab,le_rfl⟩
    have he : logAtomicPrefix S r w b=W := by
      unfold logAtomicPrefix W
      rw [Finset.filter_eq_self.mpr (fun p hp => (hr p hp).2)]
    rwa [he] at hh
  rw [show (∑ p∈S,w p*F (r p))-(∫ t in a..b,F t/t) =
    (W-ρ b)*F b-(∫ t in a..b,R t) by rw [hRI]; ring]
  have ht := norm_sub_le ((W-ρ b)*F b) (∫ t in a..b,R t)
  simp only [Real.norm_eq_abs,abs_mul] at ht
  refine ht.trans ?_
  have hh := mul_le_mul_of_nonneg_right hWd (abs_nonneg (F b))
  nlinarith only [hh,hRB]

end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzSwitch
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

end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzSwitch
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

end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzSwitch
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

end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzSwitch
open MeasureTheory intervalIntegral
open scoped Interval


noncomputable def directJ (x : ℝ) : ℝ := ∫ y in (0:ℝ)..x, Real.log (1+y)/(2+y)


noncomputable def directKernel (x : ℝ) : ℝ := (2+4*x)/(6-x-x^2)

noncomputable def directCorrection : ℝ := ∫ x in (0:ℝ)..1, directKernel x * directJ x

private noncomputable def logPoly (x : ℝ) : ℝ := x - x^2/2 + x^3/3
private noncomputable def recipPoly (x : ℝ) : ℝ := 1/2 - x/4 + x^2/8
private noncomputable def jPoly (x : ℝ) : ℝ := x^6/144 - 7*x^5/240 + 5*x^4/48 - x^3/6 + x^2/4
private noncomputable def kPoly (x : ℝ) : ℝ := x^3/6 + x^2/4 + 3*x/4 + 1/3
private noncomputable def outerPrimitive (x : ℝ) : ℝ :=
  x^10/8640 - x^9/2880 + 11*x^8/5760 - 23*x^7/7560 + 197*x^6/17280 -
    x^5/180 + 19*x^4/576 + x^3/36

private theorem jIntegrand_cont (a : ℝ) (ha : 0 ≤ a) :
    ContinuousOn (fun y : ℝ => Real.log (1+y)/(2+y)) (Set.uIcc 0 a) := by
  intro y hy
  rw [Set.uIcc_of_le ha] at hy
  have h₁ : (1:ℝ)+y ≠ 0 := by linarith [hy.1]
  have h₂ : (2:ℝ)+y ≠ 0 := by linarith [hy.1]
  have hl := (Real.continuousAt_log h₁).comp (continuousAt_const.add continuousAt_id)
  exact (hl.div (continuousAt_const.add continuousAt_id) h₂).continuousWithinAt

private theorem log_le_cubic (x : ℝ) (hx : 0 ≤ x) :
    Real.log (1+x) ≤ logPoly x := by
  have hC : ContinuousOn (fun y : ℝ => (1+y)⁻¹) (Set.uIcc 0 x) := by
    intro y hy
    rw [Set.uIcc_of_le hx] at hy
    have h₀ : (1:ℝ)+y ≠ 0 := by linarith [hy.1]
    exact ((continuousAt_const.add continuousAt_id).inv₀ h₀).continuousWithinAt
  have hP : Continuous (fun y : ℝ => 1-y+y^2) := by fun_prop
  have hI : (∫ y in (0:ℝ)..x, (1+y)⁻¹) = Real.log (1+x) := by
    rw [show (∫ y in (0:ℝ)..x, (1+y)⁻¹) = ∫ y in (1:ℝ)..(1+x), y⁻¹ from by
      simp]
    rw [integral_inv,div_one]
    rw [Set.uIcc_of_le (by linarith)]
    simp
  have hI' : (∫ y in (0:ℝ)..x, (1-y+y^2)) = logPoly x := by
    have h' (y : ℝ) (_ : y ∈ Set.uIcc (0:ℝ) x) : HasDerivAt logPoly (1-y+y^2) y := by
      have hd := hasDerivAt_id y
      unfold logPoly
      convert (hd.sub ((hd.pow 2).div_const 2)).add ((hd.pow 3).div_const 3) using 1 <;> norm_num
      funext u
      simp only [Pi.add_apply, Pi.sub_apply, id_eq]
    simpa [logPoly] using intervalIntegral.integral_eq_sub_of_hasDerivAt h' (hP.intervalIntegrable _ _)
  rw [←hI,←hI']
  refine intervalIntegral.integral_mono_on hx hC.intervalIntegrable (hP.intervalIntegrable _ _) (fun y hy => ?_)
  have hy0 : 0≤y := hy.1
  rw [inv_eq_one_div,div_le_iff₀ (by linarith)]
  nlinarith [pow_nonneg hy0 3]

private theorem inv_le_recipPoly (x : ℝ) (hx : 0 ≤ x) : (2+x)⁻¹ ≤ recipPoly x := by
  rw [inv_eq_one_div,div_le_iff₀ (by linarith)]
  unfold recipPoly
  nlinarith [pow_nonneg hx 3]

private theorem directJ_le_poly (x : ℝ) (hx : 0 ≤ x) :
    directJ x ≤ jPoly x := by
  have hp : Continuous (fun x => logPoly x * recipPoly x) := by unfold logPoly recipPoly; fun_prop
  have hI : (∫ y in (0:ℝ)..x, logPoly y * recipPoly y) = jPoly x := by
    have h' (y : ℝ) (_ : y ∈ Set.uIcc (0:ℝ) x) : HasDerivAt jPoly (logPoly y * recipPoly y) y := by
      have hd := hasDerivAt_id y
      unfold jPoly logPoly recipPoly
      convert (((((hd.pow 6).div_const 144).sub (((hd.pow 5).const_mul 7).div_const 240)).add
        (((hd.pow 4).const_mul 5).div_const 48)).sub ((hd.pow 3).div_const 6)).add
          ((hd.pow 2).div_const 4) using 1 <;> norm_num <;> first | (funext u; simp only [Pi.add_apply, Pi.sub_apply]) | ring
    simpa [jPoly] using intervalIntegral.integral_eq_sub_of_hasDerivAt h' (hp.intervalIntegrable _ _)
  rw [directJ,←hI]
  refine intervalIntegral.integral_mono_on hx (jIntegrand_cont _ hx).intervalIntegrable (hp.intervalIntegrable _ _)
    (fun y hy => ?_)
  have hL : 0 ≤ logPoly y := (Real.log_nonneg (by linarith [hy.1])).trans (log_le_cubic y hy.1)
  rw [div_eq_mul_inv]
  exact mul_le_mul (log_le_cubic y hy.1) (inv_le_recipPoly y hy.1) (by positivity [hy.1]) hL

private theorem directJ_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ directJ x := by
  apply intervalIntegral.integral_nonneg hx
  intro y hy
  exact div_nonneg (Real.log_nonneg (by linarith [hy.1])) (by linarith [hy.1])

private theorem kernel_denom_pos {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : 0<6-x-x^2 := by
  have hh := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  nlinarith [hx.2]

private theorem directKernel_le_poly {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    directKernel x ≤ kPoly x := by
  rw [directKernel,div_le_iff₀ (kernel_denom_pos hx)]
  have h : 0 ≤ x*(1-x)*(x+1)*(x+2)*(2*x+1)/12 := by
    have h₁ : 0 ≤ 1-x := by linarith [hx.2]
    positivity [hx.1]
  unfold kPoly
  nlinarith



theorem directCorrection_le : directCorrection ≤ 1973/30240 := by
  have hJ : ContinuousOn directJ (Set.Icc (0:ℝ) 1) := by
    rw [←Set.uIcc_of_le zero_le_one]
    exact intervalIntegral.continuousOn_primitive_interval' ((jIntegrand_cont 1 zero_le_one).intervalIntegrable)
      Set.left_mem_uIcc
  have hK : ContinuousOn directKernel (Set.Icc (0:ℝ) 1) := by
    intro y hy
    have h₁ : Continuous (fun x : ℝ => 2+4*x) := by fun_prop
    have h₂ : Continuous (fun x : ℝ => 6-x-x^2) := by fun_prop
    exact (h₁.continuousAt.div h₂.continuousAt (kernel_denom_pos hy).ne').continuousWithinAt
  have hP : Continuous (fun x => kPoly x * jPoly x) := by unfold kPoly jPoly; fun_prop
  have hI : (∫ x in (0:ℝ)..1, kPoly x*jPoly x) = 1973/30240 := by
    have h' (y : ℝ) (_ : y ∈ Set.uIcc (0:ℝ) 1) : HasDerivAt outerPrimitive (kPoly y*jPoly y) y := by
      have hd := hasDerivAt_id y
      unfold outerPrimitive kPoly jPoly
      convert ((((((((hd.pow 10).div_const 8640).sub ((hd.pow 9).div_const 2880)).add
        (((hd.pow 8).const_mul 11).div_const 5760)).sub (((hd.pow 7).const_mul 23).div_const 7560)).add
        (((hd.pow 6).const_mul 197).div_const 17280)).sub ((hd.pow 5).div_const 180)).add
        (((hd.pow 4).const_mul 19).div_const 576)).add ((hd.pow 3).div_const 36) using 1 <;> norm_num <;> first | (funext u; simp only [Pi.add_apply, Pi.sub_apply]) | ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt h' (hP.intervalIntegrable _ _)
    norm_num [outerPrimitive] at h
    exact h
  rw [directCorrection,←hI]
  have hKI : IntervalIntegrable (fun x => directKernel x*directJ x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact hK.mul hJ
  refine intervalIntegral.integral_mono_on zero_le_one hKI (hP.intervalIntegrable _ _) (fun x hx => ?_)
  have hk0 : 0 ≤ directKernel x := div_nonneg (by positivity [hx.1]) (kernel_denom_pos hx).le
  have hP0 : 0 ≤ kPoly x := hk0.trans (directKernel_le_poly hx)
  exact mul_le_mul (directKernel_le_poly hx) (directJ_le_poly x hx.1) (directJ_nonneg x hx.1) hP0



theorem direct_normalized_constant_gt :
    (132028/100000:ℝ) < 2*Real.log 2 - directCorrection := by
  have h := Real.sum_range_le_log_div (x:=1/3) (by norm_num) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at h
  linarith [directCorrection_le]



noncomputable def p350_five_integral : ℝ :=
  (2/5) * (Real.log 4 + ∫ x in (0:ℝ)..1, directJ x/(3+x))



noncomputable def p350_edge_integral : ℝ :=
  (2/5)*Real.log 8 + 2*(∫ x in (0:ℝ)..1, directJ x/((3+x)*(2-x)))



theorem p350_integral_reduction :
    10*(p350_five_integral - p350_edge_integral/2) =
      2*Real.log 2 - directCorrection := by
  have hJ : ContinuousOn directJ (Set.uIcc (0:ℝ) 1) :=
    intervalIntegral.continuousOn_primitive_interval' ((jIntegrand_cont 1 zero_le_one).intervalIntegrable)
      Set.left_mem_uIcc
  let A (x : ℝ) := directJ x/(3+x)
  let B (x : ℝ) := directJ x/((3+x)*(2-x))
  have h₁ : Continuous (fun x : ℝ => 3+x) := by fun_prop
  have h₂ : Continuous (fun x : ℝ => (3+x)*(2-x)) := by fun_prop
  have hA : ContinuousOn A (Set.uIcc (0:ℝ) 1) := by
    apply hJ.div h₁.continuousOn
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    change (3:ℝ)+x ≠ 0
    linarith [hx.1]
  have hB : ContinuousOn B (Set.uIcc (0:ℝ) 1) := by
    apply hJ.div h₂.continuousOn
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    change ((3:ℝ)+x)*(2-x) ≠ 0
    exact mul_ne_zero (by linarith [hx.1]) (by linarith [hx.2])
  have hcomb :
      directCorrection = 10*(∫ x in (0:ℝ)..1,B x) - 4*(∫ x in (0:ℝ)..1,A x) := by
    have hIB : IntervalIntegrable (fun x => 10*B x) volume 0 1 :=
      (continuousOn_const.mul hB).intervalIntegrable
    have hIA : IntervalIntegrable (fun x => 4*A x) volume 0 1 :=
      (continuousOn_const.mul hA).intervalIntegrable
    have he : directCorrection = ∫ x in (0:ℝ)..1, 10*B x-4*A x := by
      unfold directCorrection
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      have h₁x : (3:ℝ)+x ≠ 0 := by linarith [hx.1]
      have h₂x : (2:ℝ)-x ≠ 0 := by linarith [hx.2]
      have hK : 6-x-x^2 = (3+x)*(2-x) := by ring
      dsimp only [directKernel,A,B]
      rw [hK]
      field_simp [h₁x,h₂x]
      ring
    rw [he,intervalIntegral.integral_sub hIB hIA,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have h4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ)=(2:ℝ)^2 by norm_num, Real.log_pow]
    norm_num
  have h8 : Real.log 8 = 3*Real.log 2 := by
    rw [show (8:ℝ)=(2:ℝ)^3 by norm_num, Real.log_pow]
    norm_num
  change 10*((2/5)*(Real.log 4+∫ x in (0:ℝ)..1,A x) -
    ((2/5)*Real.log 8+2*(∫ x in (0:ℝ)..1,B x))/2) = _
  rw [h4,h8,hcomb]
  ring



theorem p350_corrected_direct_integrals_gt :
    (132028/100000:ℝ) < 10*(p350_five_integral - p350_edge_integral/2) := by
  rw [p350_integral_reduction]
  exact direct_normalized_constant_gt

end RootTwoDot.HinzSwitch

end
