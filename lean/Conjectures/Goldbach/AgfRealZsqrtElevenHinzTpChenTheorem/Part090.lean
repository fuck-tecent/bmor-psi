import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part088
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part042
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part086
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part026
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part081

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Part090.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
section
namespace Zsqrt3Chen.HinzColemanUpperStop
open HinzRosserPruning HinzRosserUpperBase HinzSieveTailMass HinzRosserMainRecurrence
open HinzSieveDimensionOne HinzColemanRecursionIntegral HinzColemanPrimeMeasure HinzIdealRosser
open HinzSieveFactorialMass HinzVaughan HinzDivisorMoment HinzSwitch
open scoped Classical BigOperators

set_option maxHeartbeats 650000 in
theorem actual_upper_stop_seed {r s D x : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (hD : 8< D) (hx : 1< x)
    (L : List Id) (hL : L.Nodup) (hord : L.Pairwise (fun p q=> normI q≤ normI p))
    (hP : ∀ p∈L,Prime p) (hNx : ∀ p∈L,normI p≤ x) :
    let S := sieveParam D x
    S*(lossAtLength directDensity (normStop idealSize D) false 1 L 1/
      exactMass directDensity L)≤
      max 0 (3-S)+9*sieveDensityConstant r s/Real.log D := by
  let Y := D^(1/3:ℝ)
  let S := sieveParam D x
  let K := sieveDensityConstant r s
  have hD1 : 1< D := by linarith
  have hD0 := zero_lt_one.trans hD1
  have hLog := Real.log_pos hD1
  have hxLog := Real.log_pos hx
  have hS : 0< S := sieveParam_pos hD1 hx
  have hY : 2< Y := by
    apply (Real.lt_rpow_iff_log_lt (by norm_num : (0:ℝ)<2) hD0).mpr
    have he := Real.log_lt_log (by norm_num : (0:ℝ)<8) hD
    rw [show (8:ℝ)=2^(3:ℕ) by norm_num,Real.log_pow] at he
    norm_num at he
    linarith
  have h3 : Y^3=D := by
    unfold Y
    rw [←Real.rpow_natCast,←Real.rpow_mul hD0.le]
    norm_num
  have hYL : Real.log Y = Real.log D/3 := by
    rw [show Real.log Y=(1/3:ℝ)*Real.log D from Real.log_rpow hD0 _]
    ring
  have hK : 0≤ K := by
    dsimp [K,sieveDensityConstant]
    have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    have hc := HinzMertensSecond.mertensC_nonneg ht hr
    exact mul_nonneg h2.le
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (div_nonneg (by linarith) h2.le)))
  by_cases hyx : Y≤ x
  · have he := upper_one_normalized_bound ht hn hr hY hyx L hL hord hP hNx
    rw [h3] at he
    refine (mul_le_mul_of_nonneg_left he hS.le).trans ?_
    rw [hYL]
    calc
      _ = 3-S+9*K/Real.log D := by
        dsimp [S,sieveParam]
        field_simp [hLog.ne',hxLog.ne']
        ring
      _ ≤ _ := add_le_add (le_max_right _ _) le_rfl
  · have hyx' := le_of_not_ge hyx
    rw [←h3,upper_one_loss_eq_upperMass _ _ (by linarith)]
    have hw : ∀ p∈L,(idealNatNorm p:ℝ)≤ Y := fun p hp=>(hNx p hp).trans hyx'
    rw [upperMass_zero _ _ L Y hw]
    simp only [zero_div,mul_zero]
    rw [h3]
    exact add_nonneg (le_max_left _ _) (div_nonneg (mul_nonneg (by norm_num) hK) hLog.le)

end Zsqrt3Chen.HinzColemanUpperStop

end

section
namespace Zsqrt3Chen.HinzColemanInductionSlack
open HinzSwitch Filter
open scoped Topology


set_option maxHeartbeats 600000 in
set_option maxRecDepth 3500 in
theorem grid_slack_for_induction {K h S : ℝ} (hK : 0≤ K) (hh : 0< h) (hh1 : h≤1) (_hS : 0< S) :
    ∃ D₀ : ℝ, 1< D₀ ∧ ∀ D≥ D₀, ∀ {u v : ℝ},
      1≤ u → u≤ v → v-u≤ h → v≤ S*(1+Real.log (Real.log D)) →
      (1+K*u/Real.log D)*(v-u+K*v^2/Real.log D)≤(1001/1000:ℝ)*h := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp
    (switch_eventually_log_pow_le 2 (by norm_num : (0:ℝ)<1/2))
  let R := max 1 (3000*K*S^2/h)
  let D₀ := Real.exp (max X (R^2))
  have hR : 1≤ R := le_max_left _ _
  have hD₀ : 1< D₀ := by
    unfold D₀
    apply Real.one_lt_exp_iff.mpr
    exact (pow_pos (zero_lt_one.trans_le hR) 2).trans_le (le_max_right _ _)
  refine ⟨D₀,hD₀,?_⟩
  intro D hD u v hu huv hw hv
  let T := Real.log D
  have hT : max X (R^2)≤ T := by
    simpa only [D₀,Real.log_exp,T] using Real.log_le_log (Real.exp_pos (max X (R^2))) hD
  have hTR : R^2≤ T := (le_max_right _ _).trans hT
  have hR0 := zero_lt_one.trans_le hR
  have hT0 := (sq_pos_of_pos hR0).trans_le hTR
  have hTv : (1+Real.log T)^2≤ Real.sqrt T := by
    rw [Real.sqrt_eq_rpow]
    exact hX T ((le_max_left _ _).trans hT)
  have hRS : R≤ Real.sqrt T := Real.le_sqrt_of_sq_le hTR
  have hv1 := hu.trans huv
  have hvc : v^2≤ S^2*Real.sqrt T := by
    exact (pow_le_pow_left₀ (zero_le_one.trans hv1) hv 2).trans
      (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hTv (sq_nonneg _))
  have hPc : K*S^2≤(h/3000)*Real.sqrt T := by
    have hk := (div_le_iff₀ hh).mp ((le_max_right 1 (3000*K*S^2/h)).trans hRS)
    nlinarith only [hk]
  have he : K*v^2/T≤ h/3000 := by
    apply (div_le_iff₀ hT0).mpr
    calc
      _ ≤ K*(S^2*Real.sqrt T) := mul_le_mul_of_nonneg_left hvc hK
      _ = (K*S^2)*Real.sqrt T := by ring
      _ ≤ (h/3000)*Real.sqrt T*Real.sqrt T := mul_le_mul_of_nonneg_right hPc (Real.sqrt_nonneg _)
      _ = _ := by rw [mul_assoc,←pow_two,Real.sq_sqrt hT0.le]
  have h1 : K*u/T≤ h/3000 := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (huv.trans ?_) hK) hT0.le).trans he
    exact le_self_pow₀ hv1 (by decide : (2:ℕ)≠0)
  calc
    _ ≤ (1+h/3000)*(h+h/3000) := mul_le_mul (add_le_add le_rfl h1) (add_le_add hw he)
      (by positivity [sub_nonneg.mpr huv]) (by positivity)
    _ ≤ _ := by
      have hh2 : h*h≤ h := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hh1 hh.le
      nlinarith only [hh2,hh]


set_option maxHeartbeats 600000 in
set_option maxRecDepth 3500 in
theorem half_log_amplification {A B C : ℝ} (hA : 0< A) (hB : 0< B)
    (hAB : A/2≤ B) (hC : 0≤ C) :
    1+C/B^(1/1000:ℝ) ≤ (1001/1000:ℝ)*(1+C/A^(1/1000:ℝ)) := by
  have h2 : Real.log 2<3/4 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ)<2)).mpr
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 3)
    norm_num [Finset.sum_range_succ]
  have he : (2:ℝ)^(1/1000:ℝ) ≤ 1001/1000 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    apply (Real.le_log_iff_exp_le (by norm_num)).mp
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<1001/1000)
    linarith
  have h1 : A/B≤2 := by apply (div_le_iff₀ hB).mpr; linarith
  have hAp := Real.rpow_pos_of_pos hA (1/1000:ℝ)
  have hBp := Real.rpow_pos_of_pos hB (1/1000:ℝ)
  have h2' : A^(1/1000:ℝ)/B^(1/1000:ℝ)≤1001/1000 := by
    rw [←Real.div_rpow hA.le hB.le]
    exact (Real.rpow_le_rpow (div_nonneg hA.le hB.le) h1 (by norm_num)).trans he
  have hc : C/B^(1/1000:ℝ)≤(1001/1000:ℝ)*(C/A^(1/1000:ℝ)) := by
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ hBp hAp).mpr
    have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hBp).mp h2') hC
    nlinarith only [hh]
  linarith only [hc]

end Zsqrt3Chen.HinzColemanInductionSlack

end

section
namespace Zsqrt3Chen.HinzColemanBreachExponential
open HinzRosserPruning HinzRosserFirstBreach HinzRosserBreachSupport
open HinzRosserMainRecurrence HinzRosserPositiveLoss HinzRosserTotalRecurrence HinzSieveTailMass
open HinzColemanTailMoment HinzVaughan HinzDivisorMoment HinzIdealRosser
open scoped Classical BigOperators

variable {M : Type*} [Monoid M]

set_option maxHeartbeats 650000 in
private theorem scale_list_sum {α : Type*} (c : ℝ) (f : α→ℝ) (L : List α) :
    (L.map (fun z=> c*f z)).sum=c*(L.map f).sum := by
  induction L with
  | nil => simp
  | cons p L ih => simp [ih,mul_add]

set_option maxHeartbeats 650000 in
private theorem list_sum_map_le {α : Type*} {f g : α→ℝ} (L : List α)
    (h : ∀ x∈L,f x≤ g x) : (L.map f).sum≤(L.map g).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simpa only [List.map_cons,List.sum_cons] using add_le_add (h p List.mem_cons_self)
      (ih (fun z hz=> h z (List.mem_cons_of_mem _ hz)))

omit [Monoid M] in
set_option maxHeartbeats 650000 in
theorem exactMass_mem_unit_interval (w : M→ℝ) (L : List M)
    (hw : ∀ p∈L,0≤ w p ∧ w p≤1) : 0≤ exactMass w L ∧ exactMass w L≤1 := by
  induction L with
  | nil => simp [exactMass]
  | cons p L ih =>
    have h := hw p List.mem_cons_self
    obtain ⟨h0,h1⟩ := ih (fun q hq=> hw q (List.mem_cons_of_mem _ hq))
    change 0≤(1-w p)*exactMass w L ∧ (1-w p)*exactMass w L≤1
    exact ⟨mul_nonneg (sub_nonneg.mpr h.2) h0,
      (mul_le_mul (show 1-w p≤1 by linarith [h.1]) h1 h0 zero_le_one).trans_eq (by norm_num)⟩

omit [Monoid M] in
set_option maxHeartbeats 650000 in
private theorem row_loss_nonnegative (w : M→ℝ) (L : List M)
    (hw : ∀ p∈L,0≤ w p ∧ w p≤1)
    {P T : List M} (hP : P.Sublist L) (hT : T.Sublist L) : 0≤ positiveLoss w (P,T) := by
  unfold positiveLoss
  apply mul_nonneg
  · apply List.prod_nonneg
    intro y hy
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    exact (hw p (hP.subset hp)).1
  · exact (exactMass_mem_unit_interval w T (fun p hp=> hw p (hT.subset hp))).1

set_option maxHeartbeats 650000 in
noncomputable def tiltRow (w : M→ℝ) (b : ℝ) (row : List M×List M) : ℝ :=
  b^row.1.length*positiveLoss w row

set_option maxHeartbeats 650000 in
noncomputable def tiltTotal (w : M→ℝ) (b : ℝ) (stop : M→M→Bool) (even : Bool) (d : M) (L : List M) : ℝ :=
  ((firstBreaches stop even d L).map (tiltRow w b)).sum

set_option maxHeartbeats 650000 in
theorem tilt_total_le_exp (w : M→ℝ) {b : ℝ} (hb : 0≤ b)
    (stop : M→M→Bool) (even : Bool) (d : M) (L : List M)
    (hw : ∀ p∈L,0≤ w p ∧ w p≤1) :
    tiltTotal w b stop even d L≤ Real.exp (b*(L.map w).sum) := by
  induction L generalizing even d with
  | nil => simp [tiltTotal,firstBreaches]
  | cons p L ih =>
    have hp := hw p List.mem_cons_self
    have hL := fun q hq=> hw q (List.mem_cons_of_mem p hq)
    have hsum : 0≤(L.map w).sum := by
      apply List.sum_nonneg
      intro y hy
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
      exact (hL q hq).1
    have hexp : 1≤ Real.exp (b*(L.map w).sum) :=
      Real.one_le_exp_iff.mpr (mul_nonneg hb hsum)
    have hcons (z : List M×List M) : tiltRow w b (p::z.1,z.2)=b*w p*tiltRow w b z := by
      simp only [tiltRow,positiveLoss,List.length_cons,pow_succ,List.map_cons,List.prod_cons]
      ring
    unfold tiltTotal
    simp only [firstBreaches,List.map_append,List.sum_append]
    have hh : ((if even || !(stop (d*p) p) then
        (firstBreaches stop (!even) (d*p) L).map (fun z=>(p::z.1,z.2))
        else [([p],L)]).map (tiltRow w b)).sum ≤ b*w p*Real.exp (b*(L.map w).sum) := by
      split
      · simp only [List.map_map,Function.comp_def,hcons,scale_list_sum]
        exact mul_le_mul_of_nonneg_left (ih (!even) (d*p) hL) (mul_nonneg hb hp.1)
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
          tiltRow,positiveLoss,List.length_singleton,pow_one,List.prod_cons,List.prod_nil,mul_one]
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((exactMass_mem_unit_interval w L hL).2.trans hexp) (mul_nonneg hb hp.1)
    calc
      _ ≤ Real.exp (b*(L.map w).sum)+b*w p*Real.exp (b*(L.map w).sum) :=
        ( add_le_add (ih even d hL) hh)
      _ = (1+b*w p)*Real.exp (b*(L.map w).sum) := by ring
      _ ≤ Real.exp (b*w p)*Real.exp (b*(L.map w).sum) :=
        mul_le_mul_of_nonneg_right (by simpa [add_comm] using Real.add_one_le_exp (b*w p)) (Real.exp_nonneg _)
      _ = _ := by simp only [List.map_cons,List.sum_cons,mul_add,Real.exp_add]

set_option maxHeartbeats 650000 in
theorem total_loss_exp_of_min_length (w : M→ℝ) {b τ : ℝ} (hb : 1≤ b)
    (stop : M→M→Bool) (even : Bool) (d : M) (L : List M)
    (hw : ∀ p∈L,0≤ w p ∧ w p≤1)
    (hlen : ∀ row∈firstBreaches stop even d L,τ≤(row.1.length:ℝ)) :
    totalLoss w stop even d L≤ Real.exp (b*(L.map w).sum-τ*Real.log b) := by
  have hb0 := zero_lt_one.trans_le hb
  have hg (row) (hrow : row∈firstBreaches stop even d L) :
      Real.exp (τ*Real.log b)*positiveLoss w row≤ tiltRow w b row := by
    obtain ⟨hp,hq,_⟩ := breach_prefix_properties (P:=row.1) (T:=row.2) (by simpa using hrow)
    apply mul_le_mul_of_nonneg_right _ (row_loss_nonnegative w L hw hp hq)
    rw [←Real.rpow_natCast,Real.rpow_def_of_pos hb0,mul_comm (Real.log b)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hlen row hrow) (Real.log_nonneg hb))
  have hm : Real.exp (τ*Real.log b)*totalLoss w stop even d L≤
      tiltTotal w b stop even d L := by
    unfold totalLoss tiltTotal
    rw [←scale_list_sum]
    exact list_sum_map_le _ hg
  rw [Real.exp_sub]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  simpa only [mul_comm (totalLoss w stop even d L)] using
    hm.trans (tilt_total_le_exp w hb0.le stop even d L hw)


set_option maxHeartbeats 650000 in
theorem norm_breach_min_length (size : M→*ℝ) (hs : ∀ q,0≤ size q)
    {D x : ℝ} (hD : 1< D) (hx : 1< x) (even : Bool) (L : List M)
    (hNx : ∀ p∈L,size p≤ x) :
    ∀ row∈firstBreaches (normStop size D) even 1 L,
      Real.log D/Real.log x-2≤(row.1.length:ℝ) := by
  intro row hrow
  obtain ⟨p,hp,hr⟩ := norm_breach_last size D (P:=row.1) (T:=row.2) (by simpa using hrow)
  obtain ⟨hP,_,_⟩ := breach_prefix_properties (P:=row.1) (T:=row.2) (by simpa using hrow)
  have hNx' : ∀ p∈row.1,size p≤ x := fun p hp=> hNx p (hP.subset hp)
  have hprod (P : List M) (h : ∀ p∈P,size p≤ x) :
      size P.prod≤ x^P.length := by
    induction P with
    | nil => simp
    | cons p P ih =>
      simp only [List.prod_cons,map_mul,List.length_cons,pow_succ]
      rw [mul_comm (x^P.length)]
      exact mul_le_mul (h p List.mem_cons_self) (ih (fun q hq=> h q (List.mem_cons_of_mem _ hq)))
        (hs P.prod) (zero_le_one.trans hx.le)
  have hp' : (size p)^2≤ x^2 := pow_le_pow_left₀ (hs p) (hNx' p hp) _
  have h := mul_le_mul (hprod _ hNx') hp' (sq_nonneg _) (pow_nonneg (zero_le_one.trans hx.le) _)
  rw [one_mul] at hr
  rw [←pow_add] at h
  have hh := Real.log_lt_log (zero_lt_one.trans hD) (hr.trans_le h)
  rw [Real.log_pow,Nat.cast_add,Nat.cast_ofNat] at hh
  have he := (div_lt_iff₀ (Real.log_pos hx)).mpr hh
  linarith

set_option maxHeartbeats 650000 in
theorem actual_direct_breach_exp {D x : ℝ} (hD : 1< D) (hx : 1< x) (even : Bool)
    (L : List Id) (hP : ∀ p∈L,Prime p) (hNx : ∀ p∈L,normI p≤ x) :
    totalLoss directDensity (normStop idealSize D) even 1 L ≤
      Real.exp (4*(L.map directDensity).sum-(Real.log D/Real.log x-2)*Real.log 4) := by
  refine total_loss_exp_of_min_length directDensity (by norm_num) _ _ _ _
    (fun p hp=>?_ ) (norm_breach_min_length idealSize idealSize_nonneg hD hx even L hNx)
  have hN := GoldenDirectSieve.ge_two_norm (hP p hp)
  have hCap := GoldenDirectSieve.sieveN_ge p
  have hlt := directDensity_sub_pos (hP p hp)
  exact ⟨inv_nonneg.mpr (by linarith : 0≤ GoldenDirectSieve.sieveN p-1),by linarith⟩

end Zsqrt3Chen.HinzColemanBreachExponential

end

section
namespace Zsqrt3Chen.HinzColemanLargeParam
open HinzColemanBreachExponential HinzColemanExactStep HinzColemanTailMoment
open HinzColemanRecursionIntegral HinzIdealRosser HinzSieveDimensionOne HinzSieveTailMass
open HinzRosserMainRecurrence HinzRosserTotalRecurrence HinzVaughan HinzDivisorMoment HinzSwitch
open scoped Classical BigOperators

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
noncomputable def levelConstant (r s : ℝ) : ℝ :=
  fullMassConstant r s

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
theorem levelConstant_pos {r s : ℝ} (ht : r+s=6) (hr : 3<r) :
    0< levelConstant r s := by
  exact div_pos (Real.exp_pos _) (Real.log_pos (by norm_num))

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
theorem direct_normalized_exp {r s D x : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) (hx : 2≤ x) (hxD : x≤ D)
    (even : Bool) (L : List Id) (hL : L.Nodup) (hP : ∀ p∈L,Prime p)
    (hNx : ∀ p∈L,normI p≤ x) :
    let S := sieveParam D x
    normalizedLoss D x even L≤
      16*(levelConstant r s)^5*(Real.log D)^5*Real.exp (-(4/3)*S) := by
  let S := sieveParam D x
  let C := levelConstant r s
  let V := exactMass directDensity L
  have hx1 : 1< x := by linarith
  have hD := hx1.trans_le hxD
  have hS : 0< S := sieveParam_pos hD hx1
  have hC : 0< C := levelConstant_pos ht hr
  have hlog := Real.log_pos hx1
  have hlogD := Real.log_pos hD
  have hLog : Real.log x≤ Real.log D := Real.log_le_log (zero_lt_one.trans hx1) hxD
  have hV : 0< V := positive_exactMass L hP
  have hE : V⁻¹≤ C*Real.log x := by
    exact full_mass_inv_le ht hn hr hx L hL hP hNx
  have hm : (L.map directDensity).sum≤ Real.log (C*Real.log x) :=
    direct_prime_mass_loglog ht hn hr hx L hL hP hNx
  have hbound := actual_direct_breach_exp hD hx1 even L hP hNx
  have h24 := Real.sum_range_le_log_div (x:=1/3) (by norm_num) (by norm_num) 1
  norm_num [Finset.sum_range_succ] at h24
  have h4 : (4/3:ℝ)≤ Real.log 4 := by
    rw [show (4:ℝ)=2^(2:ℕ) by norm_num,Real.log_pow]
    norm_num
    linarith
  have hR : Real.exp (4*(L.map directDensity).sum-(S-2)*Real.log 4)≤
      16*(C*Real.log x)^4*Real.exp (-(4/3)*S) := by
    calc
      _ ≤ Real.exp (4*Real.log (C*Real.log x)+2*Real.log 4-(4/3)*S) := by
        apply Real.exp_le_exp.mpr
        have hh := mul_le_mul_of_nonneg_right h4 hS.le
        linarith
      _ = _ := by
        rw [Real.exp_sub,Real.exp_add,mul_comm (4:ℝ),mul_comm (2:ℝ),←Real.rpow_def_of_pos (by positivity : 0< C*Real.log x),
          ←Real.rpow_def_of_pos (by norm_num : (0:ℝ)<4)]
        norm_num
        rw [Real.exp_neg]
        ring
  change S*(totalLoss directDensity _ _ _ L / V)≤_
  rw [div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (hbound.trans hR) hE
      (inv_nonneg.mpr hV.le) (by positivity)) hS.le).trans ?_
  calc
    _ = 16*C^5*Real.log D*(Real.log x)^4*Real.exp (-(4/3)*S) := by
      have he : S*Real.log x=Real.log D := div_mul_cancel₀ _ hlog.ne'
      rw [←he]
      ring
    _ ≤ 16*C^5*Real.log D*(Real.log D)^4*Real.exp (-(4/3)*S) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog.le hLog _) (by positivity)) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
theorem direct_normalized_high {r s D x : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) (hx : 2≤ x) (hxD : x≤ D)
    (hLog : 1≤ Real.log D)
    (even : Bool) (L : List Id) (hL : L.Nodup) (hP : ∀ p∈L,Prime p)
    (hNx : ∀ p∈L,normI p≤ x)
    (hS : 30*(1+Real.log (Real.log D))≤ sieveParam D x) :
    normalizedLoss D x even L≤
      16*(levelConstant r s)^5*Real.exp (-sieveParam D x)/Real.log D := by
  let S := sieveParam D x
  let C := levelConstant r s
  let A := Real.log D
  have hA : 0< A := zero_lt_one.trans_le hLog
  have hC : 0< C := levelConstant_pos ht hr
  have h := direct_normalized_exp ht hn hr hx hxD even L hL hP hNx
  refine h.trans ?_
  apply (le_div_iff₀ hA).mpr
  have he : A^6≤ Real.exp (S/3) := by
    rw [←Real.exp_log (pow_pos hA 6),Real.log_pow]
    apply Real.exp_le_exp.mpr
    nlinarith only [hS,Real.log_nonneg hLog]
  calc
    _ = 16*C^5*Real.exp (-(4/3)*S)*A^6 := by ring
    _ ≤ 16*C^5*Real.exp (-(4/3)*S)*Real.exp (S/3) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by rw [mul_assoc,←Real.exp_add,show -(4/3:ℝ)*S+S/3= -S by ring]

end Zsqrt3Chen.HinzColemanLargeParam

end

section
namespace Zsqrt3Chen.HinzColemanProfileFloor
open HinzColemanProfile HinzColemanDirectWitness HinzColemanDirectCertificate
open HinzColemanGridContraction HinzColemanGridCertificate
open scoped Classical BigOperators

set_option maxHeartbeats 700000 in
theorem grid_exp_floor (i : ℕ) : Real.exp (-(i:ℝ)/30)≤ q^(i/6) := by
  have hq : 0< q := by norm_num [q,ratio]
  have hh : -(1/5:ℝ)≤ Real.log q := by
    have he := Real.one_sub_inv_le_log_of_pos hq
    norm_num [q,ratio] at he ⊢
    exact he
  rw [←Real.rpow_natCast,Real.rpow_def_of_pos hq]
  apply Real.exp_le_exp.mpr
  have hi : (((i/6:ℕ):ℝ)*6)≤(i:ℝ) := by exact_mod_cast Nat.div_mul_le_self i 6
  have hL := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (i/6))
  linarith only [hi,hL]

set_option maxHeartbeats 700000 in
theorem lProfile_positive_floor (i : ℕ) :
    (1/100000:ℝ)*Real.exp (-(i:ℝ)/30)/(2+(i:ℝ)/24)≤ lProfile i := by
  have hden : 1≤2+(i:ℝ)/24 := by linarith [Nat.cast_nonneg (α:=ℝ) i]
  by_cases hi : i< tableSize
  · rw [lProfile,ite_eq_left hi]
    have h := witness_lower_real ⟨i,hi⟩
    have ht : 0≤(101/100:ℝ)*(1/24)*(∑ k∈Finset.Ico i tableSize,uReal k/(1+(k:ℝ)/24)) := by
      unfold uReal
      positivity
    have he : Real.exp (-(i:ℝ)/30)≤1 := Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) i])
    refine (div_le_self (by positivity) hden).trans ?_
    have hc : (1/100000:ℝ)≤(lowerTailCost:ℝ)/massScale := by norm_num [lowerTailCost,massScale]
    exact ((mul_le_mul_of_nonneg_left he (by norm_num)).trans_eq (mul_one _)).trans (hc.trans (by linarith))
  · rw [lProfile,ite_eq_right hi]
    refine (div_le_self (by positivity) hden).trans ?_
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1/100000:ℝ)≤8) (Real.exp_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (grid_exp_floor i) (by norm_num))

set_option maxHeartbeats 700000 in
theorem uProfile_positive_floor (i : ℕ) :
    (1/100000:ℝ)*Real.exp (-(i:ℝ)/30)/(2+(i:ℝ)/24)≤ uProfile i := by
  have hden : 1≤2+(i:ℝ)/24 := by linarith [Nat.cast_nonneg (α:=ℝ) i]
  by_cases hi : i< tableSize
  · rw [uProfile,ite_eq_left hi]
    have h := witness_upper_real ⟨i,hi⟩
    have ht : 0≤(101/100:ℝ)*(1/24)*(∑ j∈Finset.Ico (i-48) tableSize,lReal j/(2+(j:ℝ)/24)) := by
      unfold lReal
      positivity
    have hs : 0≤ seed i := le_max_left _ _
    have he : Real.exp (-(i:ℝ)/30)≤1 := Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) i])
    refine (div_le_self (by positivity) hden).trans ?_
    have hc : (1/100000:ℝ)≤(upperTailCost:ℝ)/massScale := by norm_num [upperTailCost,massScale]
    exact ((mul_le_mul_of_nonneg_left he (by norm_num)).trans_eq (mul_one _)).trans (hc.trans (by linarith))
  · rw [uProfile,ite_eq_right hi,uTail]
    have hq : (0:ℝ)≤ q := by norm_num [q,ratio]
    have hq1 : q≤1 := by norm_num [q,ratio]
    have hpow := pow_le_pow_of_le_one hq hq1 (Nat.sub_le (i/6) 8)
    have hi : ((((i/6-8 : ℕ):ℝ))*6)≤(i:ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_right 6 (Nat.sub_le (i/6) 8)).trans (Nat.div_mul_le_self i 6)
    have hDen : (1-q)*(2+h*((i/6-8 : ℕ):ℝ))≤2+(i:ℝ)/24 := by
      norm_num [q,ratio,h,step]
      linarith
    have hPos : 0<(1-q)*(2+h*((i/6-8 : ℕ):ℝ)) := by
      norm_num [q,ratio,h,step]
      positivity
    have hp : (1/100000:ℝ)≤ tilt*8*h := by norm_num [tilt,h,step]
    exact (div_le_div_of_nonneg_left (by positivity) hPos hDen).trans
      (div_le_div_of_nonneg_right (mul_le_mul hp ((grid_exp_floor i).trans hpow)
        (Real.exp_nonneg _) (by positivity)) hPos.le)

end Zsqrt3Chen.HinzColemanProfileFloor

end

section
namespace Zsqrt3Chen.HinzColemanTailAbsorption
open HinzColemanProfile HinzColemanProfileFloor

set_option maxHeartbeats 380000 in
theorem exponential_tail_floor {H C ε : ℝ} (hH : 1≤ H) (hC : 0≤ C) (hε : 0<ε)
    (hK : 150*C≤ε*(1/100000)*H)
    (i : ℕ) (hi : (i:ℝ)≤24*H) :
    C*Real.exp (-H)≤ε*lProfile i ∧
    C*Real.exp (-H)≤ε*uProfile i := by
  have hH0 := zero_lt_one.trans_le hH
  let δ : ℝ := 1/100000
  have hδ : 0<δ := by norm_num [δ]
  have hExp : H^2/50≤ Real.exp (H/5) := by
    have h := Real.pow_div_factorial_le_exp (H/5) (by positivity) 2
    norm_num at h
    nlinarith only [h]
  have hMaj : C*(2+H)≤ε*δ*Real.exp (H/5) := by
    calc
      _ ≤ C*(3*H) := mul_le_mul_of_nonneg_left (by linarith) hC
      _ ≤ ε*δ*(H^2/50) := by
        have he := mul_le_mul_of_nonneg_right hK (by positivity : 0≤ H/50)
        dsimp only [δ] at *
        nlinarith only [he]
      _ ≤ _ := mul_le_mul_of_nonneg_left hExp (by positivity)
  have he : C*Real.exp (-H)≤ε*δ*Real.exp (-(4/5)*H)/(2+H) := by
    rw [show -H= -(4/5)*H-H/5 by ring,Real.exp_sub,←mul_div_assoc]
    apply (div_le_div_iff₀ (Real.exp_pos _) (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_right hMaj (Real.exp_nonneg (-(4/5)*H))
    linarith only [h]
  have hf : C*Real.exp (-H)≤ε*(δ*Real.exp (-(i:ℝ)/30)/(2+(i:ℝ)/24)) := by
    refine he.trans ?_
    change ε*δ*Real.exp (-(4/5:ℝ)*H)/(2+H)≤_
    have hX : Real.exp (-(4/5:ℝ)*H)≤ Real.exp (-(i:ℝ)/30) :=
      Real.exp_le_exp.mpr (by linarith only [hi])
    have hDen : 2+(i:ℝ)/24≤2+H := by linarith only [hi]
    have hD : 0<2+(i:ℝ)/24 := by positivity
    have hN : 0≤ε*δ*Real.exp (-(i:ℝ)/30) := by positivity
    calc
      _ ≤ (ε*δ)*Real.exp (-(i:ℝ)/30)/(2+H) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by positivity)) (by positivity)
      _ ≤ ε*δ*Real.exp (-(i:ℝ)/30)/(2+(i:ℝ)/24) := div_le_div_of_nonneg_left hN hD hDen
      _ = _ := by ring
  exact ⟨hf.trans (mul_le_mul_of_nonneg_left (lProfile_positive_floor i) hε.le),
         hf.trans (mul_le_mul_of_nonneg_left (uProfile_positive_floor i) hε.le)⟩

end Zsqrt3Chen.HinzColemanTailAbsorption

end

section
namespace Zsqrt3Chen.HinzColemanActualPartition
open HinzColemanExactStep HinzColemanGridGeometry HinzColemanRecursionIntegral HinzColemanPrimeMeasure
open HinzRosserPruning HinzRosserUpperBase HinzSieveTailMass HinzRosserMainRecurrence
open HinzRosserTotalRecurrence HinzSieveFactorialMass HinzIdealRosser
open HinzVaughan HinzDivisorMoment HinzSwitch
open scoped Classical BigOperators

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
abbrev Row := Id×List Id

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
noncomputable def rowSum (L : List Id) (f : Row→ℝ) : ℝ :=
  ((suffixRows L).map f).sum

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem rowSum_add (L : List Id) (f g : Row→ℝ) :
    rowSum L (fun z=> f z+g z)=rowSum L f+rowSum L g :=
  List.sum_map_add

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem rowSum_smul (L : List Id) (f : Row→ℝ) (c : ℝ) :
    rowSum L (fun z=> c*f z)=c*rowSum L f :=
  List.sum_map_mul_left _ _ _

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem rowSum_congr (L : List Id) {f g : Row→ℝ}
    (h : ∀ z∈suffixRows L,f z=g z) :
    rowSum L f=rowSum L g :=
  congrArg List.sum (List.map_congr_left h)

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem rowSum_mono (L : List Id) {f g : Row→ℝ}
    (h : ∀ z∈suffixRows L,f z≤ g z) :
    rowSum L f≤ rowSum L g := by
  have hh (A : List Row) (hA : ∀ z∈A,f z≤ g z) : (A.map f).sum≤(A.map g).sum := by
    induction A with
    | nil => simp
    | cons p A ih =>
      simp only [List.map_cons,List.sum_cons]
      exact add_le_add (hA p List.mem_cons_self) (ih (fun z hz=> hA z (List.mem_cons_of_mem _ hz)))
  exact hh (suffixRows L) h

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem positive_rowMeasure (L : List Id) (hP : ∀ p∈L,Prime p)
    {z : Row} (hz : z∈suffixRows L) : 0≤ suffixMeasure L z := by
  obtain ⟨hp,ht⟩ := suffixRow_mem hz
  have hN := GoldenDirectSieve.ge_two_norm (hP z.1 hp)
  have hCap := GoldenDirectSieve.sieveN_ge z.1
  have hPos := positive_exactMass z.2 (fun p hp=> hP p (ht.subset hp))
  exact div_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith : 0≤ GoldenDirectSieve.sieveN z.1-1)) hPos.le)
    (positive_exactMass L hP).le

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem row_measure_sum (L : List Id) :
    rowSum L (suffixMeasure L)=(1-exactMass directDensity L)/exactMass directDensity L := by
  let V := exactMass directDensity L
  have he (A : List Id) : ((suffixRows A).map (fun z=> directDensity z.1*exactMass directDensity z.2)).sum =
      primeTailMass directDensity A := by
    induction A with
    | nil => rfl
    | cons p A ih => simp only [suffixRows,List.map_cons,List.sum_cons,ih,primeTailMass]
  have hf (A : List Id) :
      ((suffixRows A).map (fun z=>(directDensity z.1*exactMass directDensity z.2)/V)).sum =
      (((suffixRows A).map (fun z=> directDensity z.1*exactMass directDensity z.2)).sum)/V := by
    induction A with
    | nil => simp [suffixRows]
    | cons p A ih => simp only [suffixRows,List.map_cons,List.sum_cons,ih,add_div]
  change ((suffixRows L).map (fun z=> directDensity z.1*exactMass directDensity z.2/V)).sum = (1-V)/V
  rw [hf,he,primeTailMass_telescope]

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
noncomputable def parentBase (even : Bool) : ℝ := if even then 2 else 1
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
noncomputable def cellBase (even : Bool) : ℝ := if even then 2 else 3
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
noncomputable def cellNode (even : Bool) (j : ℕ) : ℝ := cellBase even+(j:ℝ)/24
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
noncomputable def meshIndex (even : Bool) (s : ℝ) : ℕ := ⌊24*(s-parentBase even)⌋₊
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
noncomputable def childCell (even : Bool) (s : ℝ) : ℕ := ⌊24*(s-cellBase even)⌋₊

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem childBase_succ (even : Bool) : cellBase even=parentBase (!even)+1 := by
  cases even <;> norm_num [cellBase,parentBase]

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem child_index_exact (even : Bool) {D p : ℝ} (hD : 0< D) (hp : 1< p) :
    meshIndex (!even) (sieveParam (D/p) p) = childCell even (sieveParam D p) := by
  rw [←sieveParam_child hD hp,meshIndex,childCell,childBase_succ]
  congr 2
  ring

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem stop_iff (D : ℝ) (p : Id) (hD : 1< D) (hp : Prime p) :
    normStop idealSize D p p=true ↔ sieveParam D (normI p)<3 := by
  have hp1 : 1< normI p := (by norm_num : (1:ℝ)<2).trans_le (GoldenDirectSieve.ge_two_norm hp)
  have hN0 := zero_lt_one.trans hp1
  have hD0 := zero_lt_one.trans hD
  have hNp := Real.log_pos hp1
  simp only [normStop,decide_eq_true_eq]
  change D< normI p*(normI p)^2 ↔ Real.log D/Real.log (normI p)<3
  rw [div_lt_iff₀ hNp,show normI p*(normI p)^2=(normI p)^3 by ring]
  have hh : Real.log ((normI p)^3)=3*Real.log (normI p) := by rw [Real.log_pow]; norm_num
  rw [←hh]
  exact (Real.log_lt_log_iff hD0 (pow_pos hN0 _)).symm

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem continuation_of_domain (even : Bool) {D : ℝ} (hD : 1< D) {p : Id} (hp : Prime p)
    (hv : cellBase even≤ sieveParam D (normI p)) :
    (even || !(normStop idealSize D p p))=true := by
  cases even
  · have hh : ¬normStop idealSize D p p=true := fun h=>
      (not_lt_of_ge hv) ((stop_iff D p hD hp).mp h)
    cases he : normStop idealSize D p p <;> simp_all
  · rfl

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem continuation_child_bounds (even : Bool) {D : ℝ} (hD : 1< D) {p : Id} (hp : Prime p)
    (hv : cellBase even≤ sieveParam D (normI p)) :
    parentBase (!even)≤ sieveParam (D/normI p) (normI p) ∧
      Real.log D/2≤ Real.log (D/normI p) ∧ 1< D/normI p := by
  have hp1 : 1< normI p := (by norm_num : (1:ℝ)<2).trans_le (GoldenDirectSieve.ge_two_norm hp)
  have h := child_level_bounds hD hp1 (show 1< cellBase even by cases even <;> norm_num [cellBase]) hv
  refine ⟨?_,?_,h.2.2⟩
  · have hh := h.1
    cases even <;> norm_num [cellBase,parentBase] at hh ⊢ <;> linarith
  · refine le_trans ?_ h.2.1
    have hlog := Real.log_nonneg hD.le
    cases even <;> norm_num [cellBase] <;> linarith

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem row_early_mass (L : List Id) (y : ℝ) :
    ((suffixRows L).map (fun z=> if y< normI z.1 then
      directDensity z.1*exactMass directDensity z.2 else 0)).sum =
      upperMass idealNatNorm directDensity y L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [suffixRows,List.map_cons,List.sum_cons,upperMass,ih]
    rfl

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
noncomputable def stopPart (D x : ℝ) (even : Bool) (L : List Id) : ℝ :=
  if even then 0 else
    sieveParam D x*(lossAtLength directDensity (normStop idealSize D) false 1 L 1/
      exactMass directDensity L)

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem upper_stop_is_rowSum (D x : ℝ) (hD : 1< D) (L : List Id) (hP : ∀ p∈L,Prime p) :
    stopPart D x false L =
      sieveParam D x*rowSum L (fun z=> if sieveParam D (normI z.1)<3 then suffixMeasure L z else 0) := by
  let Y := D^(1/3:ℝ)
  have hD0 := zero_lt_one.trans hD
  have hY : 1< Y := Real.one_lt_rpow hD (by norm_num)
  have h3 : Y^3=D := by
    unfold Y
    rw [←Real.rpow_natCast,←Real.rpow_mul hD0.le]
    norm_num
  have he (z : Row) (hz : z∈suffixRows L) :
      (sieveParam D (normI z.1)<3) ↔ Y< normI z.1 := by
    rw [←stop_iff D z.1 hD (hP z.1 (suffixRow_mem hz).1),normStop,decide_eq_true_eq]
    change D< normI z.1*(normI z.1)^2 ↔ Y< normI z.1
    rw [←h3,show normI z.1*(normI z.1)^2=(normI z.1)^3 by ring]
    exact pow_lt_pow_iff_left₀ (zero_lt_one.trans hY).le (Nat.cast_nonneg _) (by decide)
  have hh (A : List Id) :
      ((suffixRows A).map (fun z=> if Y< normI z.1 then suffixMeasure L z else 0)).sum =
        upperMass idealNatNorm directDensity Y A/exactMass directDensity L := by
    induction A with
    | nil => simp [suffixRows,upperMass]
    | cons p A ih =>
      simp only [suffixRows,List.map_cons,List.sum_cons,upperMass,ih,add_div]
      change (if Y< normI p then suffixMeasure L (p,A) else 0)+_ =
        (if Y< normI p then directDensity p*exactMass directDensity A else 0)/_+_
      by_cases hp : Y< normI p <;> simp [hp,suffixMeasure]
  unfold stopPart
  dsimp
  rw [←h3,upper_one_loss_eq_upperMass _ _ (by linarith)]
  congr 1
  refine (hh L).symm.trans ?_
  apply rowSum_congr
  intro z hz
  rw [h3]
  by_cases hs : Y< normI z.1
  · simp [hs,(he z hz).mpr hs]
  · have hn : ¬sieveParam D (normI z.1)<3 := fun h=> hs ((he z hz).mp h)
    simp [hs,hn]

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem normalizedLoss_continue_split (D x : ℝ) (even : Bool) (hD : 1< D)
    (L : List Id) (hP : ∀ p∈L,Prime p)
    (hbase : parentBase even≤ sieveParam D x)
    (hNx : ∀ p∈L,normI p≤ x) :
    normalizedLoss D x even L =
      stopPart D x even L +
        sieveParam D x*rowSum L (fun z=>
          if cellBase even≤ sieveParam D (normI z.1) then
            suffixMeasure L z*childNormalized D even z.1 z.2 else 0) := by
  rw [normalizedLoss_exact_step D x even L hP]
  change rowSum L _ = _
  rw [←rowSum_smul]
  cases even
  · rw [upper_stop_is_rowSum D x hD L hP,←rowSum_smul,←rowSum_add]
    apply rowSum_congr
    intro z hz
    by_cases he : sieveParam D (normI z.1)<3
    · have hb := (stop_iff D z.1 hD (hP z.1 (suffixRow_mem hz).1)).mpr he
      rw [childNormalized_breach D z.1 z.2 (fun p hp=> hP p ((suffixRow_mem hz).2.subset hp)) hb]
      simp [he,cellBase,not_le_of_gt he]
    · simp [he,cellBase,le_of_not_gt he,mul_assoc]
  · simp only [stopPart,ite_true,zero_add]
    apply rowSum_congr
    intro z hz
    have hN := GoldenDirectSieve.ge_two_norm (hP z.1 (suffixRow_mem hz).1)
    have hb : 2≤ sieveParam D x := hbase
    have hg := hb.trans (sieveParam_antitone hD (by linarith : 1< normI z.1)
      (hNx z.1 (suffixRow_mem hz).1))
    simp [cellBase,hg,mul_assoc]

end Zsqrt3Chen.HinzColemanActualPartition

end

section
namespace Zsqrt3Chen.HinzColemanActualCells
open HinzColemanActualPartition HinzColemanExactStep HinzColemanGridGeometry
open HinzColemanRecursionIntegral HinzColemanCell HinzSieveDimensionOne HinzColemanInductionSlack
open HinzVaughan HinzDivisorMoment
open scoped Classical BigOperators

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
theorem childCell_start (even : Bool) (s : ℝ) :
    childCell even s = if even then meshIndex even s else meshIndex even s-48 := by
  cases even
  · change ⌊24*(s-3)⌋₊=⌊24*(s-1)⌋₊-48
    rw [show (24:ℝ)*(s-3)=24*(s-1)-(48:ℕ) by norm_num; ring]
    exact Nat.floor_sub_natCast _ _
  · rfl

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
theorem childCell_iff (even : Bool) {v : ℝ} (hv : cellBase even≤ v) (j : ℕ) :
    childCell even v=j ↔ cellNode even j≤ v ∧ v< cellNode even (j+1) := by
  unfold childCell cellNode
  rw [Nat.floor_eq_iff (mul_nonneg (by norm_num) (sub_nonneg.mpr hv))]
  push_cast
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
theorem cellNode_pos (even : Bool) (j : ℕ) : 0< cellNode even j := by
  cases even <;> simp [cellNode,cellBase] <;> positivity

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
theorem cellNode_succ (even : Bool) (j : ℕ) : cellNode even (j+1)=cellNode even j+1/24 := by
  unfold cellNode
  push_cast
  ring

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
theorem sieveParam_anti_strict {D y x : ℝ} (hD : 1< D) (hy : 1< y) (hyx : y< x) :
    sieveParam D x< sieveParam D y := by
  unfold sieveParam
  exact div_lt_div_of_pos_left (Real.log_pos hD) (Real.log_pos hy)
    (Real.log_lt_log (zero_lt_one.trans hy) hyx)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
theorem reciprocal_norm_cell_iff {D u v p : ℝ} (hD : 1< D) (hu : 0< u) (huv : u< v)
    (hp : 1< p) :
    (D^(v⁻¹)< p ∧ p≤ D^(u⁻¹)) ↔ (u≤ sieveParam D p ∧ sieveParam D p< v) := by
  constructor
  · rintro ⟨ha,hb⟩
    exact reciprocal_norm_cell hD hu huv ha hb
  · rintro ⟨ha,hb⟩
    have hv := hu.trans huv
    have ha1 : 1< D^(v⁻¹) := Real.one_lt_rpow hD (inv_pos.mpr hv)
    have hb1 : 1< D^(u⁻¹) := Real.one_lt_rpow hD (inv_pos.mpr hu)
    refine ⟨lt_of_not_ge ?_,le_of_not_gt ?_⟩
    · intro hpa
      exact (not_lt_of_ge ((sieveParam_power_exact hD hv).symm.trans_le
        (sieveParam_antitone hD hp hpa))) hb
    · intro hbp
      exact (not_lt_of_ge ha) ((sieveParam_anti_strict hD hb1 hbp).trans_eq
        (sieveParam_power_exact hD hu))

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
theorem normCell_iff_index {D : ℝ} (hD : 1< D) (even : Bool) (j : ℕ) {p : ℝ} (hp : 1< p) :
    (D^((cellNode even (j+1))⁻¹)< p ∧ p≤ D^((cellNode even j)⁻¹)) ↔
      (cellBase even≤ sieveParam D p ∧ childCell even (sieveParam D p)=j) := by
  have hx := cellNode_pos even j
  have hy : cellNode even j< cellNode even (j+1) := by rw [cellNode_succ]; linarith
  rw [reciprocal_norm_cell_iff hD hx hy hp]
  constructor
  · intro ⟨h1,h2⟩
    have h0 : cellBase even≤ sieveParam D p := (show cellBase even≤ cellNode even j by
      unfold cellNode; linarith [Nat.cast_nonneg (α:=ℝ) j]).trans h1
    exact ⟨h0,(childCell_iff even h0 j).mpr ⟨h1,h2⟩⟩
  · rintro ⟨h0,hj⟩
    exact (childCell_iff even h0 j).mp hj

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
noncomputable def scaledCellRows (D x : ℝ) (even : Bool) (j : ℕ) (L : List Id) (F : Row→ℝ) : ℝ :=
  sieveParam D x*rowSum L (fun z=>
    if cellBase even≤ sieveParam D (normI z.1) ∧ childCell even (sieveParam D (normI z.1))=j
    then suffixMeasure L z*F z else 0)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
noncomputable def scaledFarRows (D x : ℝ) (even : Bool) (N : ℕ) (L : List Id) (F : Row→ℝ) : ℝ :=
  sieveParam D x*rowSum L (fun z=>
    if cellBase even≤ sieveParam D (normI z.1) ∧ N≤ childCell even (sieveParam D (normI z.1))
    then suffixMeasure L z*F z else 0)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
theorem rowSum_finset {α : Type*} (L : List Id) (A : Finset α) (F : α→Row→ℝ) :
    rowSum L (fun z=>∑ i∈A,F i z)=∑ i∈A,rowSum L (F i) := by
  induction A using Finset.induction_on with
  | empty => simp [rowSum]
  | insert j A hj ih =>
    simp only [Finset.sum_insert hj,rowSum_add,ih]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
theorem normalizedLoss_grid_decomp (D x : ℝ) (even : Bool) (hD : 1< D)
    (L : List Id) (hP : ∀ p∈L,Prime p) (hbase : parentBase even≤ sieveParam D x)
    (hNx : ∀ p∈L,normI p≤ x) (N : ℕ) :
    let i := childCell even (sieveParam D x)
    let F := fun z : Row=> childNormalized D even z.1 z.2
    normalizedLoss D x even L =
      stopPart D x even L+(∑ j∈Finset.Ico i N,scaledCellRows D x even j L F)+
        scaledFarRows D x even N L F := by
  let i := childCell even (sieveParam D x)
  let F := fun z : Row=> childNormalized D even z.1 z.2
  let C (j : ℕ) (z : Row) :=
    if cellBase even≤ sieveParam D (normI z.1) ∧ childCell even (sieveParam D (normI z.1))=j
    then suffixMeasure L z*F z else 0
  let T (z : Row) :=
    if cellBase even≤ sieveParam D (normI z.1) ∧ N≤ childCell even (sieveParam D (normI z.1))
    then suffixMeasure L z*F z else 0
  change normalizedLoss D x even L = stopPart D x even L+
    (∑ j∈Finset.Ico i N,sieveParam D x*rowSum L (C j))+sieveParam D x*rowSum L T
  rw [normalizedLoss_continue_split D x even hD L hP hbase hNx,←Finset.mul_sum,←rowSum_finset,
    (add_assoc),←mul_add,←rowSum_add]
  congr 2
  refine rowSum_congr L fun z hz=>?_
  have hn := GoldenDirectSieve.ge_two_norm (hP z.1 (suffixRow_mem hz).1)
  have hm := sieveParam_antitone hD (by linarith : 1< normI z.1) (hNx z.1 (suffixRow_mem hz).1)
  have hj : i≤ childCell even (sieveParam D (normI z.1)) := by
    unfold i childCell
    apply Nat.floor_mono
    linarith
  dsimp only [C,T,F]
  by_cases ha : cellBase even≤ sieveParam D (normI z.1)
  · simp only [ha,true_and,ite_eq_left]
    rw [Finset.sum_ite_eq]
    by_cases ht : N≤ childCell even (sieveParam D (normI z.1))
    · simp [ht,Finset.mem_Ico,hj,not_lt_of_ge ht]
    · simp [ht,Finset.mem_Ico,hj,lt_of_not_ge ht]
  · simp [ha]


set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
theorem scaledCellRows_bound {r s D x E M : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (even : Bool) (j : ℕ) (L : List Id) (hL : L.Nodup)
    (hord : L.Pairwise (fun p q=> normI q≤ normI p)) (hP : ∀ p∈L,Prime p)
    (hNx : ∀ p∈L,normI p≤ x) (hD : 1< D) (hx : 1< x)
    (hY : 2< D^((cellNode even (j+1))⁻¹)) (hM : 0≤ M)
    (hcell : ∀ {u v : ℝ},1≤ u → u≤ v → v-u≤1/24 → v≤ cellNode even (j+1) →
      (1+sieveDensityConstant r s*u/Real.log D)*
         (v-u+sieveDensityConstant r s*v^2/Real.log D)≤ E)
    (hE : 0≤ E) (F : Row→ℝ)
    (hF : ∀ z∈suffixRows L,cellBase even≤ sieveParam D (normI z.1) →
          childCell even (sieveParam D (normI z.1))=j → F z≤ M) :
    scaledCellRows D x even j L F≤ M*E := by
  let a := D^((cellNode even (j+1))⁻¹)
  let b := min x (D^((cellNode even j)⁻¹))
  have hNx' (z : Row) (hz : z∈suffixRows L) : 1< normI z.1 :=
    (by norm_num : (1:ℝ)<2).trans_le (GoldenDirectSieve.ge_two_norm (hP z.1 (suffixRow_mem hz).1))
  have he (z : Row) (hz : z∈suffixRows L) :
      (cellBase even≤ sieveParam D (normI z.1) ∧ childCell even (sieveParam D (normI z.1))=j) ↔
      (a< normI z.1 ∧ normI z.1≤ b) := by
    rw [←normCell_iff_index hD even j (hNx' z hz)]
    simp only [a,b,le_min_iff]
    exact ⟨fun h=>⟨h.1,hNx z.1 (suffixRow_mem hz).1,h.2⟩,fun h=>⟨h.1,h.2.2⟩⟩
  unfold scaledCellRows
  have eSum :
      rowSum L (fun z=> if cellBase even≤ sieveParam D (normI z.1) ∧
         childCell even (sieveParam D (normI z.1))=j then suffixMeasure L z*F z else 0) =
      rowSum L (fun z=> if a< normI z.1 ∧ normI z.1≤ b then suffixMeasure L z*F z else 0) := by
    apply rowSum_congr
    intro z hz
    simp only [he z hz]
  rw [eSum]
  by_cases hab : a≤ b
  · have hb1 : 1< b := (by linarith : 1< a).trans_le hab
    have huv := sieveParam_antitone hD (by linarith : 1< a) hab
    have hbU : cellNode even j≤ sieveParam D b :=
      (sieveParam_power_exact hD (cellNode_pos even j)).symm.trans_le
        (sieveParam_antitone hD hb1 (min_le_right _ _))
    have haU : sieveParam D a=cellNode even (j+1) :=
      sieveParam_power_exact hD (cellNode_pos even (j+1))
    have hu1 : 1≤ sieveParam D b := by
      have hn' : 1≤ cellNode even j := by cases even <;> simp [cellNode,cellBase] <;> linarith [Nat.cast_nonneg (α:=ℝ) j]
      exact hn'.trans hbU
    have hW : sieveParam D a-sieveParam D b≤1/24 := by rw [haU,cellNode_succ]; linarith
    exact (actual_child_cell_bound ht hn hr L hL hord hP hNx hY hab (min_le_left _ _) hD hM F
      (fun z hz ha hb=> let h := (he z hz).mpr ⟨ha,hb⟩; hF z hz h.1 h.2)).trans
      (mul_le_mul_of_nonneg_left (hcell hu1 huv hW haU.le) hM)
  · have hz : rowSum L (fun z=> if a< normI z.1 ∧ normI z.1≤ b then suffixMeasure L z*F z else 0)=0 := by
      calc
        _ = rowSum L (fun _=>0) := rowSum_congr L (fun z _=> ite_eq_right (fun h=> hab (h.1.le.trans h.2)))
        _ = _ := by simp [rowSum]
    rw [hz,mul_zero]
    exact mul_nonneg hM hE

end Zsqrt3Chen.HinzColemanActualCells

end

section
namespace Zsqrt3Chen.HinzWeightedFinalBridge
open Filter GoldenTypeI GoldenDirectSieve HinzVaughan HinzDivisorMoment
open scoped Topology

theorem paper_cutoff_normalized_uniform :
    ∀ᶠ x : ℝ in atTop, 1< x ∧ ∀ q : Id,1≤ normI q → normI q≤ x^(1/3:ℝ) →
      5-10*(Real.log (normI q)/Real.log x)-1/24 ≤
        Real.log (lemma2Cutoff x 147 q)/Real.log (lemma2PaperZ x) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop ((141120:ℝ)^2))] with x hx hLog
  refine ⟨hx,?_⟩
  intro q hq hqx
  let L := Real.log x
  let P := normI q
  let t := Real.sqrt x/P
  have hx0 := zero_lt_one.trans hx
  have hL := Real.log_pos hx
  have hP := zero_lt_one.trans_le hq
  have ht := div_pos (Real.sqrt_pos.mpr hx0) hP
  have hs : Real.log (Real.sqrt x)=L/2 := by
    rw [Real.sqrt_eq_rpow,Real.log_rpow hx0]
    unfold L
    ring
  have htLog : Real.log t=L/2-Real.log P := by
    unfold t
    rw [Real.log_div (Real.sqrt_pos.mpr hx0).ne' hP.ne',hs]
  have hPlog : Real.log P≤ L/3 := by
    have hh := Real.log_le_log hP hqx
    rw [Real.log_rpow hx0] at hh
    unfold L
    linarith
  have htl : 0< Real.log t := by rw [htLog]; linarith [hPlog,hL]
  have htlU : Real.log t≤ L := by rw [htLog]; linarith [Real.log_nonneg hq,hL]
  have hloglog := Real.log_le_log htl htlU
  rw [htLog] at hloglog
  have hLog' : 294*Real.log L≤ L/240 := by
    have hsqrt : (141120:ℝ)≤ Real.sqrt L := Real.le_sqrt_of_sq_le hLog
    have hlog2 : Real.log L≤2*Real.sqrt L := by
      have hh := Real.log_le_rpow_div hL.le (by norm_num : (0:ℝ)<1/2)
      rw [←Real.sqrt_eq_rpow] at hh
      linarith
    have hh := mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg L)
    nlinarith only [hlog2,hh,Real.sq_sqrt hL.le]
  have hCut : t*(Real.log t)^(-(2*(147:ℝ)))≤ lemma2Cutoff x 147 q := le_max_right _ _
  have hCt : 0< t*(Real.log t)^(-(2*(147:ℝ))) := mul_pos ht (Real.rpow_pos_of_pos htl _)
  have hh := Real.log_le_log hCt hCut
  rw [Real.log_mul ht.ne' (Real.rpow_pos_of_pos htl _).ne',Real.log_rpow htl,htLog] at hh
  have hlogM : L/2-Real.log P-L/240≤ Real.log (lemma2Cutoff x 147 q) := by
    nlinarith only [hh,hloglog,hLog']
  have hZ : Real.log (lemma2PaperZ x)=L/10 := by unfold lemma2PaperZ L; rw [Real.log_rpow hx0]; ring
  rw [hZ]
  apply (le_div_iff₀ (by positivity : 0< L/10)).mpr
  have he : (5-10*(Real.log P/L)-1/24)*(L/10)=L/2-Real.log P-L/240 := by
    field_simp [show L≠0 from hL.ne'] <;> ring
  change (5-10*(Real.log P/L)-1/24)*(L/10)≤_
  rwa [he]

theorem paper_cutoff_normalized_two_sided :
    ∀ᶠ x : ℝ in atTop, 1< x ∧ ∀ q : Id,1≤ normI q → normI q≤ x^(1/3:ℝ) →
      let z := lemma2PaperZ x
      let D := lemma2Cutoff x 147 q
      let S := 5-10*(Real.log (normI q)/Real.log x)
      1< z ∧ z≤ D ∧ Real.log x/7≤ Real.log D ∧
        S-1/24≤ Real.log D/Real.log z ∧ Real.log D/Real.log z≤ S := by
  filter_upwards [paper_cutoff_normalized_uniform,Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (6:ℝ))] with x ⟨hx,hLow⟩ hLog
  refine ⟨hx,?_⟩
  intro q hq hqx
  let L := Real.log x
  let P := normI q
  let z := lemma2PaperZ x
  let D := lemma2Cutoff x 147 q
  let S := 5-10*(Real.log P/L)
  let t := Real.sqrt x/P
  have hx0 := zero_lt_one.trans hx
  have hP := zero_lt_one.trans_le hq
  have hL : 0< L := Real.log_pos hx
  have ht := div_pos (Real.sqrt_pos.mpr hx0) hP
  have hs : Real.log (Real.sqrt x)=L/2 := by
    rw [Real.sqrt_eq_rpow,Real.log_rpow hx0]
    unfold L
    ring
  have htLog : Real.log t=L/2-Real.log P := by unfold t; rw [Real.log_div (Real.sqrt_pos.mpr hx0).ne' hP.ne',hs]
  have hPlog : Real.log P≤ L/3 := by
    have hh := Real.log_le_log hP hqx
    rw [Real.log_rpow hx0] at hh
    unfold L
    linarith
  have htl : 1≤ Real.log t := by rw [htLog]; linarith
  have ht1 : 1≤ t := (Real.log_le_log_iff zero_lt_one ht).mp (by simp; linarith)
  have hD : D≤ t := by
    unfold D lemma2Cutoff
    exact max_le ht1 (mul_le_of_le_one_right ht.le
      (Real.rpow_le_one_of_one_le_of_nonpos htl (by norm_num)))
  have hDpos : 0< D := zero_lt_one.trans_le (le_max_left _ _)
  have hdU := Real.log_le_log hDpos hD
  rw [htLog] at hdU
  have hZ : Real.log z=L/10 := by unfold z lemma2PaperZ L; rw [Real.log_rpow hx0]; ring
  have hz1 : 1< z := Real.one_lt_rpow hx (by norm_num)
  have hzL : 0< Real.log z := Real.log_pos hz1
  have hu : Real.log D/Real.log z≤ S := by
    rw [hZ]
    apply (div_le_iff₀ (by positivity : 0< L/10)).mpr
    have he : S*(L/10)=L/2-Real.log P := by unfold S; field_simp [hL.ne'] <;> ring
    exact hdU.trans_eq he.symm
  have hl := hLow q hq hqx
  have hLogD : L/7≤ Real.log D := by
    change S-1/24≤ Real.log D/Real.log z at hl
    rw [hZ] at hl
    have h := (le_div_iff₀ (by positivity : 0< L/10)).mp hl
    have he : (S-1/24)*(L/10)=L/2-Real.log P-L/240 := by unfold S; field_simp [hL.ne'] <;> ring
    rw [he] at h
    linarith only [h,hPlog,hL]
  have hzD : z≤ D := (Real.log_le_log_iff (zero_lt_one.trans hz1) hDpos).mp (by
    rw [hZ]
    linarith [hLogD,hL])
  exact ⟨hz1,hzD,hLogD,hLow q hq hqx,hu⟩

end Zsqrt3Chen.HinzWeightedFinalBridge

end

section
namespace Zsqrt3Chen.HinzColemanPointwiseTable
open HinzColemanDirectCertificate HinzColemanDirectWitness HinzColemanProfile HinzColemanActualPartition

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1200000 in
theorem upper_finite_adjacent : ∀ i : Fin 72, U ((i:ℕ)+1)≤ U i := by decide +kernel

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1200000 in
theorem upper_finite_antitone {i k : ℕ} (hik : i≤ k) (hk : k≤72) : uReal k≤ uReal i := by
  have h : U k≤ U i := by
    induction k, hik using Nat.le_induction with
    | base => exact le_rfl
    | succ k hki ih =>
      have hk' : k<72 := by omega
      exact (upper_finite_adjacent ⟨k,hk'⟩).trans (ih (by omega))
  unfold uReal
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num [massScale])

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1200000 in
theorem edge_pointwise_score {v s : ℝ}
    (hv₁ : (5:ℝ)/3< v) (hv₂ : v<4) (hs₁ : v-1/24≤ s) (hs₂ : s≤ v) :
    let i := ⌊24*(v-1)⌋₊
    16≤ i ∧ i<72 ∧
      uProfile (meshIndex false s)/s≤ uReal (i-1)/(1+((i-1:ℕ):ℝ)/24) := by
  let i := ⌊24*(v-1)⌋₊
  let k := meshIndex false s
  have hs0 : 1< s := by linarith
  have hvi : (i:ℝ)≤24*(v-1) := Nat.floor_le (by linarith)
  have hi₁ : 16≤ i := Nat.le_floor (by norm_num; linarith)
  have hi₂ : i<72 := by
    by_contra! hh
    have hf : (72:ℝ)≤ i := by exact_mod_cast hh
    linarith
  have hK : k=⌊24*(s-1)⌋₊ := rfl
  have hkLe : (k:ℝ)≤24*(s-1) := hK ▸ Nat.floor_le (by linarith)
  have hk₀ : k≤72 := by
    by_contra! hh
    have hf : (72:ℝ)≤ k := by exact_mod_cast hh.le
    linarith
  have hiCast : ((i-1:ℕ):ℝ)=(i:ℝ)-1 := Nat.cast_sub (by omega)
  have hk₁ : i-1≤ k := by
    rw [hK]
    apply Nat.le_floor
    rw [hiCast]
    linarith
  have hDen : 1+((i-1:ℕ):ℝ)/24≤ s := by rw [hiCast]; linarith
  have hDen0 : 0<1+((i-1:ℕ):ℝ)/24 := by positivity
  have hkTable : k< tableSize := by unfold tableSize; omega
  refine ⟨hi₁,hi₂,?_⟩
  change uProfile k/s≤_
  rw [uProfile,if_pos hkTable]
  have hU : 0≤ uReal (i-1) := by unfold uReal; positivity
  exact (div_le_div_of_nonneg_right (upper_finite_antitone hk₁ hk₀) (by linarith)).trans
    (div_le_div_of_nonneg_left hU hDen0 hDen)

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1200000 in
theorem top_pointwise_score {s : ℝ} (hs₁ : 5-1/24≤ s) (hs₂ : s≤5) :
    lProfile (meshIndex true s)/s≤ lReal 71/(5-1/24) := by
  let k := meshIndex true s
  have hK : k=⌊24*(s-2)⌋₊ := rfl
  have hk₁ : 71≤ k := by rw [hK]; exact Nat.le_floor (by norm_num; linarith)
  have hk₂ : k≤72 := by
    have hh : (k:ℝ)≤24*(s-2) := hK ▸ Nat.floor_le (by linarith)
    by_contra! h
    have h' : (73:ℝ)≤ k := by exact_mod_cast h
    linarith
  have hkTable : k< tableSize := by unfold tableSize; omega
  have hVal : lReal k≤ lReal 71 := by
    have hk : k=71 ∨ k=72 := by omega
    rcases hk with hk | hk
    · rw [hk]
    · rw [hk]
      unfold lReal
      have hh : L 72≤ L 71 := by decide +kernel
      exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (by norm_num [massScale])
  change lProfile k/s≤_
  rw [lProfile,if_pos hkTable]
  have hS : 0≤ s := by linarith
  have hV : 0≤ lReal 71 := by unfold lReal; positivity
  exact (div_le_div_of_nonneg_right hVal hS).trans
    (div_le_div_of_nonneg_left hV (by norm_num) hs₁)

end Zsqrt3Chen.HinzColemanPointwiseTable

end
