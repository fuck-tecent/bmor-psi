import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part089
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part042
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part086
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part026
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part088

section
namespace GoldbachDot.HinzColemanUpperStop
open HinzRosserPruning HinzRosserUpperBase HinzSieveTailMass HinzRosserMainRecurrence
open HinzSieveDimensionOne HinzColemanRecursionIntegral HinzColemanPrimeMeasure HinzIdealRosser
open HinzSieveFactorialMass HinzVaughan HinzDivisorMoment HinzSwitch
open scoped Classical BigOperators

set_option maxHeartbeats 650000 in
theorem actual_upper_stop_seed {r s D x : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hD : 8<D) (hx : 1<x)
    (L : List Id) (hL : L.Nodup) (hord : L.Pairwise (fun p q=>normI q≤normI p))
    (hP : ∀ p∈L,Prime p) (hNx : ∀ p∈L,normI p≤x) :
    let S := sieveParam D x
    S*(lossAtLength directDensity (normStop idealSize D) false 1 L 1/
      exactMass directDensity L)≤
      max 0 (3-S)+9*sieveDensityConstant r s/Real.log D := by
  let Y := D^(1/3:ℝ)
  let S := sieveParam D x
  let K := sieveDensityConstant r s
  have hD1 : 1<D := by linarith
  have hD0 := zero_lt_one.trans hD1
  have hLog := Real.log_pos hD1
  have hxLog := Real.log_pos hx
  have hS : 0<S := sieveParam_pos hD1 hx
  have hY : 2<Y := by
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
  have hK : 0≤K := by
    dsimp [K,sieveDensityConstant]
    have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    have hc := HinzMertensSecond.mertensC_nonneg ht hr
    exact mul_nonneg h2.le
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (div_nonneg (by linarith) h2.le)))
  by_cases hyx : Y≤x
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
    have hw : ∀ p∈L,(idealNatNorm p:ℝ)≤Y := fun p hp=>(hNx p hp).trans hyx'
    rw [upperMass_zero _ _ L Y hw]
    simp only [zero_div,mul_zero]
    rw [h3]
    exact add_nonneg (le_max_left _ _) (div_nonneg (mul_nonneg (by norm_num) hK) hLog.le)

end GoldbachDot.HinzColemanUpperStop

end

section
namespace GoldbachDot.HinzColemanInductionSlack
open HinzSwitch Filter
open scoped Topology

 

set_option maxHeartbeats 600000 in
set_option maxRecDepth 3500 in
theorem grid_slack_for_induction {K h S : ℝ} (hK : 0≤K) (hh : 0<h) (hh1 : h≤1) (_hS : 0<S) :
    ∃ D₀ : ℝ, 1<D₀ ∧ ∀ D≥D₀, ∀ {u v : ℝ},
      1≤u → u≤v → v-u≤h → v≤S*(1+Real.log (Real.log D)) →
      (1+K*u/Real.log D)*(v-u+K*v^2/Real.log D)≤(1001/1000:ℝ)*h := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp
    (switch_eventually_log_pow_le 2 (by norm_num : (0:ℝ)<1/2))
  let R := max 1 (3000*K*S^2/h)
  let D₀ := Real.exp (max X (R^2))
  have hR : 1≤R := le_max_left _ _
  have hD₀ : 1<D₀ := by
    unfold D₀
    apply Real.one_lt_exp_iff.mpr
    exact (pow_pos (zero_lt_one.trans_le hR) 2).trans_le (le_max_right _ _)
  refine ⟨D₀,hD₀,?_⟩
  intro D hD u v hu huv hw hv
  let T := Real.log D
  have hT : max X (R^2)≤T := by
    simpa only [D₀,Real.log_exp,T] using Real.log_le_log (Real.exp_pos (max X (R^2))) hD
  have hTR : R^2≤T := (le_max_right _ _).trans hT
  have hR0 := zero_lt_one.trans_le hR
  have hT0 := (sq_pos_of_pos hR0).trans_le hTR
  have hTv : (1+Real.log T)^2≤Real.sqrt T := by
    rw [Real.sqrt_eq_rpow]
    exact hX T ((le_max_left _ _).trans hT)
  have hRS : R≤Real.sqrt T := Real.le_sqrt_of_sq_le hTR
  have hv1 := hu.trans huv
  have hvc : v^2≤S^2*Real.sqrt T := by
    exact (pow_le_pow_left₀ (zero_le_one.trans hv1) hv 2).trans
      (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hTv (sq_nonneg _))
  have hPc : K*S^2≤(h/3000)*Real.sqrt T := by
    have hk := (div_le_iff₀ hh).mp ((le_max_right 1 (3000*K*S^2/h)).trans hRS)
    nlinarith only [hk]
  have he : K*v^2/T≤h/3000 := by
    apply (div_le_iff₀ hT0).mpr
    calc
      _ ≤ K*(S^2*Real.sqrt T) := mul_le_mul_of_nonneg_left hvc hK
      _ = (K*S^2)*Real.sqrt T := by ring
      _ ≤ (h/3000)*Real.sqrt T*Real.sqrt T := mul_le_mul_of_nonneg_right hPc (Real.sqrt_nonneg _)
      _ = _ := by rw [mul_assoc,←pow_two,Real.sq_sqrt hT0.le]
  have h1 : K*u/T≤h/3000 := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (huv.trans ?_) hK) hT0.le).trans he
    exact le_self_pow₀ hv1 (by decide : (2:ℕ)≠0)
  calc
    _ ≤ (1+h/3000)*(h+h/3000) := mul_le_mul (add_le_add le_rfl h1) (add_le_add hw he)
      (by positivity [sub_nonneg.mpr huv]) (by positivity)
    _ ≤ _ := by
      have hh2 : h*h≤h := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hh1 hh.le
      nlinarith only [hh2,hh]


set_option maxHeartbeats 600000 in
set_option maxRecDepth 3500 in
theorem half_log_amplification {A B C : ℝ} (hA : 0<A) (hB : 0<B)
    (hAB : A/2≤B) (hC : 0≤C) :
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

end GoldbachDot.HinzColemanInductionSlack

end

section
namespace GoldbachDot.HinzColemanBreachExponential
open HinzRosserPruning HinzRosserFirstBreach HinzRosserBreachSupport
open HinzRosserMainRecurrence HinzRosserPositiveLoss HinzRosserTotalRecurrence HinzSieveTailMass
open HinzColemanTailMoment HinzVaughan HinzDivisorMoment HinzIdealRosser
open scoped Classical BigOperators

variable {M : Type*} [Monoid M]

set_option maxHeartbeats 650000 in
private theorem scale_list_sum {α : Type*} (c : ℝ) (f : α→ℝ) (L : List α) :
    (L.map (fun z=>c*f z)).sum=c*(L.map f).sum := by
  induction L with
  | nil => simp
  | cons p L ih => simp [ih,mul_add]

set_option maxHeartbeats 650000 in
private theorem list_sum_map_le {α : Type*} {f g : α→ℝ} (L : List α)
    (h : ∀ x∈L,f x≤g x) : (L.map f).sum≤(L.map g).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simpa only [List.map_cons,List.sum_cons] using add_le_add (h p List.mem_cons_self)
      (ih (fun z hz=>h z (List.mem_cons_of_mem _ hz)))

omit [Monoid M] in
set_option maxHeartbeats 650000 in
theorem exactMass_mem_unit_interval (w : M→ℝ) (L : List M)
    (hw : ∀ p∈L,0≤w p ∧ w p≤1) : 0≤exactMass w L ∧ exactMass w L≤1 := by
  induction L with
  | nil => simp [exactMass]
  | cons p L ih =>
    have h := hw p List.mem_cons_self
    obtain ⟨h0,h1⟩ := ih (fun q hq=>hw q (List.mem_cons_of_mem _ hq))
    change 0≤(1-w p)*exactMass w L ∧ (1-w p)*exactMass w L≤1
    exact ⟨mul_nonneg (sub_nonneg.mpr h.2) h0,
      (mul_le_mul (show 1-w p≤1 by linarith [h.1]) h1 h0 zero_le_one).trans_eq (by norm_num)⟩

omit [Monoid M] in
set_option maxHeartbeats 650000 in
private theorem row_loss_nonnegative (w : M→ℝ) (L : List M)
    (hw : ∀ p∈L,0≤w p ∧ w p≤1)
    {P T : List M} (hP : P.Sublist L) (hT : T.Sublist L) : 0≤positiveLoss w (P,T) := by
  unfold positiveLoss
  apply mul_nonneg
  · apply List.prod_nonneg
    intro y hy
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    exact (hw p (hP.subset hp)).1
  · exact (exactMass_mem_unit_interval w T (fun p hp=>hw p (hT.subset hp))).1

set_option maxHeartbeats 650000 in
noncomputable def tiltRow (w : M→ℝ) (b : ℝ) (row : List M×List M) : ℝ :=
  b^row.1.length*positiveLoss w row

set_option maxHeartbeats 650000 in
noncomputable def tiltTotal (w : M→ℝ) (b : ℝ) (stop : M→M→Bool) (even : Bool) (d : M) (L : List M) : ℝ :=
  ((firstBreaches stop even d L).map (tiltRow w b)).sum

set_option maxHeartbeats 650000 in
theorem tilt_total_le_exp (w : M→ℝ) {b : ℝ} (hb : 0≤b)
    (stop : M→M→Bool) (even : Bool) (d : M) (L : List M)
    (hw : ∀ p∈L,0≤w p ∧ w p≤1) :
    tiltTotal w b stop even d L≤Real.exp (b*(L.map w).sum) := by
  induction L generalizing even d with
  | nil => simp [tiltTotal,firstBreaches]
  | cons p L ih =>
    have hp := hw p List.mem_cons_self
    have hL := fun q hq=>hw q (List.mem_cons_of_mem p hq)
    have hsum : 0≤(L.map w).sum := by
      apply List.sum_nonneg
      intro y hy
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
      exact (hL q hq).1
    have hexp : 1≤Real.exp (b*(L.map w).sum) :=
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
theorem total_loss_exp_of_min_length (w : M→ℝ) {b τ : ℝ} (hb : 1≤b)
    (stop : M→M→Bool) (even : Bool) (d : M) (L : List M)
    (hw : ∀ p∈L,0≤w p ∧ w p≤1)
    (hlen : ∀ row∈firstBreaches stop even d L,τ≤(row.1.length:ℝ)) :
    totalLoss w stop even d L≤Real.exp (b*(L.map w).sum-τ*Real.log b) := by
  have hb0 := zero_lt_one.trans_le hb
  have hg (row) (hrow : row∈firstBreaches stop even d L) :
      Real.exp (τ*Real.log b)*positiveLoss w row≤tiltRow w b row := by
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
theorem norm_breach_min_length (size : M→*ℝ) (hs : ∀ q,0≤size q)
    {D x : ℝ} (hD : 1<D) (hx : 1<x) (even : Bool) (L : List M)
    (hNx : ∀ p∈L,size p≤x) :
    ∀ row∈firstBreaches (normStop size D) even 1 L,
      Real.log D/Real.log x-2≤(row.1.length:ℝ) := by
  intro row hrow
  obtain ⟨p,hp,hr⟩ := norm_breach_last size D (P:=row.1) (T:=row.2) (by simpa using hrow)
  obtain ⟨hP,_,_⟩ := breach_prefix_properties (P:=row.1) (T:=row.2) (by simpa using hrow)
  have hNx' : ∀ p∈row.1,size p≤x := fun p hp=>hNx p (hP.subset hp)
  have hprod (P : List M) (h : ∀ p∈P,size p≤x) :
      size P.prod≤x^P.length := by
    induction P with
    | nil => simp
    | cons p P ih =>
      simp only [List.prod_cons,map_mul,List.length_cons,pow_succ]
      rw [mul_comm (x^P.length)]
      exact mul_le_mul (h p List.mem_cons_self) (ih (fun q hq=>h q (List.mem_cons_of_mem _ hq)))
        (hs P.prod) (zero_le_one.trans hx.le)
  have hp' : (size p)^2≤x^2 := pow_le_pow_left₀ (hs p) (hNx' p hp) _
  have h := mul_le_mul (hprod _ hNx') hp' (sq_nonneg _) (pow_nonneg (zero_le_one.trans hx.le) _)
  rw [one_mul] at hr
  rw [←pow_add] at h
  have hh := Real.log_lt_log (zero_lt_one.trans hD) (hr.trans_le h)
  rw [Real.log_pow,Nat.cast_add,Nat.cast_ofNat] at hh
  have he := (div_lt_iff₀ (Real.log_pos hx)).mpr hh
  linarith

set_option maxHeartbeats 650000 in
theorem actual_direct_breach_exp {D x : ℝ} (hD : 1<D) (hx : 1<x) (even : Bool)
    (L : List Id) (hP : ∀ p∈L,Prime p) (hNx : ∀ p∈L,normI p≤x) :
    totalLoss directDensity (normStop idealSize D) even 1 L ≤
      Real.exp (4*(L.map directDensity).sum-(Real.log D/Real.log x-2)*Real.log 4) := by
  refine total_loss_exp_of_min_length directDensity (by norm_num) _ _ _ _
    (fun p hp=>?_ ) (norm_breach_min_length idealSize idealSize_nonneg hD hx even L hNx)
  have hN := HinzTotientCharge.three_le_norm (hP p hp)
  have hlt := directDensity_sub_pos (hP p hp)
  exact ⟨inv_nonneg.mpr (by linarith : 0≤normI p-1),by linarith⟩

end GoldbachDot.HinzColemanBreachExponential

end

section
namespace GoldbachDot.HinzColemanLargeParam
open HinzColemanBreachExponential HinzColemanExactStep HinzColemanTailMoment
open HinzColemanRecursionIntegral HinzIdealRosser HinzSieveDimensionOne HinzSieveTailMass
open HinzRosserMainRecurrence HinzRosserTotalRecurrence HinzVaughan HinzDivisorMoment HinzSwitch
open scoped Classical BigOperators

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
noncomputable def levelConstant (r s : ℝ) : ℝ :=
  (1+sieveDensityConstant r s/Real.log 3)/Real.log 3

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
theorem levelConstant_pos {r s : ℝ} (ht : r+s=1) (hr : 1<r) :
    0<levelConstant r s := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h3 := Real.log_pos (by norm_num : (1:ℝ)<3)
  have hc := HinzMertensSecond.mertensC_nonneg ht hr
  have hd : 0≤sieveDensityConstant r s := by
    unfold sieveDensityConstant
    exact mul_nonneg h2.le
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (div_nonneg (by linarith) h2.le)))
  unfold levelConstant
  positivity

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
theorem direct_normalized_exp {r s D x : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hx : 3≤x) (hxD : x≤D)
    (even : Bool) (L : List Id) (hL : L.Nodup) (hP : ∀ p∈L,Prime p)
    (hNx : ∀ p∈L,normI p≤x) :
    let S := sieveParam D x
    normalizedLoss D x even L≤
      16*(levelConstant r s)^5*(Real.log D)^5*Real.exp (-(4/3)*S) := by
  let S := sieveParam D x
  let C := levelConstant r s
  let V := exactMass directDensity L
  have hx1 : 1<x := by linarith
  have hD := hx1.trans_le hxD
  have hS : 0<S := sieveParam_pos hD hx1
  have hC : 0<C := levelConstant_pos ht hr
  have hlog := Real.log_pos hx1
  have hlogD := Real.log_pos hD
  have hLog : Real.log x≤Real.log D := Real.log_le_log (zero_lt_one.trans hx1) hxD
  have hV : 0<V := positive_exactMass L hP
  have hE : V⁻¹≤C*Real.log x := by
    rw [show V=exactMass directDensity L by rfl,reciprocal_mass_of_list L hL]
    refine (sieve_dimension_ratio_inclusive ht hn hr (by norm_num : (2:ℝ)<3) hx L.toFinset
      (fun p hp=>by
        have hh := List.mem_toFinset.mp hp
        exact ⟨hP p hh,HinzTotientCharge.three_le_norm (hP p hh),hNx p hh⟩)).trans_eq ?_
    dsimp [C,levelConstant]
    ring
  have hm : (L.map directDensity).sum≤Real.log (C*Real.log x) := by
    refine (direct_prime_mass_loglog ht hn hr hx L hL hP hNx).trans_eq ?_
    congr 1
    dsimp [C,levelConstant]
    ring
  have hbound := actual_direct_breach_exp hD hx1 even L hP hNx
  have h24 := Real.sum_range_le_log_div (x:=1/3) (by norm_num) (by norm_num) 1
  norm_num [Finset.sum_range_succ] at h24
  have h4 : (4/3:ℝ)≤Real.log 4 := by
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
        rw [Real.exp_sub,Real.exp_add,mul_comm (4:ℝ),mul_comm (2:ℝ),←Real.rpow_def_of_pos (by positivity : 0<C*Real.log x),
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
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hx : 3≤x) (hxD : x≤D)
    (hLog : 1≤Real.log D)
    (even : Bool) (L : List Id) (hL : L.Nodup) (hP : ∀ p∈L,Prime p)
    (hNx : ∀ p∈L,normI p≤x)
    (hS : 30*(1+Real.log (Real.log D))≤sieveParam D x) :
    normalizedLoss D x even L≤
      16*(levelConstant r s)^5*Real.exp (-sieveParam D x)/Real.log D := by
  let S := sieveParam D x
  let C := levelConstant r s
  let A := Real.log D
  have hA : 0<A := zero_lt_one.trans_le hLog
  have hC : 0<C := levelConstant_pos ht hr
  have h := direct_normalized_exp ht hn hr hx hxD even L hL hP hNx
  refine h.trans ?_
  apply (le_div_iff₀ hA).mpr
  have he : A^6≤Real.exp (S/3) := by
    rw [←Real.exp_log (pow_pos hA 6),Real.log_pow]
    apply Real.exp_le_exp.mpr
    nlinarith only [hS,Real.log_nonneg hLog]
  calc
    _ = 16*C^5*Real.exp (-(4/3)*S)*A^6 := by ring
    _ ≤ 16*C^5*Real.exp (-(4/3)*S)*Real.exp (S/3) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by rw [mul_assoc,←Real.exp_add,show -(4/3:ℝ)*S+S/3= -S by ring]

end GoldbachDot.HinzColemanLargeParam

end

section
namespace GoldbachDot.HinzColemanProfileFloor
open HinzColemanProfile HinzColemanDirectWitness HinzColemanDirectCertificate
open HinzColemanGridContraction HinzColemanGridCertificate
open scoped Classical BigOperators

set_option maxHeartbeats 700000 in
theorem grid_exp_floor (i : ℕ) : Real.exp (-(i:ℝ)/30)≤ q^(i/6) := by
  have hq : 0<q := by norm_num [q,ratio]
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
  by_cases hi : i<tableSize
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
  by_cases hi : i<tableSize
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

end GoldbachDot.HinzColemanProfileFloor

end
