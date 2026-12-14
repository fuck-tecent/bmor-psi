import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part085
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part028

section
namespace GoldbachDot.HinzColemanPrimeMeasure
open HinzSieveTailMass HinzRosserMainRecurrence HinzSieveColemanIntegral HinzIdealMertens
open scoped Classical BigOperators
variable {α : Type*}

noncomputable def normCoeff (N : α→ℕ) (w : α→ℝ) : List α→ℕ→ℝ
  | [], _ => 0
  | p::L, n => (if N p=n then w p*exactMass w L else 0)+normCoeff N w L n

noncomputable def upperMass (N : α→ℕ) (w : α→ℝ) (t : ℝ) : List α→ℝ
  | [] => 0
  | p::L => (if t<N p then w p*exactMass w L else 0)+upperMass N w t L

theorem realPrefix_normCoeff_cons (N : α→ℕ) (w : α→ℝ) {t : ℝ} (ht : 0≤t) (p : α) (L : List α) :
    realPrefix (normCoeff N w (p::L)) t =
      (if (N p:ℝ)≤t then w p*exactMass w L else 0)+realPrefix (normCoeff N w L) t := by
  simp only [realPrefix,normCoeff,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_Icc,Nat.le_floor_iff ht]

theorem prefix_diff_upperMass (N : α→ℕ) (w : α→ℝ) (L : List α) {t x : ℝ}
    (ht : 0≤t) (htx : t≤x) (hx : ∀ p∈L,(N p:ℝ)≤x) :
    realPrefix (normCoeff N w L) x-realPrefix (normCoeff N w L) t = upperMass N w t L := by
  induction L with
  | nil => simp [normCoeff,realPrefix,upperMass]
  | cons p L ih =>
    rw [realPrefix_normCoeff_cons N w (ht.trans htx),realPrefix_normCoeff_cons N w ht]
    have hL := ih (fun q hq=>hx q (by simp [hq]))
    have hp := hx p (by simp)
    unfold upperMass
    by_cases h : (N p:ℝ)≤t
    · simp [hp,h,not_lt_of_ge h]
      ring_nf
      convert hL using 1 <;> ring
    · simp [hp,h,lt_of_not_ge h]
      rw [←hL]
      ring

 

theorem upperMass_zero (N : α→ℕ) (w : α→ℝ) (L : List α) (t : ℝ)
    (hL : ∀ p∈L,(N p:ℝ)≤t) : upperMass N w t L=0 := by
  induction L with
  | nil => simp [upperMass]
  | cons p L ih =>
    rw [upperMass,if_neg (not_lt_of_ge (hL p (by simp))),zero_add]
    exact ih (fun p hp=>hL p (by simp [hp]))

 
theorem upperMass_eq_window (N : α→ℕ) (w : α→ℝ) (A B : List α) (t : ℝ)
    (ha : ∀ p∈A,t<N p) (hb : ∀ p∈B,(N p:ℝ)≤t) :
    upperMass N w t (A++B)=primeWindowMass w B A := by
  induction A with
  | nil => exact upperMass_zero N w B t hb
  | cons p A ih =>
    rw [List.cons_append,upperMass,primeWindowMass,if_pos (ha p (by simp))]
    rw [ih (fun p hp=>ha p (by simp [hp]))]

theorem norm_window_split (N : α→ℕ) (L : List α) (t : ℝ)
    (hord : L.Pairwise (fun p q => N q≤N p)) :
    ∃ A B : List α, L=A++B ∧ (∀ p∈A,t<N p) ∧ (∀ p∈B,(N p:ℝ)≤t) := by
  induction L with
  | nil => exact ⟨[],[],by simp⟩
  | cons p L ih =>
    obtain ⟨hP,hL⟩ := List.pairwise_cons.mp hord
    by_cases hp : t<N p
    · obtain ⟨A,B,he,ha,hb⟩ := ih hL
      refine ⟨p::A,B,by rw [he,List.cons_append],?_,hb⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl|h'
      · exact hp
      · exact ha q h'
    · refine ⟨[],p::L,by simp,by simp,?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl|h'
      · exact le_of_not_gt hp
      · exact (by exact_mod_cast hP q h' : (N q:ℝ)≤N p).trans (le_of_not_gt hp)

open HinzSieveDimensionOne HinzVaughan HinzDivisorMoment GoldenTypeI HinzSwitch
open MeasureTheory Set
open scoped Interval
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

noncomputable def normalizedPrimeCoeff (L : List Id) (n : ℕ) : ℝ :=
  normCoeff idealNatNorm directDensity L n/exactMass directDensity L

theorem normalizedPrimeCoeff_tail {r s x t : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (L : List Id) (hL : L.Nodup) (hord : L.Pairwise (fun p q=>normI q≤normI p))
    (hP : ∀ p∈L,Prime p) (hx : ∀ p∈L,normI p≤x) (ht0 : 2<t) (htx : t≤x) :
    realPrefix (normalizedPrimeCoeff L) x-realPrefix (normalizedPrimeCoeff L) t≤
      tail (sieveDensityConstant r s) x t := by
  have hord' : L.Pairwise (fun p q=>idealNatNorm q ≤ idealNatNorm p) := by
    apply hord.imp
    intro p q h
    change (idealNatNorm q:ℝ) ≤ (idealNatNorm p:ℝ) at h
    exact_mod_cast h
  have hx' : ∀ p∈L,(idealNatNorm p:ℝ)≤x := hx
  obtain ⟨A,B,he,ha,hb⟩ := norm_window_split idealNatNorm L t hord'
  have h0 : 0≤t := by linarith
  have hm : realPrefix (normalizedPrimeCoeff L) x-realPrefix (normalizedPrimeCoeff L) t =
      upperMass idealNatNorm directDensity t L/exactMass directDensity L := by
    unfold realPrefix normalizedPrimeCoeff
    rw [←Finset.sum_div,←Finset.sum_div,←sub_div]
    congr 1
    exact prefix_diff_upperMass idealNatNorm directDensity L h0 htx hx'
  rw [hm,he,upperMass_eq_window idealNatNorm directDensity A B t ha hb]
  have hA : A.Nodup := (he ▸ hL).of_append_left
  have hP' : ∀ p∈A++B,Prime p := he ▸ hP
  have hxA (p : Id) (hp : p∈A) : t≤normI p ∧ normI p≤x := by
    exact ⟨(ha p hp).le, hx p (he.symm ▸ List.mem_append.mpr (Or.inl hp))⟩
  have hh := primeWindow_normalized_upper ht hn hr ht0 htx A B hA hP' hxA
  unfold tail
  convert hh using 1
  ring

 

theorem actual_coleman_prime_measure {r s x y : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (L : List Id) (hL : L.Nodup) (hord : L.Pairwise (fun p q=>normI q≤normI p))
    (hP : ∀ p∈L,Prime p) (hx : ∀ p∈L,normI p≤x) (hy : 2<y) (hyx : y≤x)
    {B : ℝ→ℝ}
    (hB : ∀ t∈Icc y x,DifferentiableAt ℝ B t)
    (hBc : ContinuousOn (deriv B) (Icc y x))
    (hB0 : ∀ t∈Icc y x,0≤B t) (hBx : ∀ t∈Icc y x,B t≤B x)
    (hBd : ∀ t∈Icc y x,0≤deriv B t) :
    (∑ n∈Finset.Ioc ⌊y⌋₊ ⌊x⌋₊,test B x n*normalizedPrimeCoeff L n) ≤
      (∫ t in y..x,B t/(t*Real.log t)) + 2*sieveDensityConstant r s*B x/Real.log y := by
  have hc : 0≤sieveDensityConstant r s := by
    unfold sieveDensityConstant
    have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    have hC := HinzMertensSecond.mertensC_nonneg ht hr
    exact mul_nonneg h2.le (sub_nonneg.mpr (Real.one_le_exp_iff.mpr
      (div_nonneg (by linarith) h2.le)))
  exact coleman_weighted_discrete (by linarith) hyx hc hB hBc hB0 hBx hBd
    (fun t h=>normalizedPrimeCoeff_tail ht hn hr L hL hord hP hx (hy.trans_le h.1) h.2)

end GoldbachDot.HinzColemanPrimeMeasure

end

section
namespace GoldbachDot.HinzColemanRecursionIntegral
open HinzColemanPrimeMeasure HinzSieveColemanIntegral HinzSieveDimensionOne
open HinzVaughan HinzDivisorMoment
open Set MeasureTheory intervalIntegral
open scoped Classical Interval BigOperators

set_option maxHeartbeats 800000 in
noncomputable def sieveParam (D t : ℝ) : ℝ := Real.log D/Real.log t

set_option maxHeartbeats 800000 in
noncomputable def tiltedKernel (R : ℝ→ℝ) (D t : ℝ) : ℝ :=
  sieveParam D t/(sieveParam D t-1)*R (sieveParam D t-1)

set_option maxHeartbeats 800000 in
noncomputable def recursionDensity (R : ℝ→ℝ) (u : ℝ) : ℝ :=
  R (u-1)/(u-1)

set_option maxHeartbeats 800000 in
theorem sieveParam_pos {D t : ℝ} (hD : 1<D) (ht : 1<t) :
    0<sieveParam D t :=
  div_pos (Real.log_pos hD) (Real.log_pos ht)

set_option maxHeartbeats 800000 in
theorem one_lt_sieveParam {D t : ℝ} (ht : 1<t) (hD : t<D) :
    1<sieveParam D t :=
  (lt_div_iff₀ (Real.log_pos ht)).mpr (by simpa only [one_mul] using Real.log_lt_log (zero_lt_one.trans ht) hD)

set_option maxHeartbeats 800000 in
theorem sieveParam_deriv {D t : ℝ} (ht : 1<t) :
    HasDerivAt (sieveParam D) (-(Real.log D)/(t*(Real.log t)^(2:ℕ))) t := by
  have hlog := Real.log_pos ht
  have h := (hasDerivAt_const t (Real.log D)).div (Real.hasDerivAt_log (zero_lt_one.trans ht).ne') hlog.ne'
  convert h using 1 <;> first | rfl | (simp only [zero_mul,zero_sub]; field_simp [(zero_lt_one.trans ht).ne',hlog.ne'])

set_option maxHeartbeats 800000 in
theorem coleman_exact_log_substitution {D x y : ℝ} (hy : 1<y) (hyx : y≤x) (hxD : x<D)
    (R : ℝ→ℝ) (hR : ContinuousOn R (Ioi 0)) :
    (∫ t in y..x,tiltedKernel R D t/(t*Real.log t)) =
      ∫ u in (sieveParam D x)..(sieveParam D y),recursionDensity R u := by
  have hTy (t : ℝ) (ht : t∈uIcc y x) : 1<t ∧ t<D := by
    rw [uIcc_of_le hyx] at ht
    exact ⟨hy.trans_le ht.1,ht.2.trans_lt hxD⟩
  have hcont : ContinuousOn (recursionDensity R) (Ioi 1) := by
    have hm : MapsTo (fun u : ℝ=>u-1) (Ioi 1) (Ioi 0) :=
      fun u hu=>by exact mem_Ioi.mpr (sub_pos.mpr (mem_Ioi.mp hu))
    exact (hR.comp (continuous_id.sub continuous_const).continuousOn hm).div
      (continuous_id.sub continuous_const).continuousOn (fun _ hu=>(sub_pos.mpr hu).ne')
  have hd : ContinuousOn (fun t : ℝ=> -(Real.log D)/(t*(Real.log t)^(2:ℕ))) (uIcc y x) := by
    intro t ht
    have hh := (hTy t ht).1
    have ht0 := (zero_lt_one.trans hh).ne'
    have hl0 := (Real.log_pos hh).ne'
    have hl : ContinuousAt Real.log t := Real.continuousAt_log ht0
    exact (continuousAt_const.div (continuousAt_id.mul (hl.pow 2)) (mul_ne_zero ht0 (pow_ne_zero 2 hl0))).continuousWithinAt
  have hc : ContinuousOn (recursionDensity R) (sieveParam D '' uIcc y x) := by
    apply hcont.mono
    rintro u ⟨t,ht,rfl⟩
    exact one_lt_sieveParam (hTy t ht).1 (hTy t ht).2
  have he := integral_comp_mul_deriv' (fun t ht=>sieveParam_deriv (hTy t ht).1) hd hc
  calc
    _ = ∫ t in y..x,-((recursionDensity R ∘ sieveParam D) t * (-(Real.log D)/(t*(Real.log t)^(2:ℕ)))) := by
      apply integral_congr
      intro t ht
      have ht0 : 0<t := zero_lt_one.trans (hTy t ht).1
      have hl0 : 0<Real.log t := Real.log_pos (hTy t ht).1
      have hq : 0<sieveParam D t-1 := sub_pos.mpr (one_lt_sieveParam (hTy t ht).1 (hTy t ht).2)
      simp only [Function.comp_apply,recursionDensity,tiltedKernel]
      have h : sieveParam D t*Real.log t=Real.log D := div_mul_cancel₀ _ hl0.ne'
      field_simp [ht0.ne',hl0.ne',hq.ne']
      rw [←h]
      ring
    _ = _ := by rw [intervalIntegral.integral_neg,he,integral_symm,neg_neg]

set_option maxHeartbeats 800000 in
theorem actual_coleman_recursion_window {r s D x y : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (L : List Id) (hL : L.Nodup) (hord : L.Pairwise (fun p q=>normI q≤normI p))
    (hP : ∀ p∈L,Prime p) (hNx : ∀ p∈L,normI p≤x)
    (hy : 2<y) (hyx : y≤x) (hxD : x<D)
    (R : ℝ→ℝ) (hR : ContinuousOn R (Ioi 0))
    (hB : ∀ t∈Icc y x,DifferentiableAt ℝ (tiltedKernel R D) t)
    (hBc : ContinuousOn (deriv (tiltedKernel R D)) (Icc y x))
    (hB0 : ∀ t∈Icc y x,0≤tiltedKernel R D t)
    (hBx : ∀ t∈Icc y x,tiltedKernel R D t≤tiltedKernel R D x)
    (hBd : ∀ t∈Icc y x,0≤deriv (tiltedKernel R D) t) :
    (∑ n∈Finset.Ioc ⌊y⌋₊ ⌊x⌋₊,test (tiltedKernel R D) x n*normalizedPrimeCoeff L n) ≤
      (∫ u in (sieveParam D x)..(sieveParam D y),recursionDensity R u) +
        2*sieveDensityConstant r s*tiltedKernel R D x/Real.log y := by
  rw [←coleman_exact_log_substitution (by linarith) hyx hxD R hR]
  exact actual_coleman_prime_measure ht hn hr L hL hord hP hNx hy hyx hB hBc hB0 hBx hBd


 

set_option maxHeartbeats 800000 in
theorem test_tiltedKernel_exact {D x t : ℝ} (ht : 1<t)
    (R : ℝ→ℝ) :
    test (tiltedKernel R D) x t = sieveParam D x*recursionDensity R (sieveParam D t) := by
  have h2 := (Real.log_pos ht).ne'
  have he : Real.log t*sieveParam D t=Real.log D := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ h2
  unfold test tiltedKernel recursionDensity
  have hh : Real.log t/Real.log x*sieveParam D t=sieveParam D x := by
    rw [div_mul_eq_mul_div,he]
    rfl
  calc
    _ = (Real.log t/Real.log x*sieveParam D t)*(R (sieveParam D t-1)/(sieveParam D t-1)) := by
      ring
    _ = _ := by rw [hh]

 
set_option maxHeartbeats 800000 in
theorem coleman_sliding_error {D S C B : ℝ} (hD : 1<D) (hS : 0<S) :
    2*C*B/Real.log (D^(1/S)) = 2*C*B*S/Real.log D := by
  rw [Real.log_rpow (zero_lt_one.trans hD)]
  field_simp [(Real.log_pos hD).ne',hS.ne']


set_option maxHeartbeats 800000 in
theorem sieveParam_child {D t : ℝ} (hD : 0<D) (ht : 1<t) :
    sieveParam D t-1=sieveParam (D/t) t := by
  have ht0 := (zero_lt_one.trans ht).ne'
  have hl := (Real.log_pos ht).ne'
  unfold sieveParam
  rw [Real.log_div hD.ne' ht0,sub_div]
  field_simp [hl]

 


set_option maxHeartbeats 800000 in
theorem actual_coleman_child_recursion_window {r s D x y : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (L : List Id) (hL : L.Nodup) (hord : L.Pairwise (fun p q=>normI q≤normI p))
    (hP : ∀ p∈L,Prime p) (hNx : ∀ p∈L,normI p≤x)
    (hy : 2<y) (hyx : y≤x) (hxD : x<D)
    (R : ℝ→ℝ) (hR : ContinuousOn R (Ioi 0))
    (hB : ∀ t∈Icc y x,DifferentiableAt ℝ (tiltedKernel R D) t)
    (hBc : ContinuousOn (deriv (tiltedKernel R D)) (Icc y x))
    (hB0 : ∀ t∈Icc y x,0≤tiltedKernel R D t)
    (hBx : ∀ t∈Icc y x,tiltedKernel R D t≤tiltedKernel R D x)
    (hBd : ∀ t∈Icc y x,0≤deriv (tiltedKernel R D) t) :
    sieveParam D x*(∑ n∈Finset.Ioc ⌊y⌋₊ ⌊x⌋₊,
        (R (sieveParam (D/n) n)/sieveParam (D/n) n)*normalizedPrimeCoeff L n) ≤
      (∫ u in (sieveParam D x)..(sieveParam D y),recursionDensity R u) +
        2*sieveDensityConstant r s*tiltedKernel R D x/Real.log y := by
  refine le_trans (le_of_eq ?_) (actual_coleman_recursion_window ht hn hr L hL hord hP hNx hy hyx hxD R hR hB hBc hB0 hBx hBd)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn'
  have hnY : y<(n:ℝ) := (Nat.lt_floor_add_one y).trans_le (by
    exact_mod_cast Nat.succ_le_of_lt (Finset.mem_Ioc.mp hn').1)
  have hnt : 1<(n:ℝ) := (by linarith : (1:ℝ)<y).trans hnY
  rw [test_tiltedKernel_exact hnt R,recursionDensity,
      sieveParam_child (by linarith) hnt,mul_assoc]

end GoldbachDot.HinzColemanRecursionIntegral

end

section
namespace GoldbachDot.HinzColemanTailMoment
open HinzSieveTailMass HinzSieveDimensionOne HinzRosserMainRecurrence
open HinzDivisorMoment HinzVaughan
open scoped Classical

theorem direct_prime_mass_le_neg_log (L : List Id) (hP : ∀ p∈L,Prime p) :
    (L.map directDensity).sum ≤ -Real.log (exactMass directDensity L) := by
  induction L with
  | nil => simp [exactMass]
  | cons p L ih =>
    have hp := directDensity_sub_pos (hP p List.mem_cons_self)
    have hL := fun q hq=>hP q (List.mem_cons_of_mem p hq)
    have hB := positive_exactMass L hL
    have h := Real.log_le_sub_one_of_pos hp
    change directDensity p+(L.map directDensity).sum≤
      -Real.log ((1-directDensity p)*exactMass directDensity L)
    rw [Real.log_mul hp.ne' hB.ne']
    linarith [ih hL]

theorem direct_prime_mass_loglog {r s x : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hx : 3≤x) (L : List Id) (hL : L.Nodup) (hP : ∀ p∈L,Prime p) (hN : ∀ p∈L,normI p≤x) :
    (L.map directDensity).sum≤
      Real.log ((Real.log x/Real.log 3)*(1+sieveDensityConstant r s/Real.log 3)) := by
  refine (direct_prime_mass_le_neg_log L hP).trans ?_
  rw [←Real.log_inv,reciprocal_mass_of_list L hL]
  have hpos := positive_exactMass L hP
  apply Real.log_le_log
  · rw [←reciprocal_mass_of_list L hL]
    exact inv_pos.mpr hpos
  · exact sieve_dimension_ratio_inclusive ht hn hr (by norm_num : (2:ℝ)<3) hx L.toFinset
      (fun p hp=>by
        have h := List.mem_toFinset.mp hp
        exact ⟨hP p h,HinzTotientCharge.three_le_norm (hP p h),hN p h⟩)

end GoldbachDot.HinzColemanTailMoment

end

section
namespace GoldbachDot.HinzColemanGrid
open HinzColemanPrimeMeasure HinzSieveTailMass HinzRosserMainRecurrence
open HinzSieveColemanIntegral HinzSieveDimensionOne HinzIdealMertens HinzColemanRecursionIntegral
open HinzVaughan HinzDivisorMoment HinzSwitch
open scoped Classical BigOperators

set_option maxHeartbeats 650000 in
set_option maxRecDepth 3000 in
theorem rawPrefix_append_above {α : Type*} (N : α→ℕ) (w : α→ℝ) (A B : List α)
    {t : ℝ} (ht : 0≤t) (hA : ∀ p∈A,t<N p) :
    realPrefix (normCoeff N w (A++B)) t = realPrefix (normCoeff N w B) t := by
  induction A with
  | nil => rfl
  | cons p A ih =>
      rw [List.cons_append,realPrefix_normCoeff_cons N w ht,ite_eq_right (not_le.mpr (hA p List.mem_cons_self)),zero_add]
      exact ih (fun p hp=>hA p (List.mem_cons_of_mem _ hp))

set_option maxHeartbeats 650000 in
set_option maxRecDepth 3000 in
theorem normalized_prefix_def (L : List Id) (t : ℝ) :
    realPrefix (normalizedPrimeCoeff L) t =
      realPrefix (normCoeff idealNatNorm directDensity L) t / exactMass directDensity L := by
  unfold realPrefix normalizedPrimeCoeff
  rw [Finset.sum_div]

set_option maxHeartbeats 650000 in
set_option maxRecDepth 3000 in
theorem tail_nonneg {C a b : ℝ} (hC : 0≤C) (ha : 1<a) (hab : a≤b) :
    0≤tail C b a := by
  have hA := Real.log_pos ha
  have hB := Real.log_pos (ha.trans_le hab)
  have hLog := Real.log_le_log (zero_lt_one.trans ha) hab
  have hh : 1≤Real.log b/Real.log a := by
    apply (le_div_iff₀ hA).mpr
    simpa using hLog
  unfold tail
  exact add_nonneg (sub_nonneg.mpr hh) (by positivity)

set_option maxHeartbeats 650000 in
set_option maxRecDepth 3000 in
theorem normalizedPrimeCoeff_bin {r s x b a : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (L : List Id) (hL : L.Nodup) (hord : L.Pairwise (fun p q=>normI q≤normI p))
    (hP : ∀ p∈L,Prime p) (hNx : ∀ p∈L,normI p≤x)
    (ha : 2<a) (hab : a≤b) (hbx : b≤x) :
    let K := sieveDensityConstant r s
    realPrefix (normalizedPrimeCoeff L) b-realPrefix (normalizedPrimeCoeff L) a≤
      (Real.log x/Real.log b)*(1+K/Real.log b)*tail K b a := by
  let K := sieveDensityConstant r s
  have ha1 : 1<a := by linarith
  have ha0 : 0≤a := by linarith
  have hb : 2<b := ha.trans_le hab
  have hb1 : 1<b := ha1.trans_le hab
  have hd : 0≤K := by
    dsimp [K,sieveDensityConstant]
    have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    have hc := HinzMertensSecond.mertensC_nonneg ht hr
    exact mul_nonneg h2.le
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (div_nonneg (by linarith) h2.le)))
  have hnat : L.Pairwise (fun p q=>idealNatNorm q ≤ idealNatNorm p) := by
    apply hord.imp
    intro p q h
    change (idealNatNorm q:ℝ)≤(idealNatNorm p:ℝ) at h
    exact_mod_cast h
  obtain ⟨A,B,he,hA,hB⟩ := norm_window_split idealNatNorm L b hnat
  subst L
  have hAP : ∀ p∈A,Prime p := fun p hp=>hP p (List.mem_append.mpr (Or.inl hp))
  have hBP : ∀ p∈B,Prime p := fun p hp=>hP p (List.mem_append.mpr (Or.inr hp))
  have hMA := positive_exactMass A hAP
  have hMB := positive_exactMass B hBP
  have hNA : ∀ p∈A,b<normI p := hA
  have hNB : ∀ p∈B,normI p≤b := hB
  have hBr : B.Pairwise (fun p q=>normI q≤normI p) := (List.pairwise_append.mp hord).2.1
  have hQ := normalizedPrimeCoeff_tail ht hn hr B (List.nodup_append.mp hL).2.1 hBr hBP hNB ha hab
  have hAR : (exactMass directDensity A)⁻¹≤(Real.log x/Real.log b)*(1+K/Real.log b) := by
    rw [reciprocal_mass_of_list A (List.nodup_append.mp hL).1]
    exact sieve_dimension_ratio_inclusive ht hn hr hb hbx A.toFinset (fun p hp=>by
      have h := List.mem_toFinset.mp hp
      exact ⟨hAP p h,(hNA p h).le,hNx p (List.mem_append.mpr (Or.inl h))⟩)
  calc
    _ = (exactMass directDensity A)⁻¹ *
        (realPrefix (normalizedPrimeCoeff B) b-realPrefix (normalizedPrimeCoeff B) a) := by
      simp only [normalized_prefix_def]
      rw [rawPrefix_append_above idealNatNorm directDensity A B (ha0.trans hab) hA,
          rawPrefix_append_above idealNatNorm directDensity A B ha0 (fun p hp=>hab.trans_lt (hA p hp)),
          exactMass_append]
      field_simp [hMA.ne',hMB.ne']
    _ ≤ _ := (mul_le_mul_of_nonneg_left hQ (inv_nonneg.mpr hMA.le)).trans
      (mul_le_mul_of_nonneg_right hAR (tail_nonneg hd ha1 hab))


 

set_option maxHeartbeats 650000 in
set_option maxRecDepth 3000 in
theorem normalizedPrimeCoeff_scaled_bin {r s D x b a : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (L : List Id) (hL : L.Nodup) (hord : L.Pairwise (fun p q=>normI q≤normI p))
    (hP : ∀ p∈L,Prime p) (hNx : ∀ p∈L,normI p≤x)
    (ha : 2<a) (hab : a≤b) (hbx : b≤x) (hD : 1<D) :
    let K := sieveDensityConstant r s
    let u := sieveParam D b
    let v := sieveParam D a
    sieveParam D x *
        (realPrefix (normalizedPrimeCoeff L) b-realPrefix (normalizedPrimeCoeff L) a) ≤
      (1+K*u/Real.log D)*(v-u+K*v^2/Real.log D) := by
  have ha1 : 1<a := by linarith
  have hb1 : 1<b := ha1.trans_le hab
  have hx1 : 1<x := hb1.trans_le hbx
  have h := mul_le_mul_of_nonneg_left
    (normalizedPrimeCoeff_bin ht hn hr L hL hord hP hNx ha hab hbx)
    (sieveParam_pos hD hx1).le
  refine h.trans_eq ?_
  unfold sieveParam tail
  field_simp [(Real.log_pos ha1).ne',(Real.log_pos hb1).ne',
    (Real.log_pos hx1).ne',(Real.log_pos hD).ne']

end GoldbachDot.HinzColemanGrid

end

section
namespace GoldbachDot.HinzColemanGridCertificate
open scoped BigOperators

def step : ℚ := 1/4
def ratio : ℚ := 5/6

def upperFinite (k : ℕ) : ℚ :=
  step*((∑ j∈Finset.Ico (k-8) 32,ratio^j/(2+step*j))+
    ratio^32/((1-ratio)*(2+step*32)))

def lowerFinite (i : ℕ) : ℚ :=
  step*(∑ k∈Finset.Ico i 32,upperFinite k/(1+step*k))+
    step^2*ratio^24/((1-ratio)^2*(1+step*32)*(2+step*24))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem lowerFinite_lt : ∀ i : Fin 16, lowerFinite i < (4/5:ℚ)*ratio^(i:ℕ) := by
  decide +kernel

theorem lowerGeometric_lt :
    step^2/((1-ratio)^2*ratio^8*(1+step*16)*(2+step*8)) < (4/5:ℚ) := by
  decide +kernel

end GoldbachDot.HinzColemanGridCertificate

end
