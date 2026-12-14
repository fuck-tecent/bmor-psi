import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part084
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part028
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part042

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Part086.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
section
namespace Zsqrt3Chen.HinzColemanPrimeMeasure
open HinzSieveTailMass HinzRosserMainRecurrence HinzSieveColemanIntegral HinzIdealMertens
open scoped Classical BigOperators
variable {α : Type*}

noncomputable def normCoeff (N : α→ℕ) (w : α→ℝ) : List α→ℕ→ℝ
  | [], _ => 0
  | p::L, n => (if N p=n then w p*exactMass w L else 0)+normCoeff N w L n

noncomputable def upperMass (N : α→ℕ) (w : α→ℝ) (t : ℝ) : List α→ℝ
  | [] => 0
  | p::L => (if t< N p then w p*exactMass w L else 0)+upperMass N w t L

theorem realPrefix_normCoeff_cons (N : α→ℕ) (w : α→ℝ) {t : ℝ} (ht : 0≤ t) (p : α) (L : List α) :
    realPrefix (normCoeff N w (p::L)) t =
      (if (N p:ℝ)≤ t then w p*exactMass w L else 0)+realPrefix (normCoeff N w L) t := by
  simp only [realPrefix,normCoeff,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_Icc,Nat.le_floor_iff ht]

theorem prefix_diff_upperMass (N : α→ℕ) (w : α→ℝ) (L : List α) {t x : ℝ}
    (ht : 0≤ t) (htx : t≤ x) (hx : ∀ p∈L,(N p:ℝ)≤ x) :
    realPrefix (normCoeff N w L) x-realPrefix (normCoeff N w L) t = upperMass N w t L := by
  induction L with
  | nil => simp [normCoeff,realPrefix,upperMass]
  | cons p L ih =>
    rw [realPrefix_normCoeff_cons N w (ht.trans htx),realPrefix_normCoeff_cons N w ht]
    have hL := ih (fun q hq=> hx q (by simp [hq]))
    have hp := hx p (by simp)
    unfold upperMass
    by_cases h : (N p:ℝ)≤ t
    · simp [hp,h,not_lt_of_ge h]
      ring_nf
      convert hL using 1 <;> ring
    · simp [hp,h,lt_of_not_ge h]
      rw [←hL]
      ring


theorem upperMass_zero (N : α→ℕ) (w : α→ℝ) (L : List α) (t : ℝ)
    (hL : ∀ p∈L,(N p:ℝ)≤ t) : upperMass N w t L=0 := by
  induction L with
  | nil => simp [upperMass]
  | cons p L ih =>
    rw [upperMass,if_neg (not_lt_of_ge (hL p (by simp))),zero_add]
    exact ih (fun p hp=> hL p (by simp [hp]))


theorem upperMass_eq_window (N : α→ℕ) (w : α→ℝ) (A B : List α) (t : ℝ)
    (ha : ∀ p∈A,t< N p) (hb : ∀ p∈B,(N p:ℝ)≤ t) :
    upperMass N w t (A++B)=primeWindowMass w B A := by
  induction A with
  | nil => exact upperMass_zero N w B t hb
  | cons p A ih =>
    rw [List.cons_append,upperMass,primeWindowMass,if_pos (ha p (by simp))]
    rw [ih (fun p hp=> ha p (by simp [hp]))]

theorem norm_window_split (N : α→ℕ) (L : List α) (t : ℝ)
    (hord : L.Pairwise (fun p q => N q≤ N p)) :
    ∃ A B : List α, L=A++B ∧ (∀ p∈A,t< N p) ∧ (∀ p∈B,(N p:ℝ)≤ t) := by
  induction L with
  | nil => exact ⟨[],[],by simp⟩
  | cons p L ih =>
    obtain ⟨hP,hL⟩ := List.pairwise_cons.mp hord
    by_cases hp : t< N p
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
      · exact (by exact_mod_cast hP q h' : (N q:ℝ)≤ N p).trans (le_of_not_gt hp)

open HinzSieveDimensionOne HinzVaughan HinzDivisorMoment GoldenTypeI HinzSwitch
open MeasureTheory Set
open scoped Interval
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

noncomputable def normalizedPrimeCoeff (L : List Id) (n : ℕ) : ℝ :=
  normCoeff idealNatNorm directDensity L n/exactMass directDensity L

theorem normalizedPrimeCoeff_tail {r s x t : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (L : List Id) (hL : L.Nodup) (hord : L.Pairwise (fun p q=> normI q≤ normI p))
    (hP : ∀ p∈L,Prime p) (hx : ∀ p∈L,normI p≤ x) (ht0 : 2< t) (htx : t≤ x) :
    realPrefix (normalizedPrimeCoeff L) x-realPrefix (normalizedPrimeCoeff L) t≤
      tail (sieveDensityConstant r s) x t := by
  have hord' : L.Pairwise (fun p q=> idealNatNorm q ≤ idealNatNorm p) := by
    apply hord.imp
    intro p q h
    change (idealNatNorm q:ℝ) ≤ (idealNatNorm p:ℝ) at h
    exact_mod_cast h
  have hx' : ∀ p∈L,(idealNatNorm p:ℝ)≤ x := hx
  obtain ⟨A,B,he,ha,hb⟩ := norm_window_split idealNatNorm L t hord'
  have h0 : 0≤ t := by linarith
  have hm : realPrefix (normalizedPrimeCoeff L) x-realPrefix (normalizedPrimeCoeff L) t =
      upperMass idealNatNorm directDensity t L/exactMass directDensity L := by
    unfold realPrefix normalizedPrimeCoeff
    rw [←Finset.sum_div,←Finset.sum_div,←sub_div]
    congr 1
    exact prefix_diff_upperMass idealNatNorm directDensity L h0 htx hx'
  rw [hm,he,upperMass_eq_window idealNatNorm directDensity A B t ha hb]
  have hA : A.Nodup := (he ▸ hL).of_append_left
  have hP' : ∀ p∈A++B,Prime p := he ▸ hP
  have hxA (p : Id) (hp : p∈A) : t≤ normI p ∧ normI p≤ x := by
    exact ⟨(ha p hp).le, hx p (he.symm ▸ List.mem_append.mpr (Or.inl hp))⟩
  have hh := primeWindow_normalized_upper ht hn hr ht0 htx A B hA hP' hxA
  unfold tail
  convert hh using 1
  ring


theorem actual_coleman_prime_measure {r s x y : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (L : List Id) (hL : L.Nodup) (hord : L.Pairwise (fun p q=> normI q≤ normI p))
    (hP : ∀ p∈L,Prime p) (hx : ∀ p∈L,normI p≤ x) (hy : 2< y) (hyx : y≤ x)
    {B : ℝ→ℝ}
    (hB : ∀ t∈Icc y x,DifferentiableAt ℝ B t)
    (hBc : ContinuousOn (deriv B) (Icc y x))
    (hB0 : ∀ t∈Icc y x,0≤ B t) (hBx : ∀ t∈Icc y x,B t≤ B x)
    (hBd : ∀ t∈Icc y x,0≤ deriv B t) :
    (∑ n∈Finset.Ioc ⌊y⌋₊ ⌊x⌋₊,test B x n*normalizedPrimeCoeff L n) ≤
      (∫ t in y..x,B t/(t*Real.log t)) + 2*sieveDensityConstant r s*B x/Real.log y := by
  have hc : 0≤ sieveDensityConstant r s := by
    unfold sieveDensityConstant
    have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    have hC := HinzMertensSecond.mertensC_nonneg ht hr
    exact mul_nonneg h2.le (sub_nonneg.mpr (Real.one_le_exp_iff.mpr
      (div_nonneg (by linarith) h2.le)))
  exact coleman_weighted_discrete (by linarith) hyx hc hB hBc hB0 hBx hBd
    (fun t h=> normalizedPrimeCoeff_tail ht hn hr L hL hord hP hx (hy.trans_le h.1) h.2)

end Zsqrt3Chen.HinzColemanPrimeMeasure

end

section
namespace Zsqrt3Chen.HinzColemanRecursionIntegral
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
theorem sieveParam_pos {D t : ℝ} (hD : 1< D) (ht : 1< t) :
    0< sieveParam D t :=
  div_pos (Real.log_pos hD) (Real.log_pos ht)

set_option maxHeartbeats 800000 in
theorem one_lt_sieveParam {D t : ℝ} (ht : 1< t) (hD : t< D) :
    1< sieveParam D t :=
  (lt_div_iff₀ (Real.log_pos ht)).mpr (by simpa only [one_mul] using Real.log_lt_log (zero_lt_one.trans ht) hD)

set_option maxHeartbeats 800000 in
theorem sieveParam_deriv {D t : ℝ} (ht : 1< t) :
    HasDerivAt (sieveParam D) (-(Real.log D)/(t*(Real.log t)^(2:ℕ))) t := by
  have hlog := Real.log_pos ht
  have h := (hasDerivAt_const t (Real.log D)).div (Real.hasDerivAt_log (zero_lt_one.trans ht).ne') hlog.ne'
  convert h using 1 <;> first | rfl | (simp only [zero_mul,zero_sub]; field_simp [(zero_lt_one.trans ht).ne',hlog.ne'])

set_option maxHeartbeats 800000 in
theorem coleman_exact_log_substitution {D x y : ℝ} (hy : 1< y) (hyx : y≤ x) (hxD : x< D)
    (R : ℝ→ℝ) (hR : ContinuousOn R (Ioi 0)) :
    (∫ t in y..x,tiltedKernel R D t/(t*Real.log t)) =
      ∫ u in (sieveParam D x)..(sieveParam D y),recursionDensity R u := by
  have hTy (t : ℝ) (ht : t∈uIcc y x) : 1< t ∧ t< D := by
    rw [uIcc_of_le hyx] at ht
    exact ⟨hy.trans_le ht.1,ht.2.trans_lt hxD⟩
  have hcont : ContinuousOn (recursionDensity R) (Ioi 1) := by
    have hm : MapsTo (fun u : ℝ=> u-1) (Ioi 1) (Ioi 0) :=
      fun u hu=> by exact mem_Ioi.mpr (sub_pos.mpr (mem_Ioi.mp hu))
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
  have he := integral_comp_mul_deriv' (fun t ht=> sieveParam_deriv (hTy t ht).1) hd hc
  calc
    _ = ∫ t in y..x,-((recursionDensity R ∘ sieveParam D) t * (-(Real.log D)/(t*(Real.log t)^(2:ℕ)))) := by
      apply integral_congr
      intro t ht
      have ht0 : 0< t := zero_lt_one.trans (hTy t ht).1
      have hl0 : 0< Real.log t := Real.log_pos (hTy t ht).1
      have hq : 0< sieveParam D t-1 := sub_pos.mpr (one_lt_sieveParam (hTy t ht).1 (hTy t ht).2)
      simp only [Function.comp_apply,recursionDensity,tiltedKernel]
      have h : sieveParam D t*Real.log t=Real.log D := div_mul_cancel₀ _ hl0.ne'
      field_simp [ht0.ne',hl0.ne',hq.ne']
      rw [←h]
      ring
    _ = _ := by rw [intervalIntegral.integral_neg,he,integral_symm,neg_neg]

set_option maxHeartbeats 800000 in
theorem actual_coleman_recursion_window {r s D x y : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (L : List Id) (hL : L.Nodup) (hord : L.Pairwise (fun p q=> normI q≤ normI p))
    (hP : ∀ p∈L,Prime p) (hNx : ∀ p∈L,normI p≤ x)
    (hy : 2< y) (hyx : y≤ x) (hxD : x< D)
    (R : ℝ→ℝ) (hR : ContinuousOn R (Ioi 0))
    (hB : ∀ t∈Icc y x,DifferentiableAt ℝ (tiltedKernel R D) t)
    (hBc : ContinuousOn (deriv (tiltedKernel R D)) (Icc y x))
    (hB0 : ∀ t∈Icc y x,0≤ tiltedKernel R D t)
    (hBx : ∀ t∈Icc y x,tiltedKernel R D t≤ tiltedKernel R D x)
    (hBd : ∀ t∈Icc y x,0≤ deriv (tiltedKernel R D) t) :
    (∑ n∈Finset.Ioc ⌊y⌋₊ ⌊x⌋₊,test (tiltedKernel R D) x n*normalizedPrimeCoeff L n) ≤
      (∫ u in (sieveParam D x)..(sieveParam D y),recursionDensity R u) +
        2*sieveDensityConstant r s*tiltedKernel R D x/Real.log y := by
  rw [←coleman_exact_log_substitution (by linarith) hyx hxD R hR]
  exact actual_coleman_prime_measure ht hn hr L hL hord hP hNx hy hyx hB hBc hB0 hBx hBd


set_option maxHeartbeats 800000 in
theorem test_tiltedKernel_exact {D x t : ℝ} (ht : 1< t)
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
theorem coleman_sliding_error {D S C B : ℝ} (hD : 1< D) (hS : 0< S) :
    2*C*B/Real.log (D^(1/S)) = 2*C*B*S/Real.log D := by
  rw [Real.log_rpow (zero_lt_one.trans hD)]
  field_simp [(Real.log_pos hD).ne',hS.ne']


set_option maxHeartbeats 800000 in
theorem sieveParam_child {D t : ℝ} (hD : 0< D) (ht : 1< t) :
    sieveParam D t-1=sieveParam (D/t) t := by
  have ht0 := (zero_lt_one.trans ht).ne'
  have hl := (Real.log_pos ht).ne'
  unfold sieveParam
  rw [Real.log_div hD.ne' ht0,sub_div]
  field_simp [hl]


set_option maxHeartbeats 800000 in
theorem actual_coleman_child_recursion_window {r s D x y : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (L : List Id) (hL : L.Nodup) (hord : L.Pairwise (fun p q=> normI q≤ normI p))
    (hP : ∀ p∈L,Prime p) (hNx : ∀ p∈L,normI p≤ x)
    (hy : 2< y) (hyx : y≤ x) (hxD : x< D)
    (R : ℝ→ℝ) (hR : ContinuousOn R (Ioi 0))
    (hB : ∀ t∈Icc y x,DifferentiableAt ℝ (tiltedKernel R D) t)
    (hBc : ContinuousOn (deriv (tiltedKernel R D)) (Icc y x))
    (hB0 : ∀ t∈Icc y x,0≤ tiltedKernel R D t)
    (hBx : ∀ t∈Icc y x,tiltedKernel R D t≤ tiltedKernel R D x)
    (hBd : ∀ t∈Icc y x,0≤ deriv (tiltedKernel R D) t) :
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
  have hnt : 1<(n:ℝ) := (by linarith : (1:ℝ)< y).trans hnY
  rw [test_tiltedKernel_exact hnt R,recursionDensity,
      sieveParam_child (by linarith) hnt,mul_assoc]

end Zsqrt3Chen.HinzColemanRecursionIntegral

end

section
namespace Zsqrt3Chen.HinzColemanTailMoment
open HinzSieveTailMass HinzSieveDimensionOne HinzRosserMainRecurrence
open HinzDivisorMoment HinzVaughan
open scoped Classical

theorem direct_prime_mass_le_neg_log (L : List Id) (hP : ∀ p∈L,Prime p) :
    (L.map directDensity).sum ≤ -Real.log (exactMass directDensity L) := by
  induction L with
  | nil => simp [exactMass]
  | cons p L ih =>
    have hp := directDensity_sub_pos (hP p List.mem_cons_self)
    have hL := fun q hq=> hP q (List.mem_cons_of_mem p hq)
    have hB := positive_exactMass L hL
    have h := Real.log_le_sub_one_of_pos hp
    change directDensity p+(L.map directDensity).sum≤
      -Real.log ((1-directDensity p)*exactMass directDensity L)
    rw [Real.log_mul hp.ne' hB.ne']
    linarith [ih hL]

noncomputable def fullMassConstant (r s : ℝ) : ℝ :=
  Real.exp ((2*HinzMertensSecond.mertensC r s+360)/Real.log (3/2)) / Real.log (3/2)

theorem full_mass_inv_le {r s x : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (hx : 2≤ x) (L : List Id) (hL : L.Nodup) (hP : ∀ p∈L,Prime p) (hN : ∀ p∈L,normI p≤ x) :
    (exactMass directDensity L)⁻¹ ≤ fullMassConstant r s * Real.log x := by
  have hy : (1:ℝ)<3/2 := by norm_num
  have hyx : (3:ℝ)/2≤ x := by linarith
  have hx1 := hy.trans_le hyx
  rw [reciprocal_mass_of_list L hL]
  have he := sieve_dimension_log_bound ht hn hr hy hyx L.toFinset (by
    intro p hp
    have hm := List.mem_toFinset.mp hp
    exact ⟨hP p hm, (by norm_num : (3:ℝ)/2<2).trans_le (GoldenDirectSieve.ge_two_norm (hP p hm)), hN p hm⟩)
  have hpos : 0 < ∏ p∈L.toFinset,localRatio p :=
    Finset.prod_pos (fun p hp => localRatio_pos (hP p (List.mem_toFinset.mp hp)))
  have h := Real.exp_le_exp.mpr he
  rw [Real.exp_log hpos,Real.exp_add,Real.exp_sub,Real.exp_log (Real.log_pos hx1),
      Real.exp_log (Real.log_pos hy)] at h
  exact h.trans_eq (by unfold fullMassConstant; ring)

theorem direct_prime_mass_loglog {r s x : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (hx : 2≤ x) (L : List Id) (hL : L.Nodup) (hP : ∀ p∈L,Prime p) (hN : ∀ p∈L,normI p≤ x) :
    (L.map directDensity).sum≤ Real.log (fullMassConstant r s * Real.log x) := by
  refine (direct_prime_mass_le_neg_log L hP).trans ?_
  rw [←Real.log_inv]
  exact Real.log_le_log (inv_pos.mpr (positive_exactMass L hP)) (full_mass_inv_le ht hn hr hx L hL hP hN)

end Zsqrt3Chen.HinzColemanTailMoment

end

section
namespace Zsqrt3Chen.HinzColemanGrid
open HinzColemanPrimeMeasure HinzSieveTailMass HinzRosserMainRecurrence
open HinzSieveColemanIntegral HinzSieveDimensionOne HinzIdealMertens HinzColemanRecursionIntegral
open HinzVaughan HinzDivisorMoment HinzSwitch
open scoped Classical BigOperators

set_option maxHeartbeats 650000 in
set_option maxRecDepth 3000 in
theorem rawPrefix_append_above {α : Type*} (N : α→ℕ) (w : α→ℝ) (A B : List α)
    {t : ℝ} (ht : 0≤ t) (hA : ∀ p∈A,t< N p) :
    realPrefix (normCoeff N w (A++B)) t = realPrefix (normCoeff N w B) t := by
  induction A with
  | nil => rfl
  | cons p A ih =>
      rw [List.cons_append,realPrefix_normCoeff_cons N w ht,ite_eq_right (not_le.mpr (hA p List.mem_cons_self)),zero_add]
      exact ih (fun p hp=> hA p (List.mem_cons_of_mem _ hp))

set_option maxHeartbeats 650000 in
set_option maxRecDepth 3000 in
theorem normalized_prefix_def (L : List Id) (t : ℝ) :
    realPrefix (normalizedPrimeCoeff L) t =
      realPrefix (normCoeff idealNatNorm directDensity L) t / exactMass directDensity L := by
  unfold realPrefix normalizedPrimeCoeff
  rw [Finset.sum_div]

set_option maxHeartbeats 650000 in
set_option maxRecDepth 3000 in
theorem tail_nonneg {C a b : ℝ} (hC : 0≤ C) (ha : 1< a) (hab : a≤ b) :
    0≤ tail C b a := by
  have hA := Real.log_pos ha
  have hB := Real.log_pos (ha.trans_le hab)
  have hLog := Real.log_le_log (zero_lt_one.trans ha) hab
  have hh : 1≤ Real.log b/Real.log a := by
    apply (le_div_iff₀ hA).mpr
    simpa using hLog
  unfold tail
  exact add_nonneg (sub_nonneg.mpr hh) (by positivity)

set_option maxHeartbeats 650000 in
set_option maxRecDepth 3000 in
theorem normalizedPrimeCoeff_bin {r s x b a : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (L : List Id) (hL : L.Nodup) (hord : L.Pairwise (fun p q=> normI q≤ normI p))
    (hP : ∀ p∈L,Prime p) (hNx : ∀ p∈L,normI p≤ x)
    (ha : 2< a) (hab : a≤ b) (hbx : b≤ x) :
    let K := sieveDensityConstant r s
    realPrefix (normalizedPrimeCoeff L) b-realPrefix (normalizedPrimeCoeff L) a≤
      (Real.log x/Real.log b)*(1+K/Real.log b)*tail K b a := by
  let K := sieveDensityConstant r s
  have ha1 : 1< a := by linarith
  have ha0 : 0≤ a := by linarith
  have hb : 2< b := ha.trans_le hab
  have hb1 : 1< b := ha1.trans_le hab
  have hd : 0≤ K := by
    dsimp [K,sieveDensityConstant]
    have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    have hc := HinzMertensSecond.mertensC_nonneg ht hr
    exact mul_nonneg h2.le
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (div_nonneg (by linarith) h2.le)))
  have hnat : L.Pairwise (fun p q=> idealNatNorm q ≤ idealNatNorm p) := by
    apply hord.imp
    intro p q h
    change (idealNatNorm q:ℝ)≤(idealNatNorm p:ℝ) at h
    exact_mod_cast h
  obtain ⟨A,B,he,hA,hB⟩ := norm_window_split idealNatNorm L b hnat
  subst L
  have hAP : ∀ p∈A,Prime p := fun p hp=> hP p (List.mem_append.mpr (Or.inl hp))
  have hBP : ∀ p∈B,Prime p := fun p hp=> hP p (List.mem_append.mpr (Or.inr hp))
  have hMA := positive_exactMass A hAP
  have hMB := positive_exactMass B hBP
  have hNA : ∀ p∈A,b< normI p := hA
  have hNB : ∀ p∈B,normI p≤ b := hB
  have hBr : B.Pairwise (fun p q=> normI q≤ normI p) := (List.pairwise_append.mp hord).2.1
  have hQ := normalizedPrimeCoeff_tail ht hn hr B (List.nodup_append.mp hL).2.1 hBr hBP hNB ha hab
  have hAR : (exactMass directDensity A)⁻¹≤(Real.log x/Real.log b)*(1+K/Real.log b) := by
    rw [reciprocal_mass_of_list A (List.nodup_append.mp hL).1]
    exact sieve_dimension_ratio_inclusive ht hn hr hb hbx A.toFinset (fun p hp=> by
      have h := List.mem_toFinset.mp hp
      exact ⟨hAP p h,(hNA p h).le,hNx p (List.mem_append.mpr (Or.inl h))⟩)
  calc
    _ = (exactMass directDensity A)⁻¹ *
        (realPrefix (normalizedPrimeCoeff B) b-realPrefix (normalizedPrimeCoeff B) a) := by
      simp only [normalized_prefix_def]
      rw [rawPrefix_append_above idealNatNorm directDensity A B (ha0.trans hab) hA,
          rawPrefix_append_above idealNatNorm directDensity A B ha0 (fun p hp=> hab.trans_lt (hA p hp)),
          exactMass_append]
      field_simp [hMA.ne',hMB.ne']
    _ ≤ _ := (mul_le_mul_of_nonneg_left hQ (inv_nonneg.mpr hMA.le)).trans
      (mul_le_mul_of_nonneg_right hAR (tail_nonneg hd ha1 hab))


set_option maxHeartbeats 650000 in
set_option maxRecDepth 3000 in
theorem normalizedPrimeCoeff_scaled_bin {r s D x b a : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (L : List Id) (hL : L.Nodup) (hord : L.Pairwise (fun p q=> normI q≤ normI p))
    (hP : ∀ p∈L,Prime p) (hNx : ∀ p∈L,normI p≤ x)
    (ha : 2< a) (hab : a≤ b) (hbx : b≤ x) (hD : 1< D) :
    let K := sieveDensityConstant r s
    let u := sieveParam D b
    let v := sieveParam D a
    sieveParam D x *
        (realPrefix (normalizedPrimeCoeff L) b-realPrefix (normalizedPrimeCoeff L) a) ≤
      (1+K*u/Real.log D)*(v-u+K*v^2/Real.log D) := by
  have ha1 : 1< a := by linarith
  have hb1 : 1< b := ha1.trans_le hab
  have hx1 : 1< x := hb1.trans_le hbx
  have h := mul_le_mul_of_nonneg_left
    (normalizedPrimeCoeff_bin ht hn hr L hL hord hP hNx ha hab hbx)
    (sieveParam_pos hD hx1).le
  refine h.trans_eq ?_
  unfold sieveParam tail
  field_simp [(Real.log_pos ha1).ne',(Real.log_pos hb1).ne',
    (Real.log_pos hx1).ne',(Real.log_pos hD).ne']

end Zsqrt3Chen.HinzColemanGrid

end

section
namespace Zsqrt3Chen.HinzColemanGridCertificate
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

end Zsqrt3Chen.HinzColemanGridCertificate

end

section
namespace Zsqrt3Chen.HinzColemanDirectCertificate
open scoped BigOperators

def massScale : ℕ := 100000000
def tableSize : ℕ := 288
def upperTailCost : ℕ := 13699
def lowerTailCost : ℕ := 8009

def lowerTable : Array ℕ := #[
  221949254,210704665,200078193,190022291,180494694,171457666,162877374,154723370,146968151,139586793,132556638,125857026,
  119469070,113375455,107560271,102008864,96707707,91644287,86807007,82185099,77768545,73548012,69514787,65660726,
  61978205,58460077,55099632,51890563,48826933,45903148,43113932,40454300,37919540,35505192,33207032,31021053,
  28943452,26970616,25099111,23325668,21647174,20060661,18563300,17152389,15825347,14579708,13413112,12323300,
  11308110,10365469,9500356,8706211,7977081,7307556,6692710,6128056,5609497,5133291,4696016,4294538,
  3925987,3587728,3277345,2992617,2731504,2492128,2272761,2071812,1887815,1719419,1565378,1424543,
  1295854,1178333,1071076,973249,884083,802866,728942,661705,600595,545095,494729,449056,
  407671,370199,336296,305644,277950,252945,230382,210034,191693,175167,160282,146879,
  134811,123947,114166,105358,97426,90281,83844,78044,72817,68105,63856,60023,
  56565,53443,50623,48075,45771,43686,41798,40087,38534,37124,35841,34673,
  33608,32635,31745,30929,30179,29489,28852,28263,27717,27210,26737,26295,
  25881,25492,25126,24780,24452,24141,23845,23562,23291,23031,22782,22542,
  22310,22086,21869,21658,21453,21253,21058,20868,20682,20500,20322,20148,
  19977,19809,19644,19482,19323,19166,19012,18860,18710,18562,18416,18272,
  18130,17990,17852,17716,17581,17448,17317,17187,17059,16932,16806,16682,
  16559,16438,16318,16199,16081,15965,15850,15736,15623,15511,15400,15291,
  15183,15076,14970,14865,14761,14658,14556,14455,14355,14256,14157,14059,
  13962,13866,13771,13677,13584,13491,13399,13308,13218,13129,13040,12952,
  12865,12779,12693,12608,12524,12440,12357,12275,12193,12112,12032,11952,
  11873,11794,11716,11639,11562,11486,11410,11335,11261,11187,11114,11041,
  10969,10897,10826,10755,10685,10615,10546,10477,10409,10341,10274,10207,
  10141,10075,10009,9944,9879,9815,9751,9688,9625,9562,9500,9438,
  9377,9316,9255,9195,9135,9075,9016,8957,8899,8841,8783,8726,
  8669,8612,8556,8500,8444,8389,8334,8279,8225,8171,8117,8063]
def upperTable : Array ℕ := #[
  267198133,263031467,258864800,254698133,250531467,246364800,242198133,238031467,233864800,229698133,225531467,221364800,
  217198133,213031467,208864800,204698133,200531467,196364800,192198133,188031467,183864800,179698133,175531467,171364800,
  167198133,163031467,158864800,154698133,150531467,146364800,142198133,138031467,133864800,129698133,125531467,121364800,
  117198133,113031467,108864800,104698133,100531467,96364800,92198133,88031467,83864800,79698133,75531467,71364800,
  67198133,62527950,58184853,54143273,50380086,46874323,43606922,40560511,37719227,35068551,32595170,30286856,
  28132354,26121291,24244090,22491898,20856517,19330348,17906336,16577925,15339015,14183923,13107350,12104350,
  11170303,10300886,9492054,8740018,8041225,7392340,6790233,6231962,5714761,5236026,4793306,4384292,
  4006806,3658795,3338320,3043551,2772758,2524307,2296652,2088330,1897957,1724222,1565883,1421763,
  1290746,1171775,1063845,965933,877112,796543,723467,657196,597105,542628,493250,448504,
  407966,371250,338005,307913,280682,256049,233774,213638,195442,179004,164161,150762,
  138671,127764,117928,109060,101068,93867,87379,81535,76272,71532,67264,63420,
  59957,56837,54025,51490,49203,47138,45273,43586,42059,40676,39421,38280,
  37242,36296,35432,34642,33918,33253,32641,32076,31553,31069,30619,30200,
  29808,29441,29097,28773,28467,28178,27903,27642,27393,27155,26927,26708,
  26498,26295,26099,25910,25727,25549,25376,25208,25044,24884,24728,24576,
  24427,24281,24138,23998,23861,23726,23594,23464,23336,23210,23086,22964,
  22844,22726,22610,22496,22383,22272,22163,22055,21949,21844,21740,21638,
  21537,21438,21340,21243,21147,21053,20960,20868,20777,20687,20598,20511,
  20425,20340,20256,20173,20091,20010,19930,19851,19773,19696,19619,19543,
  19468,19394,19321,19249,19178,19107,19037,18968,18900,18833,18766,18700,
  18635,18571,18507,18444,18382,18320,18259,18199,18139,18080,18022,17964,
  17907,17851,17795,17740,17685,17631,17577,17524,17472,17420,17369,17318,
  17268,17218,17169,17120,17072,17024,16977,16930,16884,16838,16793,16748,
  16704,16660,16616,16573,16530,16488,16446,16405,16364,16323,16283,16243]

def upperSums : Array ℕ := #[
  67183433,62513250,58170153,54128573,50365386,46859623,43592222,40545811,37704527,35053851,32580470,30272156,
  28117654,26106591,24229390,22477198,20841817,19315648,17891636,16563225,15324315,14169223,13092650,12089650,
  11155603,10286186,9477354,8725318,8026525,7377640,6775533,6217262,5700061,5221326,4778606,4369592,
  3992106,3644095,3323620,3028851,2758058,2509607,2281952,2073630,1883257,1709522,1551183,1407063,
  1276046,1157075,1049145,951233,862412,781843,708767,642496,582405,527928,478550,433804,
  393266,356550,323305,293213,265982,241349,219074,198938,180742,164304,149461,136062,
  123971,113064,103228,94360,86368,79167,72679,66835,61572,56832,52564,48720,
  45257,42137,39325,36790,34503,32438,30573,28886,27359,25976,24721,23580,
  22542,21596,20732,19942,19218,18553,17941,17376,16853,16369,15919,15500,
  15108,14741,14397,14073,13767,13478,13203,12942,12693,12455,12227,12008,
  11798,11595,11399,11210,11027,10849,10676,10508,10344,10184,10028,9876,
  9727,9581,9438,9298,9161,9026,8894,8764,8636,8510,8386,8264,
  8144,8026,7910,7796,7683,7572,7463,7355,7249,7144,7040,6938,
  6837,6738,6640,6543,6447,6353,6260,6168,6077,5987,5898,5811,
  5725,5640,5556,5473,5391,5310,5230,5151,5073,4996,4919,4843,
  4768,4694,4621,4549,4478,4407,4337,4268,4200,4133,4066,4000,
  3935,3871,3807,3744,3682,3620,3559,3499,3439,3380,3322,3264,
  3207,3151,3095,3040,2985,2931,2877,2824,2772,2720,2669,2618,
  2568,2518,2469,2420,2372,2324,2277,2230,2184,2138,2093,2048,
  2004,1960,1916,1873,1830,1788,1746,1705,1664,1623,1583,1543,
  1504,1465,1426,1388,1350,1313,1276,1239,1203,1167,1131,1096,
  1061,1026,992,958,924,891,858,825,793,761,729,698,
  667,636,605,575,545,515,486,457,428,399,371,343,
  315,287,260,233,206,179,153,127,101,75,50,25,
  0]
def lowerSums : Array ℕ := #[
  221941244,210696655,200070183,190014281,180486684,171449656,162869364,154715360,146960141,139578783,132548628,125849016,
  119461060,113367445,107552261,102000854,96699697,91636277,86798997,82177089,77760535,73540002,69506777,65652716,
  61970195,58452067,55091622,51882553,48818923,45895138,43105922,40446290,37911530,35497182,33199022,31013043,
  28935442,26962606,25091101,23317658,21639164,20052651,18555290,17144379,15817337,14571698,13405102,12315290,
  11300100,10357459,9492346,8698201,7969071,7299546,6684700,6120046,5601487,5125281,4688006,4286528,
  3917977,3579718,3269335,2984607,2723494,2484118,2264751,2063802,1879805,1711409,1557368,1416533,
  1287844,1170323,1063066,965239,876073,794856,720932,653695,592585,537085,486719,441046,
  399661,362189,328286,297634,269940,244935,222372,202024,183683,167157,152272,138869,
  126801,115937,106156,97348,89416,82271,75834,70034,64807,60095,55846,52013,
  48555,45433,42613,40065,37761,35676,33788,32077,30524,29114,27831,26663,
  25598,24625,23735,22919,22169,21479,20842,20253,19707,19200,18727,18285,
  17871,17482,17116,16770,16442,16131,15835,15552,15281,15021,14772,14532,
  14300,14076,13859,13648,13443,13243,13048,12858,12672,12490,12312,12138,
  11967,11799,11634,11472,11313,11156,11002,10850,10700,10552,10406,10262,
  10120,9980,9842,9706,9571,9438,9307,9177,9049,8922,8796,8672,
  8549,8428,8308,8189,8071,7955,7840,7726,7613,7501,7390,7281,
  7173,7066,6960,6855,6751,6648,6546,6445,6345,6246,6147,6049,
  5952,5856,5761,5667,5574,5481,5389,5298,5208,5119,5030,4942,
  4855,4769,4683,4598,4514,4430,4347,4265,4183,4102,4022,3942,
  3863,3784,3706,3629,3552,3476,3400,3325,3251,3177,3104,3031,
  2959,2887,2816,2745,2675,2605,2536,2467,2399,2331,2264,2197,
  2131,2065,1999,1934,1869,1805,1741,1678,1615,1552,1490,1428,
  1367,1306,1245,1185,1125,1065,1006,947,889,831,773,716,
  659,602,546,490,434,379,324,269,215,161,107,53,
  0]
def AS (i : ℕ) : ℕ := upperSums[i]?.getD 0
def BS (i : ℕ) : ℕ := lowerSums[i]?.getD 0

def L (i : ℕ) : ℕ := lowerTable[i]?.getD 0
def U (i : ℕ) : ℕ := upperTable[i]?.getD 0

def ceilDiv (a b : ℕ) : ℕ := (a+b-1)/b

def localUpper (i : ℕ) : ℕ := ceilDiv (101*L i) (100*(48+i))
def localLower (i : ℕ) : ℕ := ceilDiv (101*U i) (100*(24+i))

def upperRequired (i : ℕ) : ℕ :=
  ceilDiv (massScale*(48-i)) 24 + 1000 + upperTailCost +
    ∑ j∈Finset.Ico (i-48) tableSize,ceilDiv (101*L j) (100*(48+j))

def lowerRequired (i : ℕ) : ℕ :=
  lowerTailCost +
    ∑ k∈Finset.Ico i tableSize,ceilDiv (101*U k) (100*(24+k))

def Lq (i : ℕ) : ℚ := (L i:ℚ)/massScale
def Uq (i : ℕ) : ℚ := (U i:ℚ)/massScale

def localCertificate (i : ℕ) : Prop :=
    AS i = localUpper i + AS (i+1) ∧
    BS i = localLower i + BS (i+1) ∧
    ceilDiv (massScale*(48-i)) 24 + 1000 + upperTailCost + AS (i-48) ≤ U i ∧
    lowerTailCost + BS i ≤ L i ∧
    Lq i ≤ 8*(5/6:ℚ)^(i/6) ∧
    L (i+1) ≤ L i ∧ U (i+1) ≤ U i

instance (i : ℕ) : Decidable (localCertificate i) := by unfold localCertificate; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cells0 : ∀ j : Fin 24, localCertificate (0+(j:ℕ)) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cells1 : ∀ j : Fin 24, localCertificate (24+(j:ℕ)) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cells2 : ∀ j : Fin 24, localCertificate (48+(j:ℕ)) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cells3 : ∀ j : Fin 24, localCertificate (72+(j:ℕ)) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cells4 : ∀ j : Fin 24, localCertificate (96+(j:ℕ)) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cells5 : ∀ j : Fin 24, localCertificate (120+(j:ℕ)) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cells6 : ∀ j : Fin 24, localCertificate (144+(j:ℕ)) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cells7 : ∀ j : Fin 24, localCertificate (168+(j:ℕ)) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cells8 : ∀ j : Fin 24, localCertificate (192+(j:ℕ)) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cells9 : ∀ j : Fin 24, localCertificate (216+(j:ℕ)) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cells10 : ∀ j : Fin 24, localCertificate (240+(j:ℕ)) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cells11 : ∀ j : Fin 24, localCertificate (264+(j:ℕ)) := by decide +kernel

theorem localCertificate_all {i : ℕ} (hi : i < tableSize) : localCertificate i := by
  have hde : i=24*(i/24)+i % 24 := by omega
  have hm : i % 24<24 := Nat.mod_lt _ (by decide)
  have hb : i/24<12 := by unfold tableSize at hi; omega
  rw [hde]
  generalize hq : i/24=k at hb ⊢
  interval_cases k
  · exact cells0 ⟨i % 24,hm⟩
  · exact cells1 ⟨i % 24,hm⟩
  · exact cells2 ⟨i % 24,hm⟩
  · exact cells3 ⟨i % 24,hm⟩
  · exact cells4 ⟨i % 24,hm⟩
  · exact cells5 ⟨i % 24,hm⟩
  · exact cells6 ⟨i % 24,hm⟩
  · exact cells7 ⟨i % 24,hm⟩
  · exact cells8 ⟨i % 24,hm⟩
  · exact cells9 ⟨i % 24,hm⟩
  · exact cells10 ⟨i % 24,hm⟩
  · exact cells11 ⟨i % 24,hm⟩

private theorem sums_exact_at (i : ℕ) (hi : i ≤ tableSize) :
    AS i = ∑ j∈Finset.Ico i tableSize,localUpper j ∧
    BS i = ∑ j∈Finset.Ico i tableSize,localLower j := by
  refine @Nat.decreasingInduction tableSize
    (fun n _ => AS n = ∑ j∈Finset.Ico n tableSize,localUpper j ∧
                BS n = ∑ j∈Finset.Ico n tableSize,localLower j) ?_ ?_ i hi
  · intro n hn ih
    obtain ⟨ha,hb,_,_,_,_,_⟩ := localCertificate_all hn
    rw [ha,hb,ih.1,ih.2,
      ←Finset.sum_Ico_consecutive localUpper (show n ≤ n+1 by omega) (Nat.succ_le_of_lt hn),
      ←Finset.sum_Ico_consecutive localLower (show n ≤ n+1 by omega) (Nat.succ_le_of_lt hn)]
    simp
  · simp only [Finset.Ico_self,Finset.sum_empty]
    decide +kernel

theorem upper_certificate (i : Fin tableSize) : upperRequired i≤ U i := by
  obtain ⟨_,_,h,_,_,_,_⟩ := localCertificate_all i.isLt
  unfold upperRequired
  have he := (sums_exact_at ((i:ℕ)-48) (by omega)).1
  change AS ((i:ℕ)-48)=∑ j∈Finset.Ico ((i:ℕ)-48) tableSize,localUpper j at he
  rw [he] at h
  exact h

theorem lower_certificate (i : Fin tableSize) : lowerRequired i≤ L i := by
  obtain ⟨_,_,_,h,_,_,_⟩ := localCertificate_all i.isLt
  unfold lowerRequired
  rw [(sums_exact_at (i:ℕ) i.isLt.le).2] at h
  exact h

theorem lower_under_tail (i : Fin tableSize) : Lq i≤8*(5/6:ℚ)^((i:ℕ)/6) :=
  (localCertificate_all i.isLt).2.2.2.2.1

theorem upperTailCost_valid :
    (101/100:ℚ)*8*(1/4)*(5/6)^48/((1-5/6)*(2+12))≤(upperTailCost:ℚ)/massScale := by
  decide +kernel

theorem lowerTailCost_valid :
    (101/100:ℚ)^2*8*(1/4)^2*(5/6)^40/
      ((1-5/6)^2*(1+12)*(2+10))≤(lowerTailCost:ℚ)/massScale := by
  decide +kernel

def lowerAtFive : ℚ := 1-Lq 71/(5-1/24)
def edgeUpper : ℚ :=
  ∑ i∈Finset.Ico 16 72,(1+Uq (i-1)/(1+((i-1:ℕ):ℚ)/24))/(95-(i:ℚ))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in

theorem direct_scalar_margin :
    (107/100:ℚ) < 10*(14/25)*(lowerAtFive-edgeUpper/2) := by
  decide +kernel

end Zsqrt3Chen.HinzColemanDirectCertificate

end

section
namespace Zsqrt3Chen.HinzColemanMertensScalar
open scoped BigOperators

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
private theorem harmonic256_upper : harmonic 256<(612435/100000:ℚ) := by
  decide +kernel

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem euler_factor_lower : (14/25:ℝ) < Real.exp (-Real.eulerMascheroniConstant) := by
  have h2 := Real.sum_range_le_log_div (x:=1/3) (by norm_num) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at h2
  have hγ := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 256
  rw [Real.eulerMascheroniSeq',ite_eq_right (by decide : (256:ℕ)≠0)] at hγ
  have hh : (harmonic 256:ℝ)<(612435/100000:ℝ) := by
    have h : (harmonic 256:ℝ)<((612435/100000:ℚ):ℝ) := Rat.cast_lt.mpr harmonic256_upper
    simpa only [Rat.cast_div,Rat.cast_ofNat] using h
  have hlog : Real.log ((256:ℕ):ℝ)=8*Real.log 2 := by
    change Real.log (256:ℝ)=8*Real.log 2
    rw [show (256:ℝ)=2^(8:ℕ) by norm_num,Real.log_pow]
    norm_num
  rw [hlog] at hγ
  have hγ' : Real.eulerMascheroniConstant < (5795/10000:ℝ) := by linarith
  have hL := Real.sum_range_le_log_div (x:=11/39) (by norm_num) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at hL
  have he : Real.log (14/25:ℝ) = -Real.log (25/14:ℝ) := by
    rw [show (14/25:ℝ)=(25/14:ℝ)⁻¹ by norm_num,Real.log_inv]
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mp
  rw [he]
  linarith

end Zsqrt3Chen.HinzColemanMertensScalar

end

section
namespace Zsqrt3Chen.HinzColemanCertifiedMargin
open HinzColemanDirectCertificate HinzColemanMertensScalar HinzMitsuiMertens
open HinzMitsuiUnweightedSector HinzSwitch HinzVaughan HinzDivisorMoment GoldenTypeI
open scoped Classical BigOperators

set_option maxHeartbeats 600000 in
noncomputable def scoreMargin : ℝ := (lowerAtFive:ℝ)-(edgeUpper:ℝ)/2

set_option maxHeartbeats 600000 in
theorem scoreMargin_pos : 0< scoreMargin := by
  have hm : (107/100:ℝ)<10*(14/25)*scoreMargin := by
    have h : ((107/100:ℚ):ℝ)<((10*(14/25)*(lowerAtFive-edgeUpper/2):ℚ):ℝ) :=
      Rat.cast_lt.mpr direct_scalar_margin
    simpa [scoreMargin,Rat.cast_div,Rat.cast_mul,Rat.cast_sub] using h
  nlinarith

set_option maxHeartbeats 600000 in
theorem exact_density_certified_margin {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) :
    ∃ X₀ : ℝ, 1< X₀ ∧ ∀ x≥ X₀, ∀ ξ : GZ, ξ≠0 → normI (prin ξ)≤ x →
      (105/100:ℝ)*paperSwitchSingularFactor ξ/(idealDensity r s*Real.log x) ≤
        scoreMargin*directSieveDensity ξ (x^(1/10:ℝ)) := by
  obtain ⟨X,hX,hV⟩ := direct_density_power_uniform ht hn hr
    (by norm_num : (0:ℝ)<1/10) (by norm_num : (0:ℝ)<1/100)
  have hκ := switch_idealDensity_pos hn hr
  have hM := scoreMargin_pos
  have hm : (107/100:ℝ)<10*(14/25)*scoreMargin := by
    have h : ((107/100:ℚ):ℝ)<((10*(14/25)*(lowerAtFive-edgeUpper/2):ℚ):ℝ) :=
      Rat.cast_lt.mpr direct_scalar_margin
    simpa [scoreMargin,Rat.cast_div,Rat.cast_mul,Rat.cast_sub] using h
  have hE := euler_factor_lower
  have hcoef : (105/100:ℝ)≤(99/100)*10*scoreMargin*Real.exp (-Real.eulerMascheroniConstant) := by
    have he := mul_le_mul_of_nonneg_left hE.le (by positivity : 0≤(99/100:ℝ)*10*scoreMargin)
    nlinarith only [hm,he]
  refine ⟨X,hX,?_⟩
  intro x hx ξ hξ hN
  have hx1 := hX.trans_le hx
  have hx0 := zero_lt_one.trans hx1
  have hLog := Real.log_pos hx1
  have hS := paperSwitchSingularFactor_pos ξ
  have ha := hV x hx ξ hξ hN
  rw [Real.log_rpow hx0] at ha
  have hV' :
      (99/100:ℝ)*(Real.exp (-Real.eulerMascheroniConstant)/idealDensity r s)*
        paperSwitchSingularFactor ξ/((1/10)*Real.log x) ≤ directSieveDensity ξ (x^(1/10:ℝ)) :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [ha])
  calc
    _ ≤ ((99/100)*10*scoreMargin*Real.exp (-Real.eulerMascheroniConstant))*
          paperSwitchSingularFactor ξ/(idealDensity r s*Real.log x) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hS.le) (by positivity)
    _ = scoreMargin*((99/100)*(Real.exp (-Real.eulerMascheroniConstant)/idealDensity r s)*
          paperSwitchSingularFactor ξ/((1/10)*Real.log x)) := by
      field_simp [hκ.ne',hLog.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hV' hM.le

end Zsqrt3Chen.HinzColemanCertifiedMargin

end

section
namespace Zsqrt3Chen.HinzColemanDirectWitness
open HinzColemanDirectCertificate
open scoped Classical BigOperators

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
theorem ceilDiv_ge {a b : ℕ} (hb : 0< b) :
    (a:ℝ)/(b:ℝ)≤ ceilDiv a b := by
  apply (div_le_iff₀ (by exact_mod_cast hb : (0:ℝ)< b)).mpr
  have h := Nat.div_add_mod (a+b-1) b
  have hm := Nat.mod_lt (a+b-1) hb
  have he : a≤ b*((a+b-1)/b) := by omega
  unfold ceilDiv
  exact_mod_cast (he.trans_eq (Nat.mul_comm _ _))

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
noncomputable def lReal (i : ℕ) : ℝ := (L i:ℝ)/massScale
set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
noncomputable def uReal (i : ℕ) : ℝ := (U i:ℝ)/massScale
set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
noncomputable def seed (i : ℕ) : ℝ := max 0 (2-(i:ℝ)/24)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
theorem seed_bound (i : ℕ) : seed i≤(ceilDiv (massScale*(48-i)) 24:ℝ)/massScale := by
  have hM : (0:ℝ)<(massScale:ℝ) := by norm_num [massScale]
  apply (le_div_iff₀ hM).mpr
  unfold seed
  by_cases hi : i≤48
  · have hi' : (i:ℝ)≤48 := by exact_mod_cast hi
    rw [max_eq_right (by linarith)]
    refine (ceilDiv_ge (a:=massScale*(48-i)) (b:=24) (by decide)).trans_eq' ?_
    push_cast [Nat.cast_sub hi]
    ring
  · have hi' : (48:ℝ)≤ i := by exact_mod_cast (le_of_not_ge hi)
    rw [max_eq_left (by linarith),zero_mul]
    positivity

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
theorem witness_upper_real (i : Fin tableSize) :
    seed i+1/100000+(upperTailCost:ℝ)/massScale +
      (101/100:ℝ)*(1/24)*(∑ j∈Finset.Ico ((i:ℕ)-48) tableSize,lReal j/(2+(j:ℝ)/24))
      ≤ uReal i := by
  have hM : (0:ℝ)<(massScale:ℝ) := by norm_num [massScale]
  have hseed := seed_bound (i:ℕ)
  let f (j : ℕ) := (101/100:ℝ)*(1/24)*(lReal j/(2+(j:ℝ)/24))
  have hF (j : ℕ) : f j≤(localUpper j:ℝ)/massScale := by
    have h := div_le_div_of_nonneg_right (ceilDiv_ge (a:=101*L j) (b:=100*(48+j)) (by positivity)) hM.le
    unfold f lReal localUpper
    push_cast at h
    refine h.trans_eq' ?_
    have hj : 0<(48:ℝ)+j := by positivity
    have hj' : 0<(2:ℝ)+j/24 := by positivity
    field_simp [hM.ne',hj.ne',hj'.ne']
    ring
  have hU := upper_certificate i
  unfold upperRequired at hU
  have hU' : ((ceilDiv (massScale*(48-(i:ℕ))) 24:ℝ)+1000+upperTailCost+
      ∑ j∈Finset.Ico ((i:ℕ)-48) tableSize,(localUpper j:ℝ))≤ U i := by
    exact_mod_cast hU
  have hB := div_le_div_of_nonneg_right hU' hM.le
  simp_rw [add_div,Finset.sum_div] at hB
  have hd : (1000:ℝ)/massScale=1/100000 := by norm_num [massScale]
  rw [hd] at hB
  rw [Finset.mul_sum]
  exact (add_le_add (add_le_add (add_le_add hseed le_rfl) le_rfl)
    (Finset.sum_le_sum (fun j _=> hF j))).trans hB

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
theorem witness_lower_real (i : Fin tableSize) :
    (lowerTailCost:ℝ)/massScale +
      (101/100:ℝ)*(1/24)*(∑ k∈Finset.Ico (i:ℕ) tableSize,uReal k/(1+(k:ℝ)/24))
      ≤ lReal i := by
  have hM : (0:ℝ)<(massScale:ℝ) := by norm_num [massScale]
  let f (k : ℕ) := (101/100:ℝ)*(1/24)*(uReal k/(1+(k:ℝ)/24))
  have hF (k : ℕ) : f k≤(localLower k:ℝ)/massScale := by
    have h := div_le_div_of_nonneg_right (ceilDiv_ge (a:=101*U k) (b:=100*(24+k)) (by positivity)) hM.le
    unfold f uReal localLower
    push_cast at h
    refine h.trans_eq' ?_
    have hk : 0<(24:ℝ)+k := by positivity
    have hk' : 0<(1:ℝ)+k/24 := by positivity
    field_simp [hM.ne',hk.ne',hk'.ne']
  have hL := lower_certificate i
  unfold lowerRequired at hL
  have hL' : ((lowerTailCost:ℝ)+ ∑ k∈Finset.Ico (i:ℕ) tableSize,(localLower k:ℝ))≤ L i := by
    exact_mod_cast hL
  have hB := div_le_div_of_nonneg_right hL' hM.le
  simp_rw [add_div,Finset.sum_div] at hB
  rw [Finset.mul_sum]
  exact (add_le_add le_rfl (Finset.sum_le_sum (fun k _=> hF k))).trans hB

end Zsqrt3Chen.HinzColemanDirectWitness

end

section
namespace Zsqrt3Chen.HinzColemanGridContraction
open HinzColemanGridCertificate
open scoped BigOperators

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
noncomputable def h : ℝ := (step:ℝ)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
noncomputable def q : ℝ := (ratio:ℝ)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
private theorem hh : (0:ℝ)< h := by norm_num [h,step]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
private theorem hq : (0:ℝ)< q := by norm_num [q,ratio]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
private theorem hq1 : q<1 := by norm_num [q,ratio]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
noncomputable def upperRows (N k : ℕ) : ℝ :=
  h*∑ j∈Finset.Ico (k-8) N,q^j/(2+h*j)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
noncomputable def lowerRows (N i : ℕ) : ℝ :=
  h*∑ k∈Finset.Ico i N, upperRows N k/(1+h*k)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
private theorem geometric_range (N : ℕ) :
    (∑ j∈Finset.range N,q^j)≤(1-q)⁻¹ := by
  rw [←tsum_geometric_of_lt_one hq.le hq1]
  exact (summable_geometric_of_lt_one hq.le hq1).sum_le_tsum _ (fun n _=> pow_nonneg hq.le _)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
private theorem geometric_block (a b : ℕ) :
    (∑ j∈Finset.Ico a b,q^j)≤ q^a/(1-q) := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [pow_add,←Finset.mul_sum,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (geometric_range _) (pow_nonneg hq.le _)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
private theorem geometric_block_shifted (i N : ℕ) (hi : 8 ≤ i) :
    (∑ k∈Finset.Ico i N,q^(k-8))≤ q^(i-8)/(1-q) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have he : ∀ n : ℕ,i+n-8=(i-8)+n := by omega
  simp only [he,pow_add,←Finset.mul_sum,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (geometric_range _) (pow_nonneg hq.le _)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem upperRows_geometric (N k : ℕ) :
    upperRows N k≤ h*q^(k-8)/((1-q)*(2+h*((k - 8 : ℕ) : ℝ))) := by
  have h₀ := hh
  let a := k-8
  have hp : 0<2+h*(a:ℝ) := by positivity
  calc
    _ ≤ h*∑ j∈Finset.Ico a N,q^j/(2+h*(a:ℝ)) := by
      unfold upperRows
      apply mul_le_mul_of_nonneg_left _ hh.le
      apply Finset.sum_le_sum
      intro j hj
      apply div_le_div_of_nonneg_left (pow_nonneg hq.le _) hp
      have hj' : (a:ℝ)≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
      gcongr
    _ ≤ h*((q^a/(1-q))/(2+h*(a:ℝ))) := by
      rw [←Finset.sum_div]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (geometric_block a N) hp.le) hh.le
    _ = _ := by dsimp [a] at hp ⊢; rw [div_div,←mul_div_assoc]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem lowerRows_geometric (N i : ℕ) (hi : 8 ≤ i) :
    lowerRows N i≤ h^2*q^(i-8)/((1-q)^2*(1+h*i)*(2+h*((i - 8 : ℕ) : ℝ))) := by
  have h₀ := hh
  have hq₀ := hq
  have hq' := sub_pos.mpr hq1
  let E := (1-q)*(1+h*(i:ℝ))*(2+h*((i - 8 : ℕ) : ℝ))
  have hE : 0< E := by dsimp [E]; positivity
  calc
    _ ≤ h*∑ k∈Finset.Ico i N,h*q^(k-8)/E := by
      unfold lowerRows
      apply mul_le_mul_of_nonneg_left _ hh.le
      apply Finset.sum_le_sum
      intro k hk
      have hik := (Finset.mem_Ico.mp hk).1
      have h1 : (i:ℝ)≤ k := by exact_mod_cast hik
      have h2 : ((i - 8 : ℕ) : ℝ)≤((k - 8 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le_sub_right hik 8
      have hN : 0≤ h*q^(k-8) := by positivity
      refine (div_le_div_of_nonneg_right (upperRows_geometric N k) (by positivity)).trans ?_
      rw [div_div]
      apply div_le_div_of_nonneg_left hN hE
      dsimp [E]
      rw [mul_right_comm]
      gcongr
    _ ≤ h*(h*(q^(i-8)/(1-q))/E) := by
      rw [←Finset.sum_div,←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (geometric_block_shifted i N hi) hh.le) hE.le) hh.le
    _ = _ := by
      dsimp [E] at hE ⊢
      field_simp [ne_of_gt (sub_pos.mpr hq1),ne_of_gt (show 0<1+h*(i:ℝ) by positivity),
        ne_of_gt (show 0<2+h*((i - 8 : ℕ) : ℝ) by positivity)]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
private theorem upperFinite_cast (k : ℕ) :
    (upperFinite k:ℝ)=upperRows 32 k +
      h*q^32/((1-q)*(2+h*32)) := by
  unfold upperFinite upperRows h q
  push_cast
  ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
private theorem lowerFinite_cast (i : ℕ) :
    (lowerFinite i:ℝ)=h*(∑ k∈Finset.Ico i 32,(upperFinite k:ℝ)/(1+h*k))+
    h^2*q^24/((1-q)^2*(1+h*32)*(2+h*24)) := by
  unfold lowerFinite h q
  push_cast
  rfl

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem upperRows_small (N k : ℕ) (hN : 32≤ N) (hk : k<32) :
    upperRows N k≤(upperFinite k:ℝ) := by
  have h₀ := hh
  unfold upperRows
  rw [←Finset.sum_Ico_consecutive _ (show k-8≤32 by omega) hN]
  rw [upperFinite_cast,upperRows,mul_add]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ h*(∑ j∈Finset.Ico 32 N,q^j/(2+h*32)) := by
      apply mul_le_mul_of_nonneg_left _ hh.le
      apply Finset.sum_le_sum
      intro j hj
      have hJ : (32:ℝ)≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
      exact div_le_div_of_nonneg_left (pow_nonneg hq.le _) (by positivity)
        (by gcongr)
    _ ≤ h*((q^32/(1-q))/(2+h*32)) := by
      rw [←Finset.sum_div]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (geometric_block 32 N) (by positivity)) hh.le
    _ = _ := by rw [div_div,←mul_div_assoc]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem lowerRows_small (N i : ℕ) (hN : 32≤ N) (hi : i<16) :
    lowerRows N i≤(lowerFinite i:ℝ) := by
  have h₀ := hh
  unfold lowerRows
  rw [←Finset.sum_Ico_consecutive _ (show i≤32 by omega) hN,mul_add,lowerFinite_cast]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hh.le
    exact Finset.sum_le_sum (fun k hk=> div_le_div_of_nonneg_right
      (upperRows_small N k hN (Finset.mem_Ico.mp hk).2) (by positivity))
  · exact lowerRows_geometric N 32 (by decide)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem lowerRows_contractive (N i : ℕ) (hN : 32≤ N) :
    lowerRows N i≤(4/5:ℝ)*q^i := by
  have h₀ := hh
  have hq₀ := hq
  have hq' := sub_pos.mpr hq1
  by_cases hi : i<16
  · have hn : (lowerFinite i:ℝ)<(4/5:ℝ)*q^i := by
      unfold q
      have hn := lowerFinite_lt ⟨i,hi⟩
      change lowerFinite i < (4/5:ℚ)*ratio^i at hn
      have hcast : (lowerFinite i:ℝ)<(((4/5:ℚ)*ratio^i:ℚ):ℝ) := Rat.cast_lt.mpr hn
      simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat] using hcast
    exact (lowerRows_small N i hN hi).trans hn.le
  · have hI : 16 ≤ i := le_of_not_gt hi
    have hi8 : 8 ≤ i := (by decide : (8:ℕ)≤16).trans hI
    have h1 : (16:ℝ)≤ i := by exact_mod_cast hI
    have h2 : (8:ℝ)≤((i - 8 : ℕ) : ℝ) := by exact_mod_cast (show 8 ≤ i-8 by omega)
    have hcert : h^2/((1-q)^2*q^8*(1+h*16)*(2+h*8))<(4/5:ℝ) := by
      unfold h q
      have hc : ((step^2/((1-ratio)^2*ratio^8*(1+step*16)*(2+step*8)) : ℚ):ℝ)<((4/5:ℚ):ℝ) :=
        Rat.cast_lt.mpr lowerGeometric_lt
      push_cast at hc
      exact hc
    have hGe := lowerRows_geometric N i hi8
    refine hGe.trans ?_
    have he : q^i=q^(i-8)*q^8 := by rw [←pow_add,Nat.sub_add_cancel hi8]
    rw [he]
    calc
      _ = (h^2/((1-q)^2*q^8*(1+h*i)*(2+h*((i - 8 : ℕ) : ℝ))))*(q^(i-8)*q^8) := by
        field_simp [hq.ne']
      _ ≤ (h^2/((1-q)^2*q^8*(1+h*16)*(2+h*8)))*(q^(i-8)*q^8) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        gcongr <;> linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hcert.le (by positivity)

end Zsqrt3Chen.HinzColemanGridContraction

end
