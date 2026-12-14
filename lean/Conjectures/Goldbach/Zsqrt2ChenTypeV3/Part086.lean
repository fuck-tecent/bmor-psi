import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part028
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part025
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

section
namespace RootTwoDot.HinzSieveWeightedTail
open MeasureTheory HinzIdealMertens
open scoped Classical BigOperators Interval


theorem abel_upper_tail {a : ℕ→ℝ} {y x : ℝ} (hy : 0≤y) (hyx : y≤x)
    {f : ℝ→ℝ} (hd : ∀ t∈Set.Icc y x,HasDerivAt f (deriv f t) t)
    (hc : ContinuousOn (deriv f) (Set.Icc y x)) :
    (∑ n∈Finset.Ioc ⌊y⌋₊ ⌊x⌋₊,f n*a n) =
      f y*(realPrefix a x-realPrefix a y) +
        ∫ t in y..x, deriv f t*(realPrefix a x-realPrefix a t) := by
  have hI : IntervalIntegrable (deriv f) volume y x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hyx).mpr hc.integrableOn_Icc
  have hp : IntervalIntegrable (fun t => deriv f t * realPrefix a t) volume y x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hyx).mpr
      (integrableOn_mul_sum_Icc (m:=0) a hy hc.integrableOn_Icc)
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht=>hd t (by rwa [Set.uIcc_of_le hyx] at ht)) hI
  have ha := sum_mul_eq_sub_sub_integral_mul (f:=f) a hy hyx
    (fun t ht => (hd t ht).differentiableAt) hc.integrableOn_Icc
  rw [←intervalIntegral.integral_of_le hyx] at ha
  change _ = f x*realPrefix a x-f y*realPrefix a y-
    (∫ t in y..x,deriv f t * realPrefix a t) at ha
  rw [ha]
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub (hI.mul_const _) hp,intervalIntegral.integral_mul_const,hf]
  ring

theorem weighted_upper_from_tails {a : ℕ→ℝ} {y x : ℝ} (hy : 0≤y) (hyx : y≤x)
    {f U : ℝ→ℝ} (hd : ∀ t∈Set.Icc y x,HasDerivAt f (deriv f t) t)
    (hc : ContinuousOn (deriv f) (Set.Icc y x))
    (hf : 0≤f y) (hg : ∀ t∈Set.Icc y x,0≤deriv f t)
    (hU : ContinuousOn U (Set.Icc y x))
    (hbound : ∀ t∈Set.Icc y x,realPrefix a x-realPrefix a t≤U t) :
    (∑ n∈Finset.Ioc ⌊y⌋₊ ⌊x⌋₊,f n*a n) ≤
      f y*U y + ∫ t in y..x,deriv f t*U t := by
  rw [abel_upper_tail hy hyx hd hc]
  apply add_le_add (mul_le_mul_of_nonneg_left (hbound y ⟨le_rfl,hyx⟩) hf)
  refine intervalIntegral.integral_mono_on hyx ?_ ?_ (fun t ht => mul_le_mul_of_nonneg_left (hbound t ht) (hg t ht))
  · have hI : IntervalIntegrable (deriv f) volume y x :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hyx).mpr hc.integrableOn_Icc
    have hp : IntervalIntegrable (fun t => deriv f t*realPrefix a t) volume y x :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hyx).mpr
        (integrableOn_mul_sum_Icc (m:=0) a hy hc.integrableOn_Icc)
    simpa only [mul_sub] using (hI.mul_const (realPrefix a x)).sub hp
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hyx).mpr (hc.mul hU).integrableOn_Icc

end RootTwoDot.HinzSieveWeightedTail

end

section
namespace RootTwoDot.HinzSieveColemanIntegral
open MeasureTheory Set HinzSieveWeightedTail HinzIdealMertens
open scoped Classical Interval BigOperators

noncomputable def test (B : ℝ→ℝ) (x t : ℝ) := Real.log t/Real.log x * B t
noncomputable def tail (C x t : ℝ) := Real.log x/Real.log t - 1 + C*Real.log x/(Real.log t)^2

theorem tail_hasDerivAt {C x t : ℝ} (ht : 1<t) :
    HasDerivAt (tail C x) (-Real.log x/(t*(Real.log t)^2)-
      2*C*Real.log x/(t*(Real.log t)^3)) t := by
  have h0 := (zero_lt_one.trans ht).ne'
  have hl := (Real.log_pos ht).ne'
  have hh := Real.hasDerivAt_log h0
  unfold tail
  convert (((hasDerivAt_const t (Real.log x)).div hh hl).sub_const 1).add
    ((hasDerivAt_const t (C*Real.log x)).div (hh.pow 2) (pow_ne_zero _ hl)) using 1
  simp only [zero_mul,zero_sub,Pi.pow_apply]
  field_simp
  ring

private theorem test_hasDerivAt {B : ℝ→ℝ} {x t b : ℝ} (ht : 1<t) (hB : HasDerivAt B b t) :
    HasDerivAt (test B x) (t⁻¹/Real.log x*B t + Real.log t/Real.log x*b) t := by
  unfold test
  convert ((Real.hasDerivAt_log (zero_lt_one.trans ht).ne').div_const (Real.log x)).mul hB using 1



theorem coleman_tail_integral {B : ℝ→ℝ} {C x y : ℝ}
    (hy : 1<y) (hyx : y≤x) (hC : 0≤C)
    (hB : ∀ t∈Icc y x,DifferentiableAt ℝ B t)
    (hBc : ContinuousOn (deriv B) (Icc y x))
    (hB0 : 0≤B x) (hBx : ∀ t∈Icc y x,B t≤B x) :
    test B x y*tail C x y + (∫ t in y..x,deriv (test B x) t*tail C x t) ≤
      (∫ t in y..x,B t/(t*Real.log t)) + 2*C*B x/Real.log y := by
  let F := test B x
  let U := tail C x
  let F' (t : ℝ) := t⁻¹/Real.log x*B t + Real.log t/Real.log x*deriv B t
  let U' (t : ℝ) := -Real.log x/(t*(Real.log t)^2)-2*C*Real.log x/(t*(Real.log t)^3)
  let A (t : ℝ) := B t/(t*Real.log t)
  let E (t : ℝ) := B t/(t*(Real.log t)^2)
  let K (t : ℝ) := 1/(t*(Real.log t)^2)
  have hx := hy.trans_le hyx
  have hpos (t : ℝ) (h : t∈Icc y x) : 0<t ∧ 0<Real.log t :=
    ⟨zero_lt_one.trans (hy.trans_le h.1),Real.log_pos (hy.trans_le h.1)⟩
  have hL : ContinuousOn Real.log (Icc y x) := fun t ht =>
    (Real.continuousAt_log (hpos t ht).1.ne').continuousWithinAt
  have hBco : ContinuousOn B (Icc y x) := fun t ht => (hB t ht).continuousAt.continuousWithinAt
  have hFC : ContinuousOn F (Icc y x) := (hL.div_const _).mul hBco
  have hUC : ContinuousOn U (Icc y x) := by
    unfold U tail
    have hL2 : ContinuousOn (fun t => (Real.log t)^2) (Icc y x) := hL.pow (2:ℕ)
    exact ((continuousOn_const.div hL (fun t ht=>(hpos t ht).2.ne')).sub continuousOn_const).add
      (continuousOn_const.div hL2 (fun t ht=>pow_ne_zero 2 (hpos t ht).2.ne'))
  have hFd (t : ℝ) (ht : t∈Icc y x) : HasDerivAt F (F' t) t :=
    test_hasDerivAt (hy.trans_le ht.1) (hB t ht).hasDerivAt
  have hUd (t : ℝ) (ht : t∈Icc y x) : HasDerivAt U (U' t) t :=
    tail_hasDerivAt (hy.trans_le ht.1)
  have int_co : ∀ {f : ℝ→ℝ}, ContinuousOn f (Icc y x) → IntervalIntegrable f volume y x :=
    fun h => (intervalIntegrable_iff_integrableOn_Icc_of_le hyx).mpr h.integrableOn_Icc
  have hInv : ContinuousOn (fun t : ℝ=>t⁻¹) (Icc y x) :=
    continuousOn_id.inv₀ (fun t ht=>(hpos t ht).1.ne')
  have hF' : IntervalIntegrable F' volume y x := by
    apply int_co
    exact ((hInv.div_const _).mul hBco).add ((hL.div_const _).mul hBc)
  have hDen (n : ℕ) : ContinuousOn (fun t : ℝ=>t*(Real.log t)^n) (Icc y x) :=
    continuousOn_id.mul (hL.pow n)
  have hDen0 (n : ℕ) (t : ℝ) (ht : t∈Icc y x) : t*(Real.log t)^n≠0 :=
    mul_ne_zero (hpos t ht).1.ne' (pow_ne_zero n (hpos t ht).2.ne')
  have hU' : IntervalIntegrable U' volume y x := by
    apply int_co
    exact (continuousOn_const.div (hDen 2) (hDen0 2)).sub
      (continuousOn_const.div (hDen 3) (hDen0 3))
  have hI' := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    (by simpa only [uIcc_of_le hyx] using hFC) (by simpa only [uIcc_of_le hyx] using hUC)
    (fun t ht=>hFd t (Ioo_subset_Icc_self (by simpa [min_eq_left hyx,max_eq_right hyx] using ht)))
    (fun t ht=>hUd t (Ioo_subset_Icc_self (by simpa [min_eq_left hyx,max_eq_right hyx] using ht))) hF' hU'
  have hInt₁ : IntervalIntegrable (fun t => F' t*U t) volume y x :=
    hF'.mul_continuousOn (by simpa only [uIcc_of_le hyx] using hUC)
  have hInt₂ : IntervalIntegrable (fun t => F t*U' t) volume y x :=
    hU'.continuousOn_mul (by simpa only [uIcc_of_le hyx] using hFC)
  rw [intervalIntegral.integral_add hInt₁ hInt₂] at hI'
  have hD : (∫ t in y..x, deriv F t*U t) = ∫ t in y..x,F' t*U t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hyx] at ht
    change deriv F t*U t=_
    rw [(hFd t ht).deriv]
  have hAi : IntervalIntegrable A volume y x :=
    int_co (hBco.div (continuousOn_id.mul hL) (fun t ht=>mul_ne_zero (hpos t ht).1.ne' (hpos t ht).2.ne'))
  have hEi : IntervalIntegrable E volume y x := int_co (hBco.div (hDen 2) (hDen0 2))
  have hKi : IntervalIntegrable K volume y x := int_co (continuousOn_const.div (hDen 2) (hDen0 2))
  have hFU : (∫ t in y..x,F t*U' t) = -(∫ t in y..x,A t)-2*C*(∫ t in y..x,E t) := by
    calc
      _ = ∫ t in y..x, -A t-2*C*E t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hyx] at ht
        unfold F U' test A E
        field_simp [(Real.log_pos hx).ne',(hpos t ht).1.ne',(hpos t ht).2.ne']
      _ = _ := by
        have hi := intervalIntegral.integral_sub hAi.neg (hEi.const_mul (2*C))
        change (∫ t in y..x, -A t-2*C*E t) =
          (∫ t in y..x,-A t) - (∫ t in y..x,2*C*E t) at hi
        rw [hi,intervalIntegral.integral_neg,intervalIntegral.integral_const_mul]
  have hEnd : F x*U x=C*B x/Real.log x := by
    unfold F U test tail
    field_simp [(Real.log_pos hx).ne']
    ring
  have hKI : (∫ t in y..x,K t)=(Real.log y)⁻¹-(Real.log x)⁻¹ := by
    rw [←integral_inv_div_log_sq hy hx]
    apply intervalIntegral.integral_congr
    intro t ht
    unfold K
    ring
  have hEI : (∫ t in y..x,E t)≤B x*((Real.log y)⁻¹-(Real.log x)⁻¹) := by
    rw [←hKI,←intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hyx hEi (hKi.const_mul _) (fun t ht=>?_ )
    unfold E K
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (hBx t ht) (mul_nonneg (hpos t ht).1.le (sq_nonneg _))
  change F y*U y + (∫ t in y..x,deriv F t*U t) ≤ (∫ t in y..x,A t)+_
  rw [hD]
  rw [hFU,hEnd] at hI'
  have hPos : 0≤C*B x/Real.log x := div_nonneg (mul_nonneg hC hB0) (Real.log_pos hx).le
  have hP : 2*C*(∫ t in y..x,E t)≤2*(C*B x/Real.log y)-2*(C*B x/Real.log x) := by
    refine (mul_le_mul_of_nonneg_left hEI (by positivity : 0≤2*C)).trans_eq ?_
    ring
  have hend (t : ℝ) : 2*(C*B x/Real.log t)=2*C*B x/Real.log t := by ring
  rw [hend y] at hP
  linarith only [hI',hP,hPos]

theorem coleman_weighted_discrete {a : ℕ→ℝ} {B : ℝ→ℝ} {C x y : ℝ}
    (hy : 1<y) (hyx : y≤x) (hC : 0≤C)
    (hB : ∀ t∈Icc y x,DifferentiableAt ℝ B t)
    (hBc : ContinuousOn (deriv B) (Icc y x))
    (hB0 : ∀ t∈Icc y x,0≤B t) (hBx : ∀ t∈Icc y x,B t≤B x)
    (hBd : ∀ t∈Icc y x,0≤deriv B t)
    (hbound : ∀ t∈Icc y x,realPrefix a x-realPrefix a t≤tail C x t) :
    (∑ n∈Finset.Ioc ⌊y⌋₊ ⌊x⌋₊,test B x n*a n) ≤
      (∫ t in y..x,B t/(t*Real.log t)) + 2*C*B x/Real.log y := by
  have hx := hy.trans_le hyx
  have hpos (t : ℝ) (h : t∈Icc y x) : 0<t ∧ 0<Real.log t :=
    ⟨zero_lt_one.trans (hy.trans_le h.1),Real.log_pos (hy.trans_le h.1)⟩
  have hD (t : ℝ) (ht : t∈Icc y x) :=
    test_hasDerivAt (hy.trans_le ht.1) (hB t ht).hasDerivAt (x:=x)
  have hL : ContinuousOn Real.log (Icc y x) := fun t ht =>
    (Real.continuousAt_log (hpos t ht).1.ne').continuousWithinAt
  have hBco : ContinuousOn B (Icc y x) := fun t ht => (hB t ht).continuousAt.continuousWithinAt
  have hInv : ContinuousOn (fun t : ℝ=>t⁻¹) (Icc y x) :=
    continuousOn_id.inv₀ (fun t ht=>(hpos t ht).1.ne')
  have hDco : ContinuousOn (deriv (test B x)) (Icc y x) :=
    (((hInv.div_const _).mul hBco).add ((hL.div_const _).mul hBc)).congr
      (fun t ht=>(hD t ht).deriv)
  have hTco : ContinuousOn (tail C x) (Icc y x) := by
    unfold tail
    have hL2 : ContinuousOn (fun t => (Real.log t)^2) (Icc y x) := hL.pow (2:ℕ)
    exact ((continuousOn_const.div hL (fun t ht=>(hpos t ht).2.ne')).sub continuousOn_const).add
      (continuousOn_const.div hL2 (fun t ht=>pow_ne_zero 2 (hpos t ht).2.ne'))
  have hFy : 0≤test B x y := by
    unfold test
    exact mul_nonneg (div_nonneg (Real.log_pos hy).le (Real.log_pos hx).le) (hB0 _ ⟨le_rfl,hyx⟩)
  have hF' (t : ℝ) (ht : t∈Icc y x) : 0≤deriv (test B x) t := by
    rw [(hD t ht).deriv]
    exact add_nonneg (mul_nonneg (div_nonneg (inv_nonneg.mpr (hpos t ht).1.le) (Real.log_pos hx).le)
      (hB0 t ht)) (mul_nonneg (div_nonneg (hpos t ht).2.le (Real.log_pos hx).le) (hBd t ht))
  exact (weighted_upper_from_tails (zero_lt_one.trans hy).le hyx (fun t ht=>(hD t ht).differentiableAt.hasDerivAt)
    hDco hFy hF' hTco hbound).trans (coleman_tail_integral hy hyx hC hB hBc (hB0 _ ⟨hyx,le_rfl⟩) hBx)

end RootTwoDot.HinzSieveColemanIntegral

end

section
namespace RootTwoDot.HinzColemanPrimeMeasure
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
      exact hL
    · simp [hp,h,lt_of_not_ge h]
      rw [←hL]
      ring



theorem upperMass_zero (N : α→ℕ) (w : α→ℝ) (L : List α) (t : ℝ)
    (hL : ∀ p∈L,(N p:ℝ)≤t) : upperMass N w t L=0 := by
  induction L with
  | nil => simp [upperMass]
  | cons p L ih =>
    rw [upperMass,ite_eq_right (not_lt_of_ge (hL p (by simp))),zero_add]
    exact ih (fun p hp=>hL p (by simp [hp]))


theorem upperMass_eq_window (N : α→ℕ) (w : α→ℝ) (A B : List α) (t : ℝ)
    (ha : ∀ p∈A,t<N p) (hb : ∀ p∈B,(N p:ℝ)≤t) :
    upperMass N w t (A++B)=primeWindowMass w B A := by
  induction A with
  | nil => exact upperMass_zero N w B t hb
  | cons p A ih =>
    rw [List.cons_append,upperMass,primeWindowMass,ite_eq_left (ha p (by simp))]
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

theorem normalizedPrimeCoeff_tail {r s x t : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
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



theorem actual_coleman_prime_measure {r s x y : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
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

end RootTwoDot.HinzColemanPrimeMeasure

end

section
namespace RootTwoDot.HinzColemanRecursionIntegral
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
    (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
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
    (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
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

end RootTwoDot.HinzColemanRecursionIntegral

end

section
namespace RootTwoDot.HinzColemanTailMoment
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

theorem direct_nonneg (p : Id) : 0 ≤ directDensity p := by
  unfold directDensity
  exact inv_nonneg.mpr (by linarith [three_le_sieveNorm p])

theorem exact_mass_inverse_bound {r s x : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (hx : 2≤x) (L : List Id) (hL : L.Nodup) (hP : ∀ p∈L,Prime p) (hN : ∀ p∈L,normI p≤x) :
    (exactMass directDensity L)⁻¹ ≤ allLevelConstant r s * Real.log x := by
  rw [reciprocal_mass_of_list L hL]
  exact sieve_dimension_all ht hn hr hx L.toFinset (fun p hp=>by
    have h := List.mem_toFinset.mp hp
    exact ⟨hP p h,hN p h⟩)

theorem direct_prime_mass_loglog {r s x : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (hx : 2≤x) (L : List Id) (hL : L.Nodup) (hP : ∀ p∈L,Prime p) (hN : ∀ p∈L,normI p≤x) :
    (L.map directDensity).sum≤ Real.log (allLevelConstant r s * Real.log x) := by
  refine (direct_prime_mass_le_neg_log L hP).trans ?_
  rw [←Real.log_inv]
  exact Real.log_le_log (inv_pos.mpr (positive_exactMass L hP))
    (exact_mass_inverse_bound ht hn hr hx L hL hP hN)

end RootTwoDot.HinzColemanTailMoment

end

section
namespace RootTwoDot.HinzColemanGrid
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
theorem normalizedPrimeCoeff_bin {r s x b a : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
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
    (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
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

end RootTwoDot.HinzColemanGrid

end
