import Mathlib
import Conjectures.Goldbach.ZetaZeroCountExplicit

/- AM27. The accepted Goldbach ZetaZeroCountExplicit module supplies the
closed zero count. Under RH we deduce the strict normalized count with an
O(H) discrepancy. Two integrations of finite step functions give the
band-limited double sum. Reflection and a separate diagonal estimate
control the errors in the Gamma quotient.
-/

noncomputable section
namespace AmVariance
open Finset

def rho (y : ℝ) := (1/2:ℂ)+Complex.I*y
def ord (y : ℝ) := analyticOrderNatAt riemannZeta (rho y)
def wt (y : ℝ) : ℝ := ord y
def W (H y z : ℝ) : ℂ :=
  if 2*H ≤ y+z ∧ y+z < 4*H then
    Complex.Gamma (rho y)*Complex.Gamma (rho z)/Complex.Gamma (1+rho y+rho z)
  else 0

def ker (t : ℝ) : ℝ := if 2 ≤ t ∧ t < 4 then 1/t^3 else 0

def base (H : ℝ) (s : Finset ℝ) :=
  ∑ y ∈ s, ∑ z ∈ s, wt y * wt z * ker (y/H+z/H)

def variance (H : ℝ) (s : Finset ℝ) :=
  4*(∑ y ∈ s, ∑ z ∈ s, wt y*wt z*‖W H y z‖^2) -
    2*(∑ y ∈ s, wt y*‖W H y y‖^2)

def full (H : ℝ) (s : Finset ℝ) : Prop :=
  ∀ y, y ∈ s ↔ y ∈ Set.Ioc 0 (4*H) ∧ 0 < ord y

def dist (H : ℝ) (s : Finset ℝ) (t : ℝ) :=
  ∑ y ∈ s, if y/H < t then wt y else 0

structure Good (H L : ℝ) (s : Finset ℝ) : Prop where
  hH : 3 ≤ H
  hL : 100 ≤ L
  hsq : L^2 ≤ H
  all : full H s
  total : (∑ y ∈ s, wt y) ≤ 5*(H*L)
  cdf : ∀ t : ℝ, 0 ≤ t → t ≤ 4 → |dist H s t - (H*L)*t| ≤ 100*H

lemma wt_nonneg (y : ℝ) : 0 ≤ wt y := Nat.cast_nonneg _

end AmVariance
end

noncomputable section
namespace AmVariance
open Finset

private lemma zero_set (rh : RiemannHypothesis) (T : ℝ) (hT : 3 ≤ T) :
    ∃ s : Finset ℝ, (∀ y, y ∈ s ↔ 0 < y ∧ y ≤ T ∧ 0 < ord y) ∧
    |(∑ y ∈ s, wt y)-((T/(2*Real.pi))*Real.log (T/(2*Real.pi*Real.exp 1))+7/8)| ≤
      0.2*Real.log T+5 := by
  classical
  obtain ⟨Z,hZ,hB⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit T hT
  have hz (z : ℂ) (h : z ∈ Z) : rho z.im = z := by
    obtain ⟨_,_,hi,_,he⟩ := (hZ z).mp h
    have hr : z.re = 1/2 := by
      refine rh z he ?_ ?_
      · rintro ⟨n,rfl⟩
        simp at hi
      · rintro rfl
        simp at hi
    apply Complex.ext
    · simp [rho,hr]
    · simp [rho]
  let S := Z.image Complex.im
  refine ⟨S.filter (fun y => 0 < ord y),?_,?_⟩
  · intro y
    rw [mem_filter]
    constructor
    · rintro ⟨hy,ho⟩
      obtain ⟨z,hz',rfl⟩ := mem_image.mp hy
      have h := (hZ z).mp hz'
      exact ⟨h.2.2.1,h.2.2.2.1,ho⟩
    · rintro ⟨hy,ht,ho⟩
      have hn : riemannZeta (rho y) = 0 := by
        by_contra h
        have h' := analyticOrderAt_eq_zero.mpr (Or.inr h)
        simp [ord,analyticOrderNatAt,h'] at ho
      refine ⟨mem_image.mpr ⟨rho y,(hZ _).mpr ?_,by simp [rho]⟩,ho⟩
      refine ⟨?_,?_,?_,?_,hn⟩ <;> norm_num [rho,hy,ht]
  · have hin : Set.InjOn Complex.im (↑Z : Set ℂ) :=
      fun x hx y hy h => (hz x hx).symm.trans ((congrArg rho h).trans (hz y hy))
    have hs : (∑ y ∈ S with 0 < ord y, wt y) = ∑ y ∈ S, wt y :=
      sum_filter_of_ne (fun y _ h => Nat.pos_of_ne_zero (fun h0 => h (by simp [wt,h0])))
    rw [hs,show S = Z.image Complex.im from rfl,sum_image hin]
    have he : (∑ z ∈ Z, wt z.im) = ((∑ z ∈ Z, analyticOrderNatAt riemannZeta z : ℕ):ℝ) := by
      rw [Nat.cast_sum]
      exact sum_congr rfl fun z h => by simp only [wt,ord,hz z h]
    rwa [he]

private lemma zero_cumulative (rh : RiemannHypothesis) (H L T : ℝ)
    (hH : 3 ≤ H) (hdef : L = Real.log H / (2*Real.pi))
    (hT : 3 ≤ T) (ht : T ≤ 4*H) :
    ∃ s : Finset ℝ, (∀ y, y ∈ s ↔ 0 < y ∧ y ≤ T ∧ 0 < ord y) ∧
    |(∑ y ∈ s, wt y)-T*L| ≤ 50*H := by
  obtain ⟨s,hs,hb⟩ := zero_set rh T hT
  refine ⟨s,hs,?_⟩
  have h0 : 0 < H := by linarith
  have ht0 : 0 < T := by linarith
  have hl : Real.log H - Real.log T ≤ H/T - 1 := by
    rw [← Real.log_div h0.ne' ht0.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  have hu : Real.log T - Real.log H ≤ 3 := by
    rw [← Real.log_div ht0.ne' h0.ne']
    have hh : T/H ≤ 4 := (div_le_iff₀ h0).mpr ht
    linarith [Real.log_le_sub_one_of_pos (show 0 < T/H by positivity)]
  have hl' := mul_le_mul_of_nonneg_right hl ht0.le
  rw [sub_mul (H/T),div_mul_cancel₀ _ ht0.ne',one_mul] at hl'
  have hu' := mul_le_mul_of_nonneg_right hu ht0.le
  have hpi : 0 ≤ Real.log (2*Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hpi' : Real.log (2*Real.pi) ≤ 7 := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 2*Real.pi by positivity),Real.pi_lt_four]
  let E := (Real.log T-Real.log H-Real.log (2*Real.pi)-1)*T
  have hE : |E| ≤ 33*H := by
    unfold E
    rw [abs_le]
    constructor <;> linarith only [hl',hu',ht,ht0,h0,mul_nonneg hpi ht0.le,
      mul_le_mul_of_nonneg_right hpi' ht0.le]
  have hE' : |E/(2*Real.pi)| ≤ 33*H := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    exact (div_le_self (abs_nonneg _) (by linarith [Real.pi_gt_three])).trans hE
  have heq : T/(2*Real.pi)*Real.log (T/(2*Real.pi*Real.exp 1)) =
      T*L + E/(2*Real.pi) := by
    rw [Real.log_div ht0.ne' (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_exp,hdef]
    unfold E
    ring
  rw [heq,abs_le] at hb
  rw [abs_le] at hE' ⊢
  constructor <;> linarith [Real.log_le_sub_one_of_pos ht0]

theorem zero_count (rh : RiemannHypothesis) (H L : ℝ) (hH : 3 ≤ H)
    (hL : 100 ≤ L) (hsq : L^2 ≤ H) (hdef : L = Real.log H / (2*Real.pi)) :
    ∃ s : Finset ℝ, Good H L s := by
  classical
  have h0 : 0 < H := by linarith
  have hl : 0 < L := by linarith
  have hLH : L ≤ H := by nlinarith
  obtain ⟨s,hs,hb⟩ := zero_cumulative rh H L (4*H) hH hdef (by linarith) le_rfl
  refine ⟨s,hH,hL,hsq,?_,?_,?_⟩
  · intro y
    rw [hs,Set.mem_Ioc]
    exact (and_assoc ..).symm
  · linarith only [(abs_le.mp hb).2,mul_le_mul_of_nonneg_left hL h0.le,h0]
  · intro t ht ht4
    have hth := mul_le_mul_of_nonneg_right ht4 h0.le
    have hnon : 0 ≤ t*H := mul_nonneg ht h0.le
    let s' := s.filter (fun y => y/H < t)
    have he : dist H s t = ∑ y ∈ s', wt y := by rw [dist,← sum_filter]
    rw [he,abs_le]
    constructor
    · by_cases ht3 : 3 ≤ t*H-1
      · obtain ⟨q,hq,hq'⟩ := zero_cumulative rh H L (t*H-1) hH hdef ht3 (by linarith)
        have hsub : q ⊆ s' := by
          intro y hy
          obtain ⟨hy0,hy1,hyo⟩ := (hq y).mp hy
          exact mem_filter.mpr ⟨(hs y).mpr ⟨hy0,by linarith,hyo⟩,
            (div_lt_iff₀ h0).mpr (by linarith)⟩
        have h := sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => wt_nonneg y)
        linarith only [h,(abs_le.mp hq').1,hLH,h0]
      · have hx := mul_le_mul_of_nonneg_right (le_of_not_ge ht3) hl.le
        have he0 : 0 ≤ ∑ y ∈ s', wt y := sum_nonneg fun y _ => wt_nonneg y
        linarith only [he0,hx,hLH,h0]
    · obtain ⟨q,hq,hq'⟩ := zero_cumulative rh H L (max 3 (t*H)) hH hdef
        (le_max_left ..) (max_le (by linarith) hth)
      have hsub : s' ⊆ q := by
        intro y hy
        obtain ⟨hys,hyt⟩ := mem_filter.mp hy
        obtain ⟨hy0,_,hyo⟩ := (hs y).mp hys
        exact (hq y).mpr ⟨hy0,((div_lt_iff₀ h0).mp hyt).le.trans (le_max_right ..),hyo⟩
      have h := sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => wt_nonneg y)
      have hx := mul_le_mul_of_nonneg_right
        (show max 3 (t*H) ≤ t*H+3 from max_le (by linarith) (by linarith)) hl.le
      linarith only [h,(abs_le.mp hq').2,hx,hLH,h0]

end AmVariance
end

noncomputable section
namespace AmVariance
open MeasureTheory Finset

private lemma step_form (x w : ℝ) (f : ℝ → ℝ) :
    (fun t => (if x < t then w else 0)*f t) =
      (Set.Ioi x).indicator (fun t => w*f t) := by
  ext t
  simp [Set.indicator_apply,ite_mul]

private lemma step_int {a b : ℝ} (hab : a ≤ b) (x w : ℝ) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => (if x < t then w else 0)*f t) volume a b := by
  rw [step_form, intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    (hf.const_mul w)).indicator measurableSet_Ioi

private lemma step_mass {x v : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ v) (w : ℝ) :
    (∫ t in (0:ℝ)..v, if x < t then w else 0) = w * max (v-x) 0 := by
  have hs := step_form x w (fun _ => 1)
  simp only [mul_one] at hs
  rw [intervalIntegral.integral_of_le hv, hs, setIntegral_indicator measurableSet_Ioi,
    Set.Ioc_inter_Ioi,max_eq_right hx, setIntegral_const, Real.volume_real_Ioc,smul_eq_mul,mul_comm]

private lemma dist_int (H v : ℝ) (s : Finset ℝ) (hv : 0 ≤ v) :
    IntervalIntegrable (dist H s) volume 0 v := by
  unfold dist
  rw [← Finset.sum_fn]
  refine IntervalIntegrable.sum _ fun y _ => ?_
  simpa only [mul_one] using step_int hv (y/H) (wt y) (fun _ => 1) intervalIntegrable_const

private lemma err_int {f g : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (he : ∀ x ∈ Set.Icc a b, |f x-g x| ≤ C) :
    |(∫ x in a..b, f x) - (∫ x in a..b, g x)| ≤ (b-a)*C := by
  rw [← intervalIntegral.integral_sub hf hg]
  apply (intervalIntegral.abs_integral_le_integral_abs hab).trans
  have hi := intervalIntegral.integral_mono_on hab (hf.sub hg).abs
    (intervalIntegrable_const (c:=C)) he
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using hi

private lemma moment {H L : ℝ} {s : Finset ℝ} (h : Good H L s)
    {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 4) :
    |(∑ y ∈ s, wt y * max (v-y/H) 0) - H*L*v^2/2| ≤ 400*H := by
  have hp : 0 < H := by linarith [h.hH]
  have e := err_int hv (dist_int H v s hv)
    ((show Continuous (fun x : ℝ => H*L*x) by fun_prop).intervalIntegrable 0 v (μ:=volume)) (C:=100*H) (fun t ht => h.cdf t ht.1 (ht.2.trans hv'))
  have h0 : (∫ t in (0:ℝ)..v, dist H s t) = ∑ y ∈ s, wt y * max (v-y/H) 0 := by
    simp only [dist]
    rw [intervalIntegral.integral_finsetSum]
    · apply sum_congr rfl
      intro y hy
      exact step_mass (div_nonneg ((h.all y).mp hy).1.1.le hp.le) hv _
    · intro y _
      simpa only [mul_one] using step_int hv (y/H) (wt y) (fun _ => 1) intervalIntegrable_const
  have h1 : (∫ t in (0:ℝ)..v, H*L*t) = H*L*v^2/2 := by
    rw [intervalIntegral.integral_const_mul,integral_id]
    ring
  rw [h0,h1] at e
  exact e.trans (by nlinarith)

def pairDist (H : ℝ) (s : Finset ℝ) (t : ℝ) :=
  ∑ y ∈ s, ∑ z ∈ s, if y/H+z/H < t then wt y * wt z else 0

lemma pair_count {H L : ℝ} {s : Finset ℝ} (h : Good H L s)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 4) :
    |pairDist H s t - (H*L)^2*t^2/2| ≤ 900*H*(H*L) := by
  have hp : 0 < H := by linarith [h.hH]
  have hl : 0 < L := by linarith [h.hL]
  have hy (y : ℝ) (hy : y ∈ s) : 0 ≤ y/H :=
    div_nonneg ((h.all y).mp hy).1.1.le hp.le
  let r := fun y => max (t-y/H) 0
  have he : pairDist H s t = ∑ y ∈ s, wt y * dist H s (r y) := by
    refine sum_congr rfl fun y _ => ?_
    rw [dist,mul_sum]
    refine sum_congr rfl fun z hz => ?_
    have eq : y/H+z/H < t ↔ z/H < r y := by
      rw [show r y = max (t-y/H) 0 from rfl, lt_max_iff]
      simp only [not_lt.mpr (hy z hz), or_false]
      constructor <;> intro hu <;> linarith
    simp only [eq,mul_ite,mul_zero]
  have e : |pairDist H s t - H*L*(∑ y ∈ s, wt y * r y)| ≤ 500*H*(H*L) := by
    rw [he,mul_sum,← sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ y ∈ s, wt y * (100*H) := by
        refine sum_le_sum fun y hy' => ?_
        have hh := h.cdf (r y) (le_max_right _ _)
          (max_le (by linarith [hy y hy']) (by norm_num))
        rw [show wt y * dist H s (r y) - H*L*(wt y*r y) =
          wt y * (dist H s (r y) - H*L*r y) by ring, abs_mul, abs_of_nonneg (wt_nonneg y)]
        exact mul_le_mul_of_nonneg_left hh (wt_nonneg y)
      _ ≤ _ := by
        rw [← sum_mul]
        exact (mul_le_mul_of_nonneg_right h.total (by positivity : 0 ≤ 100*H)).trans_eq (by ring)
  have e' : |H*L*(∑ y ∈ s, wt y * r y) - (H*L)^2*t^2/2| ≤ 400*H*(H*L) := by
    rw [show (H*L)^2*t^2/2 = H*L*(H*L*t^2/2) by ring,← mul_sub,abs_mul,
      abs_of_pos (mul_pos hp hl),mul_comm (400*H)]
    exact mul_le_mul_of_nonneg_left (moment h ht ht') (by positivity)
  exact (abs_sub_le _ _ _).trans ((add_le_add e e').trans_eq (by ring))

private def rate (t : ℝ) := 3/t^4

private lemma rate_cont {a : ℝ} (ha : 2 ≤ a) : ContinuousOn rate (Set.Icc a 4) := by
  unfold rate
  apply ContinuousOn.div continuousOn_const (continuousOn_id.pow 4)
  intro t ht
  have ht' : 0 < t := by linarith [ht.1]
  exact pow_ne_zero _ ht'.ne'

private lemma rate_integral {a : ℝ} (ha : 2 ≤ a) (hb : a ≤ 4) :
    (∫ t in a..4, rate t) = 1/a^3 - 1/4^3 := by
  have e : (∫ t in a..4, rate t) = (-1/(4:ℝ)^3) - (-1/a^3) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x => -1/x^3) ?_
      ((rate_cont ha).intervalIntegrable_of_Icc hb)
    intro t ht
    rw [Set.uIcc_of_le hb] at ht
    have ht' : 0 < t := by linarith [ht.1]
    have hd := (hasDerivAt_const t (-1:ℝ)).div ((hasDerivAt_id' t).pow 3) (pow_ne_zero _ ht'.ne')
    convert hd using 1
    unfold rate
    simp only [Pi.pow_apply]
    field_simp
    ring
  rw [e]
  ring

private lemma rate_weight (A : ℝ) :
    (∫ t in (2:ℝ)..4, A^2*t^2/2 * rate t) = 3*A^2/8 := by
  have hn : (2:ℝ) ≤ 4 := by norm_num
  have e : (∫ t in (2:ℝ)..4, A^2*t^2/2 * rate t) =
      (-3*A^2/2/4) - (-3*A^2/2/2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x => -3*A^2/2/x) ?_
      ((ContinuousOn.mul (show ContinuousOn (fun x : ℝ => A^2*x^2/2) _ by fun_prop)
        (rate_cont le_rfl)).intervalIntegrable_of_Icc hn)
    intro t ht
    rw [Set.uIcc_of_le hn] at ht
    have ht' : 0 < t := by linarith [ht.1]
    have hd := (hasDerivAt_const t (-3*A^2/2)).div (hasDerivAt_id' t) ht'.ne'
    convert hd using 1
    unfold rate
    field_simp
    ring
  rw [e]
  ring

private lemma integrate_atom (x w : ℝ) :
    w*ker x = (if x < 4 then w else 0)/4^3 - (if x < 2 then w else 0)/2^3 +
      ∫ t in (2:ℝ)..4, (if x < t then w else 0)*rate t := by
  have hn : (2:ℝ) ≤ 4 := by norm_num
  rw [step_form,intervalIntegral.integral_of_le hn,setIntegral_indicator measurableSet_Ioi,
    Set.Ioc_inter_Ioi]
  by_cases h : x < 2
  · have h' : x < 4 := by linarith
    rw [max_eq_left h.le,← intervalIntegral.integral_of_le hn,
      intervalIntegral.integral_const_mul, rate_integral le_rfl hn]
    simp only [ker,not_le.mpr h,false_and,ite_false,h',ite_true,h]
    ring
  have hx := le_of_not_gt h
  rw [max_eq_right hx]
  by_cases h' : x < 4
  · rw [← intervalIntegral.integral_of_le h'.le,
      intervalIntegral.integral_const_mul,rate_integral hx h'.le]
    simp only [ker,hx,h',true_and,ite_true,ite_eq_right h]
    ring
  · rw [Set.Ioc_eq_empty_of_le (le_of_not_gt h'), setIntegral_empty]
    simp [ker,h,h']

private lemma rate_pair_int (H : ℝ) (s : Finset ℝ) :
    IntervalIntegrable (fun t => pairDist H s t * rate t) volume 2 4 := by
  have hn : (2:ℝ) ≤ 4 := by norm_num
  simpa only [pairDist, Finset.sum_fn, Finset.sum_mul] using
    (IntervalIntegrable.sum s (f:=fun y t =>
      ∑ z ∈ s, (if y/H+z/H < t then wt y*wt z else 0)*rate t) (fun y _ => by
        rw [← Finset.sum_fn]
        exact IntervalIntegrable.sum s fun z _ =>
          step_int hn _ _ rate ((rate_cont le_rfl).intervalIntegrable_of_Icc hn)))

private lemma layer (H : ℝ) (s : Finset ℝ) :
    base H s = pairDist H s 4 / 4^3 - pairDist H s 2 / 2^3 +
      ∫ t in (2:ℝ)..4, pairDist H s t * rate t := by
  have hn : (2:ℝ) ≤ 4 := by norm_num
  have hstep (y z : ℝ) : IntervalIntegrable
      (fun t => (if y/H+z/H < t then wt y*wt z else 0)*rate t) volume 2 4 :=
    step_int hn _ _ rate ((rate_cont le_rfl).intervalIntegrable_of_Icc hn)
  have hs (y : ℝ) : IntervalIntegrable
      (fun t => ∑ z ∈ s, (if y/H+z/H < t then wt y*wt z else 0)*rate t) volume 2 4 := by
    rw [← Finset.sum_fn]
    exact IntervalIntegrable.sum _ (fun z _ => hstep y z)
  simp only [pairDist, base, Finset.sum_div,Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum (fun y _ => hs y)]
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun z _ => hstep y z)]
  rw [← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun z _ => integrate_atom _ _

theorem base_bound {H L : ℝ} {s : Finset ℝ} (h : Good H L s) :
    |base H s - (H*L)^2/4| ≤ 3000*H*(H*L) := by
  have hp : 0 < H := by linarith [h.hH]
  have hl : 0 < L := by linarith [h.hL]
  have hn : (2:ℝ) ≤ 4 := by norm_num
  have h2 := abs_le.mp (pair_count h (by norm_num : (0:ℝ) ≤ 2) hn)
  have h4 := abs_le.mp (pair_count h (by norm_num : (0:ℝ) ≤ 4) le_rfl)
  have hi := err_int hn (rate_pair_int H s)
    ((ContinuousOn.mul (show ContinuousOn (fun x : ℝ => (H*L)^2*x^2/2) _ by fun_prop)
      (rate_cont le_rfl)).intervalIntegrable_of_Icc hn) (C:=900*H*(H*L))
  have hb : ∀ t ∈ Set.Icc (2:ℝ) 4,
      |pairDist H s t * rate t - (H*L)^2*t^2/2 * rate t| ≤ 900*H*(H*L) := by
    intro t ht
    have ht' : 0 < t := by linarith [ht.1]
    have hr : |rate t| ≤ 1 := by
      unfold rate
      rw [abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
      have ht4 := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) ht.1 4
      linarith
    rw [← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hr).trans
      (pair_count h ht'.le ht.2)
  specialize hi hb
  simp only [Pi.mul_apply, rate_weight] at hi
  rw [layer]
  rw [abs_le] at hi ⊢
  constructor <;> linarith [show 0 ≤ H*(H*L) by positivity]
end AmVariance
end

noncomputable section
namespace AmVariance
open Finset

def cutSmall (L y : ℝ) : ℝ := if y < L then 1 else 0

def Reflected (H L : ℝ) (s : Finset ℝ) : Prop :=
  ∀ y ∈ s, ∀ z ∈ s, |H^3*‖W H y z‖^2 - 2*Real.pi*ker (y/H+z/H)| ≤
    100*(cutSmall L y + cutSmall L z + 1/L)

private lemma small_mass {H L : ℝ} {s : Finset ℝ} (h : Good H L s) :
    (∑ y ∈ s, wt y * cutSmall L y) ≤ 101*H := by
  have hp : 0 < H := by linarith [h.hH]
  have hl : 0 < L := by linarith [h.hL]
  have hu : L/H ≤ 4 := by
    rw [div_le_iff₀ hp]
    nlinarith [h.hsq,h.hL]
  have hb := (abs_le.mp (h.cdf (L/H) (by positivity) hu)).2
  have e : (∑ y ∈ s, wt y*cutSmall L y) = dist H s (L/H) := by
    simp [dist,cutSmall,div_lt_div_iff_of_pos_right hp,mul_ite]
  rw [e]
  rw [show H*L*(L/H) = L^2 by field_simp] at hb
  linarith [h.hsq]

private lemma weight_sum {H L : ℝ} {s : Finset ℝ} (h : Good H L s) :
    (∑ y ∈ s, ∑ z ∈ s, wt y*wt z*(cutSmall L y+cutSmall L z+1/L)) ≤
      1035*H*(H*L) := by
  have hp : 0 < H := by linarith [h.hH]
  have hl : 0 < L := by linarith [h.hL]
  have hw : 0 ≤ ∑ y ∈ s, wt y := sum_nonneg fun y _ => wt_nonneg y
  have hw' : 0 ≤ ∑ y ∈ s, wt y*cutSmall L y :=
    sum_nonneg fun y _ => mul_nonneg (wt_nonneg y) (by unfold cutSmall; split <;> norm_num)
  have ha := mul_le_mul (small_mass h) h.total hw (show 0 ≤ 101*H by positivity)
  have hb := mul_le_mul h.total (small_mass h) hw' (show 0 ≤ 5*(H*L) by positivity)
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul h.total h.total hw
      (show 0 ≤ 5*(H*L) by positivity)) (show 0 ≤ 1/L by positivity)
  refine le_trans ?_ ((add_le_add (add_le_add ha hb) hc).trans_eq ?_)
  · apply le_of_eq
    simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
  · field_simp
    ring

private def doubleSum (H : ℝ) (s : Finset ℝ) :=
  ∑ y ∈ s, ∑ z ∈ s, wt y*wt z*‖W H y z‖^2

private def singleSum (H : ℝ) (s : Finset ℝ) :=
  ∑ y ∈ s, wt y*‖W H y y‖^2

private lemma off_err {H L : ℝ} {s : Finset ℝ} (h : Good H L s) (hr : Reflected H L s) :
    |H^3 * doubleSum H s - 2*Real.pi * base H s| ≤ 103500*H*(H*L) := by
  have he := mul_le_mul_of_nonneg_left (weight_sum h) (by norm_num : (0:ℝ) ≤ 100)
  refine le_trans ?_ (he.trans_eq (by ring))
  simp only [doubleSum,base,mul_sum,← sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun y hy => ?_
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun z hz => ?_
  rw [show H^3*(wt y*wt z*‖W H y z‖^2) - 2*Real.pi*(wt y*wt z*ker (y/H+z/H)) =
    (wt y*wt z)*(H^3*‖W H y z‖^2 - 2*Real.pi*ker (y/H+z/H)) by ring,
    abs_mul,abs_of_nonneg (mul_nonneg (wt_nonneg y) (wt_nonneg z))]
  exact (mul_le_mul_of_nonneg_left (hr y hy z hz)
    (mul_nonneg (wt_nonneg y) (wt_nonneg z))).trans_eq (by ring)

private lemma diag_err {H L : ℝ} {s : Finset ℝ} (h : Good H L s) (hr : Reflected H L s) :
    |H^3 * singleSum H s| ≤ 2000*H*(H*L) := by
  have hp : 0 < H := by linarith [h.hH]
  have hl : 0 < L := by linarith [h.hL]
  have hker (t : ℝ) : ker t ≤ 1 := by
    unfold ker
    split
    · rename_i ht
      have hpos : 0 < t := by linarith [ht.1]
      rw [div_le_iff₀ (by positivity)]
      linarith [pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) ht.1 3]
    · norm_num
  unfold singleSum
  rw [mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ y ∈ s, wt y * 400 := by
      refine sum_le_sum fun y hy => ?_
      have he := (abs_le.mp (hr y hy y hy)).2
      have hx : cutSmall L y ≤ 1 := by unfold cutSmall; split <;> norm_num
      have hw := mul_le_mul_of_nonneg_left (hker (y/H+y/H))
        (by positivity : 0 ≤ 2*Real.pi)
      have hb : 1/L ≤ 1 := by rw [div_le_iff₀ hl]; linarith [h.hL]
      have hv : H^3*‖W H y y‖^2 ≤ 400 := by linarith [Real.pi_lt_four]
      have hy0 := wt_nonneg y
      rw [abs_of_nonneg (by positivity)]
      exact (show H^3*(wt y*‖W H y y‖^2) = wt y*(H^3*‖W H y y‖^2) by ring).trans_le
        (mul_le_mul_of_nonneg_left hv hy0)
    _ ≤ _ := by
      rw [← sum_mul]
      linarith [h.total,mul_le_mul_of_nonneg_right h.hH (mul_pos hp hl).le, mul_pos hp hl]

theorem variance_approx {H L : ℝ} {s : Finset ℝ} (h : Good H L s) (hr : Reflected H L s) :
    |H^3 * variance H s - 2*Real.pi*(H*L)^2| ≤ 600000*H*(H*L) := by
  have hp : 0 < H := by linarith [h.hH]
  have hl : 0 < L := by linarith [h.hL]
  have ho := abs_le.mp (off_err h hr)
  have hd := abs_le.mp (diag_err h hr)
  have hb := mul_le_mul_of_nonneg_left (base_bound h) Real.pi_pos.le
  rw [← abs_of_pos Real.pi_pos, ← abs_mul, abs_of_pos Real.pi_pos] at hb
  have hi := abs_le.mp (hb.trans (mul_le_mul_of_nonneg_right Real.pi_lt_four.le
    (show 0 ≤ 3000*H*(H*L) by positivity)))
  change |H^3 * (4*doubleSum H s - 2*singleSum H s) - 2*Real.pi*(H*L)^2| ≤ _
  rw [abs_le]
  constructor <;> linarith only [ho.1,ho.2,hd.1,hd.2,hi.1,hi.2,
    show 0 ≤ H*(H*L) by positivity]

end AmVariance
end

namespace AmVariance
noncomputable section

lemma gamma_half (y : ℝ) :
    ‖Complex.Gamma (rho y)‖^2 = Real.pi / Real.cosh (Real.pi*y) := by
  have h := congrArg norm (Complex.Gamma_mul_Gamma_one_sub (rho y))
  have hc : 1 - rho y = (starRingEnd ℂ) (rho y) := by
    unfold rho
    rw [map_add,map_div₀,map_one,map_ofNat,map_mul,Complex.conj_I,Complex.conj_ofReal]
    ring
  have hp : (Real.pi:ℂ) * rho y = (Real.pi:ℂ)/2 - -(((Real.pi*y:ℝ):ℂ)*Complex.I) := by
    unfold rho
    push_cast
    ring
  rw [hc,Complex.Gamma_conj,norm_mul,Complex.norm_conj,←sq,norm_div,hp,Complex.sin_pi_div_two_sub,
    Complex.cos_neg,Complex.cos_mul_I,←Complex.ofReal_cosh,Complex.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_of_nonneg (Real.cosh_pos _).le] at h
  exact h

lemma gamma_two {t : ℝ} (ht : 0 < t) :
    ‖Complex.Gamma (1+(t:ℂ)*Complex.I+1)‖^2 =
    (1+t^2)*(Real.pi*t/Real.sinh (Real.pi*t)) := by
  have hn : 1+(t:ℂ)*Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have eq : ‖1+(t:ℂ)*Complex.I‖^2 = 1+t^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply];simp [sq]
  rw [Complex.Gamma_add_one _ hn,norm_mul,mul_pow,eq,
    Conjectures.Goldbach.ZetaZeroCountExplicitAux.TernaryGoldbach.RSBounds.BacklundGammaBaseline.norm_Gamma_one_add_mul_I_sq ht]

lemma gamma_pair (y z : ℝ) (hy : 0 < y) (hz : 0 < z) :
    ‖Complex.Gamma (rho y)*Complex.Gamma (rho z)/Complex.Gamma (1+rho y+rho z)‖^2 =
      Real.pi*(Real.tanh (Real.pi*y)+Real.tanh (Real.pi*z))/((y+z)*(1+(y+z)^2)) := by
  have ht : 0 < y+z := by positivity
  have he : 1+rho y+rho z = 1+((y+z:ℝ):ℂ)*Complex.I+1 := by
    unfold rho; push_cast; ring
  have h1 := Real.cosh_pos (Real.pi*y)
  have h2 := Real.cosh_pos (Real.pi*z)
  have h3 := Real.pi_pos
  rw [he,norm_div,norm_mul,div_pow,mul_pow,gamma_half,gamma_half,gamma_two ht,
    Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    mul_add Real.pi y z, Real.sinh_add,←mul_add Real.pi y z]
  have h4 := Real.sinh_pos_iff.mpr (mul_pos h3 hy)
  have h5 := Real.sinh_pos_iff.mpr (mul_pos h3 hz)
  field_simp


lemma tanh_error {L y : ℝ} (hL : 0 < L) (hy : 0 < y) :
    1-Real.tanh (Real.pi*y) ≤ (if y < L then 1 else 0) + 1/L := by
  have h : 0 < Real.pi*y := mul_pos Real.pi_pos hy
  rw [Real.tanh_eq_sinh_div_cosh]
  split
  · exact le_trans (sub_le_self _ (div_nonneg (Real.sinh_pos_iff.mpr h).le
      (Real.cosh_pos _).le)) (le_add_of_nonneg_right (by positivity))
  · rename_i hyl
    have hh : L ≤ Real.exp (Real.pi*y) := by
      apply le_trans _ (Real.add_one_le_exp _)
      nlinarith [not_lt.mp hyl, Real.pi_gt_three]
    rw [zero_add,show 1-Real.sinh (Real.pi*y)/Real.cosh (Real.pi*y) =
        (Real.cosh (Real.pi*y)-Real.sinh (Real.pi*y))/Real.cosh (Real.pi*y) by
          rw [sub_div,div_self (Real.cosh_pos _).ne'],
      show Real.cosh (Real.pi*y) - Real.sinh (Real.pi*y) = Real.exp (-(Real.pi*y)) by
        rw [Real.cosh_eq,Real.sinh_eq];ring]
    apply (div_le_self (Real.exp_pos _).le (Real.one_le_cosh _)).trans
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ hL hh


lemma scalar_error {H L t a b : ℝ} (hH : 0 < H) (hL : 100 ≤ L) (hsq : L^2 ≤ H)
    (ht : H ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ 1) (hb' : b ≤ 1) :
    |H^3 * (Real.pi*(a+b)/(t*(1+t^2))) - 2*Real.pi*(1/(t/H)^3)| ≤
         4*((1-a)+(1-b)+2/L) := by
  have ht' := hH.trans_le ht
  have hl : 0 < L := by linarith
  have ht2 : L ≤ 1+t^2 := by nlinarith [sq_nonneg (t-1),mul_nonneg (show 0 ≤ L-1 by linarith) hl.le]
  have he : (a+b)/(1+t^2) ≤ 2/L := by
    exact (div_le_div_of_nonneg_right (by linarith : a+b ≤ 2) (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) hl ht2)
  have hh : 0 ≤ (1-a)+(1-b)+(a+b)/(1+t^2) := by
    exact add_nonneg (add_nonneg (by linarith) (by linarith)) (by positivity)
  rw [show H^3 * (Real.pi*(a+b)/(t*(1+t^2))) - 2*Real.pi*(1/(t/H)^3) =
        -(Real.pi*(H/t)^3 * ((1-a)+(1-b)+(a+b)/(1+t^2))) by field_simp; ring,
      abs_neg,abs_of_nonneg (by have := Real.pi_pos; positivity)]
  apply mul_le_mul _ (add_le_add_right he _) hh (by norm_num)
  apply le_trans _ Real.pi_lt_four.le
  exact mul_le_of_le_one_right Real.pi_pos.le
    (pow_le_one₀ (by positivity) (div_le_one_of_le₀ ht ht'.le))


theorem reflect (H L y z : ℝ) (hH : 3 ≤ H) (hL : 100 ≤ L) (hsq : L^2 ≤ H)
    (hy : 0 < y) (hz : 0 < z) :
    |H^3*‖W H y z‖^2 - 2*Real.pi*ker (y/H+z/H)| ≤
      100*((if y < L then 1 else 0)+(if z < L then 1 else 0)+1/L) := by
  have h : 0 < H := by linarith
  have hl : 0 < L := by linarith
  have he : 0 ≤ (if y < L then (1:ℝ) else 0) := by split <;> norm_num
  have he' : 0 ≤ (if z < L then (1:ℝ) else 0) := by split <;> norm_num
  have hpos (t : ℝ) (ht : 0 < t) : 0 ≤ Real.tanh (Real.pi*t) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ht)).le (Real.cosh_pos _).le
  unfold W ker
  rw [←add_div]
  simp only [le_div_iff₀ h,div_lt_iff₀ h]
  by_cases hc : 2*H ≤ y+z ∧ y+z < 4*H
  · rw [ite_eq_left hc,ite_eq_left hc,gamma_pair y z hy hz]
    apply (scalar_error h hL hsq (show H ≤ y+z by linarith [hc.1]) (hpos y hy)
      (hpos z hz) (Real.tanh_lt_one _).le (Real.tanh_lt_one _).le).trans
    rw [show (2:ℝ)/L = 2*(1/L) by ring]
    linarith only [tanh_error hl hy,tanh_error hl hz,he,he',show 0 ≤ 1/L by positivity]
  · rw [ite_eq_right hc,ite_eq_right hc, norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
      mul_zero, mul_zero,sub_zero,abs_zero]
    positivity

end
end AmVariance

noncomputable section
namespace AmVariance

lemma result (hr : ∀ (H L y z : ℝ), 3 ≤ H → 100 ≤ L → L^2 ≤ H → 0 < y → 0 < z →
    |H^3*‖W H y z‖^2 - 2*Real.pi*ker (y/H+z/H)| ≤
      100*((if y < L then 1 else 0)+(if z < L then 1 else 0)+1/L))
    (rh : RiemannHypothesis) (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ H : ℝ, T ≤ H → ∃ s : Finset ℝ, full H s ∧
      |H * variance H s / (Real.log H)^2 - 1/(2*Real.pi)| ≤ ε := by
  refine ⟨max 3 (Real.exp ((100 + 600000/ε)*(2*Real.pi))),
    (show (2:ℝ) ≤ 3 by norm_num).trans (le_max_left ..), ?_⟩
  intro H hT
  obtain ⟨hH,hT⟩ := max_le_iff.mp hT
  have hp : 0 < H := by linarith
  let L := Real.log H / (2*Real.pi)
  have hbig : 100 + 600000/ε ≤ L := by
    rw [show L = Real.log H / (2*Real.pi) from rfl, le_div_iff₀ (by positivity)]
    exact (Real.le_log_iff_exp_le hp).mpr hT
  have hL : 100 ≤ L := by linarith [show 0 < 600000/ε by positivity]
  have hl : 0 < L := by linarith
  have eq : Real.log H = 2*Real.pi*L := by unfold L; field_simp
  have hsq : L^2 ≤ H := by
    have h : L ≤ Real.exp (Real.log H / 2) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      rw [eq]
      nlinarith [Real.pi_gt_three]
    refine (pow_le_pow_left₀ hl.le h 2).trans_eq ?_
    rw [sq, ← Real.exp_add,add_halves,Real.exp_log hp]
  obtain ⟨s,h⟩ := zero_count rh H L hH hL hsq rfl
  refine ⟨s,h.all,?_⟩
  have hrf : Reflected H L s := fun y hy z hz =>
    hr H L y z hH hL hsq ((h.all y).mp hy).1.1 ((h.all z).mp hz).1.1
  have hb := variance_approx h hrf
  have he : 600000 ≤ L*ε := (div_le_iff₀ hε).mp (by linarith)
  have hc : 1 ≤ (2*Real.pi)^2 := by nlinarith [Real.pi_gt_three]
  rw [eq, show H * variance H s / (2*Real.pi*L)^2 - 1/(2*Real.pi) =
    (H^3 * variance H s - 2*Real.pi*(H*L)^2) / (H^2*(2*Real.pi*L)^2) by
      field_simp,abs_div,abs_of_pos (by positivity : 0 < H^2*(2*Real.pi*L)^2),
    div_le_iff₀ (by positivity)]
  refine hb.trans ?_
  calc
    _ = 600000*(H^2*L) := by ring
    _ ≤ L*ε*(H^2*L) := mul_le_mul_of_nonneg_right he (by positivity)
    _ ≤ L*ε*(H^2*L)*(2*Real.pi)^2 := le_mul_of_one_le_right (by positivity) hc
    _ = _ := by ring

end AmVariance
end

theorem Conjectures.TriangleLogSaving.Am27 : (open MeasureTheory in
open scoped Classical in
RiemannHypothesis →
let ρ := fun y : ℝ => (1/2:ℂ)+Complex.I*y
let n := fun y => analyticOrderNatAt riemannZeta (ρ y)
let G := fun y z => Complex.Gamma (ρ y)*Complex.Gamma (ρ z) /
  Complex.Gamma (1+ρ y+ρ z)

∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 2 ≤ T ∧ ∀ H : ℝ, T ≤ H →

∃ Γ : Finset ℝ, (∀ y, y ∈ Γ ↔ y ∈ Set.Ioc 0 (4*H) ∧ 0 < n y) ∧
let W := fun y z => if 2*H ≤ y+z ∧ y+z < 4*H then G y z else 0

let V := 4*(∑ y ∈ Γ, ∑ z ∈ Γ, (n y:ℝ)*n z*‖W y z‖^2) -
  2*(∑ y ∈ Γ, (n y:ℝ)*‖W y y‖^2)
|H * V / (Real.log H)^2 - 1/(2*Real.pi)| ≤ ε) := by
  intro hRH
  exact AmVariance.result AmVariance.reflect hRH
