import Conjectures.Tfc.Tf042.Spectrum

-- Remainder
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

def remK (m a : ℝ) := (|a|^m-|a|^2-(m-2)*(|a|^2*log |a|))/(m-2)^2
def remL (a : ℝ) := a^2*(log a)^2/2

theorem rem_exp {a : ℝ} (ha : 0 < a) (m : ℝ) :
    remK m a = a^2*((exp ((m-2)*log a)-1-(m-2)*log a)/(m-2)^2) := by
  have h : a^2 * exp ((m-2)*log a) = a^m := by
    rw [mul_comm (m-2),←rpow_def_of_pos ha,←rpow_two,←rpow_add ha,show 2+(m-2)=m by ring]
  rw [remK,abs_of_pos ha,←h]
  ring

theorem rem_nonneg {m : ℝ} (hm : 0 < m) (a : ℝ) : 0 ≤ remK m a := by
  rcases (abs_nonneg a).eq_or_lt with h|h
  · simp [remK,←h,zero_rpow hm.ne']
  rw [show remK m a = remK m |a| by simp [remK],rem_exp h]
  exact mul_nonneg (sq_nonneg _) (div_nonneg (by linarith [add_one_le_exp ((m-2)*log |a|)]) (sq_nonneg _))

theorem rem_jet {m a : ℝ} (ha : 0 < a) :
    ((a-a^(m/2))/(2-m))^2 ≤ remK m a := by
  have h : a * exp ((m-2)*log a/2) = a^(m/2) := by
    rw [show (m-2)*log a/2=log a*((m-2)/2) by ring,←rpow_def_of_pos ha,
      mul_comm,←rpow_add_one ha.ne',show (m-2)/2+1=m/2 by ring]
  rw [rem_exp ha,←h,div_pow,show (2-m)^2=(m-2)^2 by ring,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have he : exp ((m-2)*log a) = exp ((m-2)*log a/2)^2 := by
    rw [sq,←exp_add,add_halves]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp ((m-2)*log a/2)) (sq_nonneg a)]

theorem cubic_error {z : ℝ} (hz : |z| ≤ 1) :
    |exp z - 1 - z - z^2/2| ≤ |z|^3 := by
  have h := Real.exp_approx_end 2 3 z rfl hz
  norm_num [Real.expNear,Finset.sum_range_succ,Nat.factorial] at h
  rw [abs_le] at h ⊢
  constructor <;> linarith [pow_nonneg (abs_nonneg z) 3]

theorem rem_limit {m a : ℕ → ℝ} {b : ℝ} (hm : Tendsto m atTop (𝓝 2))
    (hu : ∀ i, m i < 2) (ha : Tendsto a atTop (𝓝 b)) (hb : 0 < b) :
    Tendsto (fun i => remK (m i) (a i)) atTop (𝓝 (remL b)) := by
  have hl := ha.log hb.ne'
  have hz := (hm.sub_const 2).mul hl
  rw [sub_self,zero_mul] at hz
  let z := fun i => (m i-2)*log (a i)
  have ht : Tendsto (fun i => |m i-2| *|log (a i)|^3) atTop (𝓝 0) := by
    simpa using (hm.sub_const 2).abs.mul (hl.abs.pow 3)
  have he : Tendsto (fun i => (exp (z i)-1-z i)/(m i-2)^2 - (log (a i))^2/2)
      atTop (𝓝 0) := by
    have h : ∀ᶠ i in atTop, |(exp (z i)-1-z i)/(m i-2)^2 - (log (a i))^2/2| ≤
        |m i-2| *|log (a i)|^3 := by
      filter_upwards [hz.abs.eventually_lt_const (by norm_num : |(0:ℝ)| < 1)] with i hi
      have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr (hu i).ne)
      rw [←mul_le_mul_iff_left₀ hp,←abs_of_pos hp,←abs_mul,abs_of_pos hp,sub_mul,
        div_mul_cancel₀ _ hp.ne']
      have h1 := cubic_error (z:=z i) hi.le
      rw [show (log (a i))^2/2*(m i-2)^2 = (z i)^2/2 by unfold z; ring]
      refine h1.trans_eq ?_
      rw [show |z i| = _ from abs_mul (m i-2) (log (a i)),mul_pow,pow_succ |m i-2| 2,sq_abs]
      ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using ht.neg) ht
      (h.mono fun _ hi => (abs_le.mp hi).1) (h.mono fun _ hi => (abs_le.mp hi).2)
  have H := (ha.pow 2).mul (he.add ((hl.pow 2).div_const 2))
  rw [zero_add,←mul_div_assoc] at H
  apply H.congr'
  filter_upwards [ha.eventually_const_lt hb] with i hi
  rw [sub_add_cancel,rem_exp hi]
end Dot042
end
end

-- RemChord
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {m s : ℝ} {f : Profile N}

def remChord (m s a : ℝ) :=
  (|a|^m-|a|^2-(m-2)*((|a|^s-|a|^2)/(s-2)))/(m-2)^2

theorem chord_nonneg (hm : 0 < m) (hs : m < s) (hu : s < 2) (a : ℝ) :
    0 ≤ remChord m s a := by
  rcases (abs_nonneg a).eq_or_lt with h|h
  · simp [remChord,←h,zero_rpow hm.ne',zero_rpow (hm.trans hs).ne']
  have hc : ConvexOn ℝ univ (fun t : ℝ => |a|^t) := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ u v hu hv he
    simp only [smul_eq_mul,rpow_def_of_pos h]
    rw [show log |a| * (u*x+v*y)=u*(log |a| *x)+v*(log |a| *y) by ring]
    exact convexOn_exp.2 (mem_univ _) (mem_univ _) hu hv he
  have hl := hc.slope_mono (mem_univ 2) (show m ∈ univ \ {(2:ℝ)} from
    ⟨mem_univ _,(hs.trans hu).ne⟩) ⟨mem_univ s,hu.ne⟩ hs.le
  rw [slope_def_field,slope_def_field,rpow_two] at hl
  have he := mul_le_mul_of_nonpos_left hl (by linarith : m-2 ≤ 0)
  rw [mul_div_cancel₀ _ (by linarith : m-2 ≠ 0)] at he
  exact div_nonneg (sub_nonneg.mpr he) (sq_nonneg _)

theorem chord_limit {s : ℕ → ℝ} (hm : 0 < m) (hs : Tendsto s atTop (𝓝 2))
    (hu : ∀ i, s i ∈ Ioo m 2) (a : ℝ) :
    Tendsto (fun i => remChord m (s i) a) atTop (𝓝 (remK m a)) := by
  rcases (abs_nonneg a).eq_or_lt with h|h
  · have hz i : s i ≠ 0 := (hm.trans (hu i).1).ne'
    simp [remChord,remK,←h,zero_rpow hm.ne',zero_rpow (hz _)]
  have hd := HasDerivAt.const_rpow h (hasDerivAt_id' (2:ℝ))
  rw [mul_one,rpow_two,mul_comm,hasDerivAt_iff_tendsto_slope] at hd
  have ht : Tendsto s atTop (𝓝[≠] 2) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs,Eventually.of_forall fun i => (hu i).2.ne⟩
  have he := hd.comp ht
  simp only [Function.comp_def,slope_def_field,rpow_two] at he
  exact (((he.const_mul (m-2)).const_sub (|a|^m-|a|^2)).div_const _)

theorem chord_int (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2) (hf : maxer (offset N) m f)
    (hs : s ∈ Ioo m 2) :
    Integrable (fun x => remChord m s (f x)) ∧
    (∫ x, remChord m s (f x)) ≤ (moment N m-1)/(m-2)^2 := by
  have hm0 := zero_lt_one.trans hm
  have h := (domain_max hn hm0 hu hf).1.1
  have hi : Integrable (fun x => |f x|^m) := finite_power_integrable hm0 h.memLp_m
  have hj : Integrable (fun x => |f x|^s) := (between_mass h hm0 hs.1 hs.2).1
  have hk : Integrable (fun x => |f x|^2) := sq_int h.memLp_two
  have h1 : Integrable (fun x => |f x|^m-|f x|^2) := hi.sub hk
  have h2 : Integrable (fun x => |f x|^s-|f x|^2) := hj.sub hk
  have h3 := (h2.div_const (s-2)).const_mul (m-2)
  refine ⟨(h1.sub h3).div_const _,?_⟩
  unfold remChord
  rw [integral_div,integral_sub h1 h3,integral_const_mul,integral_div,
    integral_sub hi hk,integral_sub hj hk,hf.1.2.2.1,hf.1.2.2.2,sub_self,zero_sub]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have H := moment_gap hn hm hu hf hs.1 hs.2
  have hh := log_le_sub_one_of_pos (moment_pos N hn hm)
  have h4 : 0 < 2-s := by linarith [hs.2]
  have h5 : 0 < 2-m := by linarith
  change -((m-2)*((localLq s f-1)/(s-2))) ≤ _
  rw [show s-2= -(2-s) by ring,div_neg,mul_neg,neg_neg,←mul_div_assoc,div_le_iff₀ h4]
  rw [div_mul_eq_mul_div,le_div_iff₀ h5] at H
  linarith only [H,mul_le_mul_of_nonneg_left hh h4.le]
end Dot042
end
end

-- RemIntegral
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {m : ℝ} {f : Profile N}

theorem rem_int (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2) (hf : maxer (offset N) m f) :
    Integrable (fun x => remK m (f x)) ∧
    (∫ x, remK m (f x)) ≤ (moment N m-1)/(m-2)^2 := by
  obtain ⟨s,_,hs,ht⟩ := exists_seq_strictMono_tendsto' hu
  let F := fun i x => remChord m (s i) (f x)
  let K := fun x => remK m (f x)
  let C := (moment N m-1)/(m-2)^2
  have hi (i) : Integrable (F i) := (chord_int hn hm hu hf (hs i)).1
  have hp (i) (x) : 0 ≤ F i x := chord_nonneg (zero_lt_one.trans hm) (hs i).1 (hs i).2 _
  have hc (i) : (∫ x, F i x) ≤ C := (chord_int hn hm hu hf (hs i)).2
  have hC : 0 ≤ C := (integral_nonneg (hp 0)).trans (hc 0)
  let G := fun i x => ENNReal.ofReal (F i x)
  have hL : (∫⁻ x, ENNReal.ofReal (K x)) ≤ ∫⁻ x, liminf (fun i => G i x) atTop := by
    apply lintegral_mono
    intro x
    exact (ENNReal.tendsto_ofReal (chord_limit (zero_lt_one.trans hm) ht hs (f x))).liminf_eq.ge
  have hU : ∀ᶠ i in atTop, (∫⁻ x, G i x) ≤ ENNReal.ofReal C := by
    filter_upwards with i
    unfold G
    rw [← ofReal_integral_eq_lintegral_ofReal (hi i) (ae_of_all _ (hp i))]
    exact ENNReal.ofReal_le_ofReal (hc i)
  have hU' : liminf (fun i => ∫⁻ x, G i x) atTop ≤ ENNReal.ofReal C := by
    simpa only [liminf_const] using liminf_le_liminf hU
  have hL' := hL.trans ((lintegral_liminf_le' (fun i => (hi i).aemeasurable.ennreal_ofReal)).trans hU')
  have hnn : 0 ≤ᵐ[volume] K := ae_of_all _ fun x => rem_nonneg (zero_lt_one.trans hm) (f x)
  have hM : AEMeasurable K volume := by
    have h : AEMeasurable (fun x => |f x|) volume := hf.1.1.abs
    exact (((h.pow_const m).sub (h.pow_const (2:ℕ))).sub
      (aemeasurable_const.mul ((h.pow_const (2:ℕ)).mul h.log))).div aemeasurable_const
  have hint : Integrable K := ⟨hM.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hnn).mpr (hL'.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint,(ENNReal.ofReal_le_ofReal_iff hC).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact hL'

theorem bubble_log_int (hn : 1 ≤ N) :
    Integrable (fun x => (bubble N x)^2 * log (bubble N x)) := by
  have hi := ((bubble_power N hn (by norm_num : (1:ℝ)<3/2)).add
    (bubble_power N hn (by norm_num : (1:ℝ)<5/2))).const_mul 4
  have hb := bubble_meas N
  apply hi.mono' (((hb.pow_const (2:ℕ)).mul hb.log).aestronglyMeasurable)
  filter_upwards with x
  simpa only [rpow_two,Pi.add_apply,Pi.mul_apply] using
    log_cap (bubble_pos N x) (show (2:ℝ) ∈ Icc (7/4:ℝ) (9/4) by norm_num)

theorem bubble_rem (hn : 1 ≤ N) (hm : 1 < m) :
    Integrable (fun x => remK m (bubble N x)) ∧
    (∫ x, remK m (bubble N x)) = (moment N m-1)/(m-2)^2 := by
  have hi := bubble_power N hn hm
  have hj := bubble_sq_int N hn
  have hk := bubble_log_int hn
  have h : Integrable (fun x => bubble N x ^ m - bubble N x ^ 2) := hi.sub hj
  simp only [remK,abs_of_pos (bubble_pos N _)]
  refine ⟨(h.sub (hk.const_mul _)).div_const _,?_⟩
  rw [integral_div,integral_sub h (hk.const_mul _),integral_sub hi hj,
    integral_const_mul,bubble_mass N hn,
    show (∫ x, bubble N x ^ 2 * log (bubble N x)) = 0 from bubble_entropy N hn,mul_zero,sub_zero]
  rfl
end Dot042
end
end

-- RemLimit
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {m : ℕ → ℝ} {f : ℕ → Profile N}

theorem rem_tight (hn : 1 ≤ N) (hm : Tendsto m atTop (𝓝 2)) (hf : Family m f)
    (hlo : ∀ i, 7/4 < m i)
    (hp : ∀ᵐ x, Tendsto (fun i => f i x) atTop (𝓝 (bubble N x))) :
    Integrable (fun x => remL (bubble N x)) ∧
    Tendsto (fun i => ∫ x, remK (m i) (f i x)) atTop (𝓝 (∫ x, remL (bubble N x))) := by
  let C := fun x => 128 * (bubble N x ^ ((3:ℝ)/2) + bubble N x ^ ((5:ℝ)/2))
  let B := fun i x => remK (m i) (bubble N x)
  let L := fun x => remL (bubble N x)
  let F := fun i x => remK (m i) (f i x)
  have h1 i : 1 < m i := by linarith [hlo i]
  have hu i := (hf i).2.1
  have hb i := bubble_rem hn (h1 i)
  have hc i := rem_int hn (h1 i) (hu i) (hf i).2.2
  have hi : Integrable C := ((bubble_power N hn (by norm_num : (1:ℝ)<3/2)).add
    (bubble_power N hn (by norm_num : (1:ℝ)<5/2))).const_mul _
  have hB (i x) : ‖B i x‖ ≤ C x := by
    have hm0 := zero_lt_one.trans (h1 i)
    rw [Real.norm_of_nonneg (show 0 ≤ B i x from rem_nonneg hm0 _)]
    unfold B remK C
    rw [abs_of_pos (bubble_pos N x),div_le_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr (hu i).ne))]
    linarith only [scalar_quad (bubble_pos N x) (hlo i).le (hu i).le]
  have hL (x) : Tendsto (fun i => B i x) atTop (𝓝 (L x)) :=
    rem_limit hm hu tendsto_const_nhds (bubble_pos N x)
  have hM : Integrable L := by
    apply hi.mono' (by apply Measurable.aestronglyMeasurable; unfold L remL; have := bubble_meas N; fun_prop)
    filter_upwards with x
    exact le_of_tendsto (hL x).norm (Eventually.of_forall fun i => hB i x)
  refine ⟨hM,?_⟩
  let G := fun i x => min (F i x) (L x)
  have hG i : Integrable (G i) := (hc i).1.inf hM
  have hlow : Tendsto (fun i => ∫ x, G i x) atTop (𝓝 (∫ x, L x)) := by
    apply tendsto_integral_of_dominated_convergence L (fun i => (hG i).aestronglyMeasurable) hM
    · intro i
      filter_upwards with x
      have h0 : 0 ≤ G i x := le_min (rem_nonneg (zero_lt_one.trans (h1 i)) _)
        (by unfold L remL; positivity)
      rw [Real.norm_of_nonneg h0]
      exact min_le_right _ _
    filter_upwards [hp] with x hx
    have ht : Tendsto (fun i => F i x) atTop (𝓝 (L x)) := rem_limit hm hu hx (bubble_pos N x)
    simpa only [min_self] using ht.min (tendsto_const_nhds (x:=L x))
  have hhigh : Tendsto (fun i => ∫ x, B i x) atTop (𝓝 (∫ x, L x)) :=
    tendsto_integral_of_dominated_convergence C (fun i => (hb i).1.aestronglyMeasurable)
      hi (fun i => ae_of_all _ (hB i)) (ae_of_all _ hL)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh
    (fun i => integral_mono (hG i) (hc i).1 (fun _ => min_le_left _ _))
    (fun i => (hc i).2.trans_eq (hb i).2.symm)
end Dot042
end
end

-- EntSec
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {a b m : ℝ}

def esec (m a b : ℝ) := (secPower m a b - (a+b))/(2-m)
def rootSec (m a b : ℝ) := √(1+secPower (m-1) a b)
def entL (a : ℝ) := -a*(1+2*log a)

theorem sec_symm (m a b : ℝ) : secPower m a b = secPower m b a := by
  by_cases h : a=b
  · rw [h]
  rw [secPower,secPower,ite_eq_right h,ite_eq_right (Ne.symm h),←neg_div_neg_eq,neg_sub,neg_sub]

theorem sec_expand (ha : 0 < a) (m : ℝ) (hb : 0 < b) :
    secPower m a b = a*a^(m-2) + b*secPower (m-1) a b := by
  have h : a*a^(m-2) = a^(m-1) := by
    rw [mul_comm,←rpow_add_one ha.ne',show m-2+1=m-1 by ring]
  rw [h]
  by_cases he : a=b
  · rw [←he,secPower,secPower,ite_eq_left rfl,ite_eq_left rfl,show m-1-1=m-2 by ring]
    linear_combination -(m-1)*h
  apply mul_right_cancel₀ (sub_ne_zero.mpr he)
  rw [secPower_mul,add_mul,mul_assoc b,secPower_mul]
  rw [show a^m=a^(m-1)*a by rw [←rpow_add_one ha.ne',sub_add_cancel],
      show b^m=b^(m-1)*b by rw [←rpow_add_one hb.ne',sub_add_cancel]]
  ring

theorem esec_identity (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) :
    esec m a b = a * ((a^(m-2)-1)/(2-m)) + b * (coef m a b/m) := by
  rw [esec,sec_expand ha m hb,coef]
  have h (y : ℝ) : m/(2-m)*y/m = y/(2-m) := by
    rw [div_mul_eq_mul_div,div_right_comm,mul_div_cancel_left₀ _ hm.ne']
  rw [h]
  ring

theorem sec_low (ha : 0 < a) (hb : 0 < b) (hm : 7/4 ≤ m) (hu : m < 2)
    (hle : b ≤ a) :
    (m-1)*a^(m-2) ≤ secPower (m-1) a b ∧ secPower (m-1) a b ≤ a^(m-2) := by
  obtain ⟨x,hx,he⟩ := power_between (m-1) ha hb
  rw [min_eq_right hle,max_eq_left hle] at hx
  rw [show m-1-1=m-2 by ring] at he
  constructor
  · rw [he]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (hb.trans_le hx.1) hx.2
      (by linarith)) (by linarith)
  rcases hle.eq_or_lt with h|h
  · subst b
    rw [secPower,ite_eq_left rfl,show m-1-1=m-2 by ring]
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  apply le_of_mul_le_mul_right _ (sub_pos.mpr h)
  rw [secPower_mul,mul_sub,←rpow_add_one ha.ne',show m-2+1=m-1 by ring]
  apply sub_le_sub_left
  rw [show b^(m-1)=b^(m-2)*b by rw [←rpow_add_one hb.ne',show m-2+1=m-1 by ring]]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos hb hle (by linarith)) hb.le

theorem root_lower (ha : 0 < a) (hb : 0 < b) (hm : 1 < m) : 1 ≤ rootSec m a b := by
  obtain ⟨x,hx,he⟩ := power_between (m-1) ha hb
  have hx' := (lt_min ha hb).trans_le hx.1
  rw [rootSec,he]
  exact one_le_sqrt.mpr (le_add_of_nonneg_right (mul_nonneg (by linarith) (by positivity)))

theorem root_meas (m : ℝ) : Measurable (fun z : ℝ × ℝ => rootSec m z.1 z.2) := by
  unfold rootSec
  exact (measurable_const.add (show Measurable (fun z : ℝ × ℝ => secPower (m-1) z.1 z.2) by
    unfold secPower
    exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) (by fun_prop) (by fun_prop))).sqrt

theorem esec_meas (m : ℝ) : Measurable (fun z : ℝ × ℝ => esec m z.1 z.2) := by
  have h : Measurable (fun z : ℝ × ℝ => secPower m z.1 z.2) := by
    unfold secPower
    exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) (by fun_prop) (by fun_prop)
  exact (h.sub (measurable_fst.add measurable_snd)).div measurable_const
end Dot042
end
end

-- EntBound
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {a b m : ℝ}

theorem sq_factor_bound {y S δ q : ℝ} (hd : 0 < δ) (hb : 0 ≤ b) (hle : b ≤ a)
    (hs : y^2/2 ≤ S) (hs' : S ≤ y^2) (hl : y^2-S ≤ δ*y^2)
    (he : q = (a+b)*(y^2-1)/δ + b*((S-y^2)/δ)) :
    q^2 ≤ 32*(1+S)*(((a-a*y)/δ)^2 + (a*y)^2) := by
  have ha := hb.trans hle
  have hp : 0 ≤ S := by nlinarith
  have h1 : ((a+b)*(y^2-1)/δ)^2 ≤ 16*(1+S)*((a-a*y)/δ)^2 := by
    rw [show (a+b)*(y^2-1)/δ=(a+b)*(1+y)*((y-1)/δ) by ring,
      show (a-a*y)/δ= -a*((y-1)/δ) by ring,mul_pow,mul_pow,mul_pow,neg_sq,←mul_assoc (16*_)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h1 := pow_le_pow_left₀ (add_nonneg ha hb) (show a+b ≤ 2*a by linarith) 2
    have h2 : (1+y)^2 ≤ 4*(1+S) := by nlinarith [sq_nonneg (1-y)]
    exact (mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have h2 : (b*((S-y^2)/δ))^2 ≤ 16*(1+S)*(a*y)^2 := by
    have hu : |(S-y^2)/δ| ≤ y^2 := by
      rw [abs_div,abs_of_pos hd,abs_of_nonpos (sub_nonpos.mpr hs'),div_le_iff₀ hd]
      linarith
    have h3 := mul_le_mul hle hu (abs_nonneg _) ha
    have h4 := pow_le_pow_left₀ (mul_nonneg hb (abs_nonneg _)) h3 2
    rw [mul_pow,sq_abs] at h4
    rw [mul_pow]
    refine h4.trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right
      (by linarith : y^2 ≤ 16*(1+S)) (show 0 ≤ a^2*y^2 by positivity)]
  rw [he]
  linarith only [h1,h2,add_sq_le (a:=(a+b)*(y^2-1)/δ) (b:=b*((S-y^2)/δ))]

def entCap (m a : ℝ) := remK m a + |a|^m

theorem entCap_nn (hm : 0 < m) (a : ℝ) : 0 ≤ entCap m a :=
  by exact add_nonneg (rem_nonneg hm a) (rpow_nonneg (abs_nonneg _) _)

theorem ent_bound_one (ha : 0 < a) (hb : 0 < b) (hm : 7/4 ≤ m) (hu : m < 2)
    (hle : b ≤ a) :
    (esec m a b / rootSec m a b)^2 ≤ 32*entCap m a := by
  let y := a^((m-2)/2)
  let S := secPower (m-1) a b
  have hy : y^2 = a^(m-2) := by unfold y; rw [←rpow_two,←rpow_mul ha.le]; ring_nf
  have he : a*y = a^(m/2) := by
    unfold y
    rw [mul_comm,←rpow_add_one ha.ne',show (m-2)/2+1=m/2 by ring]
  obtain ⟨h1,h2⟩ := sec_low ha hb hm hu hle
  rw [←hy] at h1 h2
  have h3 : y^2/2 ≤ S := by unfold S; nlinarith [sq_nonneg y]
  have h4 : y^2-S ≤ (2-m)*y^2 := by unfold S; linarith
  have h5 : esec m a b = (a+b)*(y^2-1)/(2-m)+b*((S-y^2)/(2-m)) := by
    rw [esec,sec_expand ha m hb,hy]; unfold S; ring
  have h := sq_factor_bound (sub_pos.mpr hu) hb.le hle h3 h2 h4 h5
  have hp : 0 < 1+S := by nlinarith
  rw [div_pow,rootSec,sq_sqrt hp.le,div_le_iff₀ hp]
  rw [he,half_square ha.le] at h
  rw [entCap,abs_of_pos ha]
  exact h.trans ((mul_le_mul_of_nonneg_left (add_le_add_left (rem_jet ha) _) (by positivity :
    0 ≤ 32*(1+S))).trans_eq (by ring))

theorem ent_bound (ha : 0 < a) (hb : 0 < b) (hm : 7/4 ≤ m) (hu : m < 2) :
    (esec m a b / rootSec m a b)^2 ≤ 32*(entCap m a+entCap m b) := by
  have hm0 : 0 < m := by linarith
  rcases le_total b a with h|h
  · linarith only [ent_bound_one ha hb hm hu h,entCap_nn hm0 b]
  rw [show esec m a b=esec m b a by rw [esec,esec,sec_symm m a,add_comm],
    show rootSec m a b=rootSec m b a by rw [rootSec,rootSec,sec_symm (m-1) a]]
  linarith only [ent_bound_one hb ha hm hu h,entCap_nn hm0 a]
end Dot042
end
end

-- EntLimit
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {m : ℕ → ℝ} {f g d : ℕ → Profile N}

theorem esec_limit {a b : ℕ → ℝ} {c : ℝ} (hm : Tendsto m atTop (𝓝 2))
    (hu : ∀ i, m i < 2) (ha : Tendsto a atTop (𝓝 c)) (hb : Tendsto b atTop (𝓝 c)) (hc : 0 < c) :
    Tendsto (fun i => esec (m i) (a i) (b i)) atTop (𝓝 (entL c)) ∧
    Tendsto (fun i => rootSec (m i) (a i) (b i)) atTop (𝓝 (√2)) := by
  have h2 : (2:ℝ) ≠ 0 := by norm_num
  have hi := (coef_limit hm hu ha hb hc).div hm h2
  have hj := (slope_limit hm hu ha hc).div hm h2
  have hk := ha.rpow (hm.sub_const 2) (Or.inl hc.ne')
  rw [sub_self,rpow_zero] at hk
  have hp := hm.eventually_const_lt (by norm_num : (0:ℝ) < 2)
  constructor
  · have hl := (ha.mul (hj.add hk)).add (hb.mul hi)
    rw [show c*(-2*(1+log c)/2+1) + c*(-2*(1+log c)/2) = entL c by unfold entL; ring] at hl
    apply hl.congr'
    filter_upwards [ha.eventually_const_lt hc,hb.eventually_const_lt hc,hp] with i h1 h2 h3
    simp only [esec_identity h1 h2 h3,slopeCoef,Pi.div_apply]
    have := sub_pos.mpr (hu i)
    field_simp
    ring
  · have hl := (((hm.const_sub 2).mul hi).const_add 2).sqrt
    rw [sub_self,zero_mul,add_zero] at hl
    apply hl.congr'
    filter_upwards [hp] with i hi'
    simp only [rootSec,coef,Pi.div_apply]
    congr 1
    have := sub_pos.mpr (hu i)
    field_simp
    ring

def capL (a : ℝ) := remL a + a^2

theorem cap_tight (hn : 1 ≤ N) (hm : Tendsto m atTop (𝓝 2)) (hf : Family m f)
    (hlo : ∀ i, 7/4 < m i)
    (hp : ∀ᵐ x, Tendsto (fun i => f i x) atTop (𝓝 (bubble N x))) :
    Integrable (fun x => capL (bubble N x)) ∧
    (∀ i, Integrable (fun x => entCap (m i) (f i x))) ∧
    (∀ᵐ x, Tendsto (fun i => entCap (m i) (f i x)) atTop (𝓝 (capL (bubble N x)))) ∧
    Tendsto (fun i => ∫ x, entCap (m i) (f i x)) atTop (𝓝 (∫ x, capL (bubble N x))) := by
  obtain ⟨hi,hL⟩ := rem_tight hn hm hf hlo hp
  have hj i := (rem_int hn (by linarith [hlo i] : 1 < m i) (hf i).2.1 (hf i).2.2).1
  have hk (i) : Integrable (fun x => |f i x|^(m i)) :=
    finite_power_integrable (by linarith [hlo i] : 0 < m i)
      (domain_max hn (by linarith [hlo i] : 0 < m i) (hf i).2.1 (hf i).2.2).2.lm
  refine ⟨hi.add (bubble_sq_int N hn),fun i => (hj i).add (hk i),?_,?_⟩
  · filter_upwards [hp] with x hx
    have h2 := hx.abs.rpow hm (Or.inr (by norm_num : (0:ℝ)<2))
    rw [rpow_two,sq_abs] at h2
    exact (rem_limit hm (fun i => (hf i).2.1) hx (bubble_pos N x)).add h2
  · unfold capL entCap
    rw [integral_add hi (bubble_sq_int N hn),bubble_mass N hn]
    apply (hL.add_const 1).congr
    intro i
    rw [integral_add (hj i) (hk i),(hf i).2.2.1.2.2.1]

theorem Normalized.pos (h : Normalized m f g d) (hn : 1 ≤ N) :
    ∀ᶠ i in atTop, ∀ᵐ x, 0 < f i x ∧ 0 < g i x := by
  filter_upwards [uniform_floor hn h.left h.lower h.pointL,uniform_floor hn h.right h.lower h.pointR]
    with i h1 h2
  filter_upwards [h1,h2] with x hx hy
  have hp := pow_pos (guard_range hn x).1 2
  exact ⟨hp.trans_le hx,hp.trans_le hy⟩
end Dot042
end
end

-- EntError
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {m : ℕ → ℝ} {f g d : ℕ → Profile N}

def relErr (m a b c : ℝ) := (esec m a b-entL c)/rootSec m a b

theorem entL_bound (c : ℝ) : (entL c)^2 ≤ 16*capL c := by
  unfold entL capL remL
  rw [mul_pow,neg_sq]
  linarith only [sq_nonneg c,mul_le_mul_of_nonneg_left
    (add_sq_le (a:=(1:ℝ)) (b:=2*log c)) (sq_nonneg c)]

theorem entL_meas (N : ℕ) : Measurable (fun x => entL (bubble N x)) := by
  unfold entL
  have := bubble_meas N
  fun_prop

theorem relErr_bound {a b m : ℝ} (c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hm : 7/4 ≤ m) (hu : m < 2) :
    (relErr m a b c)^2 ≤ 64*(entCap m a+entCap m b+capL c) := by
  have hr := root_lower ha hb (by linarith : 1 < m)
  have hl : (entL c / rootSec m a b)^2 ≤ 16*capL c := by
    rw [div_pow]
    exact (div_le_self (sq_nonneg _) (one_le_pow₀ hr)).trans (entL_bound c)
  rw [relErr,sub_div,sub_eq_add_neg]
  apply add_sq_le.trans
  rw [neg_sq]
  linarith only [hl,ent_bound ha hb hm hu,sq_nonneg (entL c / rootSec m a b)]

def errorFn (m : ℝ) (f g : Profile N) (x : Space N) := relErr m (f x) (g x) (bubble N x)
def entropyTest (N : ℕ) (x : Space N) := entL (bubble N x)

theorem error_limit (hn : 1 ≤ N) (h : Normalized m f g d) :
    MemLp (entropyTest N) 2 volume ∧
    (∀ᶠ i in atTop, MemLp (errorFn (m i) (f i) (g i)) 2 volume) ∧
    Tendsto (fun i => massL2 (errorFn (m i) (f i) (g i))) atTop (𝓝 0) := by
  obtain ⟨hi,hf,hfl,hft⟩ := cap_tight hn h.approach h.left h.lower h.pointL
  obtain ⟨_,hg,hgl,hgt⟩ := cap_tight hn h.approach h.right h.lower h.pointR
  let L := fun x => capL (bubble N x)
  let G := fun i x => 64*(entCap (m i) (f i x)+entCap (m i) (g i x)+L x)
  let H := fun x => 64*(L x+L x+L x)
  let F := fun i => errorFn (m i) (f i) (g i)
  have hL : Integrable L := hi
  have hG (i) : Integrable (G i) := (((hf i).add (hg i)).add hi).const_mul _
  have hH : Integrable H := ((hi.add hi).add hi).const_mul _
  have hl : ∀ᵐ x, Tendsto (fun i => G i x) atTop (𝓝 (H x)) := by
    filter_upwards [hfl,hgl] with x hx hy
    exact (((hx.add hy).add_const (L x)).const_mul 64)
  have ht : Tendsto (fun i => ∫ x, G i x) atTop (𝓝 (∫ x, H x)) := by
    have hLL : Integrable (fun x => L x+L x) := hL.add hL
    unfold H
    rw [integral_const_mul,integral_add hLL hL,integral_add hL hL]
    apply (((hft.add hgt).add_const (∫ x, L x)).const_mul 64).congr
    intro i
    have hfg : Integrable (fun x => entCap (m i) (f i x)+entCap (m i) (g i x)) := (hf i).add (hg i)
    unfold G
    rw [integral_const_mul,integral_add hfg hL,integral_add (hf i) (hg i)]
  have hF (i) : AEMeasurable (F i) volume := by
    have he := (h.left i).2.2.1.1.prodMk (h.right i).2.2.1.1
    exact (((esec_meas _).comp_aemeasurable he).sub (entL_meas N).aemeasurable).div
      ((root_meas _).comp_aemeasurable he)
  have hb : ∀ᶠ i in atTop, ∀ᵐ x, (F i x)^2 ≤ G i x := by
    filter_upwards [h.pos hn] with i hi
    filter_upwards [hi] with x hx
    exact relErr_bound _ hx.1 hx.2 (h.lower i).le (h.left i).2.1
  have hz : ∀ᵐ x, Tendsto (fun i => F i x) atTop (𝓝 ((0 : Profile N) x)) := by
    filter_upwards [h.pointL,h.pointR] with x h1 h2
    obtain ⟨hx,hy⟩ := esec_limit h.approach (fun i => (h.left i).2.1) h1 h2 (bubble_pos N x)
    have hv := (hx.sub_const (entL (bubble N x))).div hy (by positivity)
    rw [sub_self,zero_div] at hv
    exact hv
  have hres := square_cap (w:= (0 : Profile N)) hH (Eventually.of_forall hG) hl ht (Eventually.of_forall hF) hb
    aemeasurable_zero hz
  refine ⟨?_,hres.2.1,by simpa only [F,sub_zero] using hres.2.2⟩
  apply (memLp_two_iff_integrable_sq (entL_meas N).aestronglyMeasurable).mpr
  apply (hi.const_mul 16).mono' ((entL_meas N).pow_const (2:ℕ)).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact entL_bound _
end Dot042
end
end

-- Weighted
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {m t : ℝ} {f g d : Profile N}

def weightedD (m : ℝ) (f g d : Profile N) (x : Space N) := rootSec m (f x) (g x)*d x

theorem mixed_self (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2) (hd : Domain m d) :
    mixed d d = criticalForm d := by
  have he : d+d = fun x => 2*d x := by ext x; simp [two_mul]
  rw [mixed,he,energy_scale hn hm hu hd]
  ring

theorem weighted_int (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hg : maxer (offset N) m g)
    (hd : Domain m d) (hdm : massL2 d = 1) (ht : 0 < t) (he : ∀ x, t*d x = f x-g x)
    (hp : ∀ᵐ x, 0 < f x ∧ 0 < g x) :
    MemLp (weightedD m f g d) 2 volume ∧
    massL2 (weightedD m f g d) ≤ 2 + 2*localLq m d := by
  have hm0 := zero_lt_one.trans hm
  obtain ⟨hF,hf'⟩ := domain_max hn hm0 hu hf
  obtain ⟨hG,hg'⟩ := domain_max hn hm0 hu hg
  have h1 := test_int hm hf' hd hF.1.nonnegative
  have h2 := test_int hm hg' hd hG.1.nonnegative
  have h3 : Integrable (fun x => |d x|^2) := sq_int hd.l2
  have h12 : Integrable (fun x => (f x)^(m-1)*d x - (g x)^(m-1)*d x) := h1.sub h2
  have hme : AEMeasurable (weightedD m f g d) volume :=
    ((root_meas m).comp_aemeasurable (hf.1.1.prodMk hg.1.1)).mul hd.l2.aemeasurable
  have hx : (fun x => |weightedD m f g d x|^2) =ᵐ[volume] fun x =>
      |d x|^2+((f x)^(m-1)*d x - (g x)^(m-1)*d x)/t := by
    filter_upwards [hp] with x hh
    have h0 : 0 ≤ 1+secPower (m-1) (f x) (g x) := by
      obtain ⟨y,hy,hy'⟩ := power_between (m-1) hh.1 hh.2
      have hy0 := (lt_min hh.1 hh.2).trans_le hy.1
      rw [hy']
      exact add_nonneg zero_le_one (mul_nonneg (by linarith) (by positivity))
    have H := secPower_mul (m-1) (f x) (g x)
    rw [←he x] at H
    rw [sq_abs,sq_abs,weightedD,mul_pow,rootSec,sq_sqrt h0,←sub_eq_iff_eq_add',
      eq_div_iff ht.ne']
    linear_combination d x*H
  have hi : Integrable (fun x => |weightedD m f g d x|^2) :=
    (h3.add (h12.div_const t)).congr hx.symm
  have hM : massL2 (weightedD m f g d) = 1+(testPair m f d-testPair m g d)/t := by
    unfold massL2 lebesgue testPair at *
    rw [integral_congr_ae hx,integral_add h3 (h12.div_const t),integral_div,integral_sub h1 h2,hdm]
  refine ⟨(memLp_two_iff_integrable_sq hme.aestronglyMeasurable).mpr (by simpa only [sq_abs] using hi),?_⟩
  have hfe := euler hn hm hu hf hd
  have hge := euler hn hm hu hg hd
  rw [←max_equal hF hG] at hge
  have hmix := mixed_diff hn hm0 hu hf' hg' hd hd he
  rw [mixed_self hn hm0 hu hd] at hmix
  have hdot := dot_diff hf'.l2 hg'.l2 hd.l2 he
  rw [dot_self,hdm,mul_one] at hdot
  have H : (N:ℝ)*(2-m)*(criticalForm d-criticalForm f) =
      m*((testPair m f d-testPair m g d)/t-1) := by
    rw [div_sub_one ht.ne',←mul_div_assoc,eq_div_iff ht.ne']
    rw [div_mul_eq_mul_div,eq_div_iff (sub_pos.mpr hu).ne'] at hfe hge
    linear_combination hfe - hge + N*(2-m)*hmix - (N*(2-m)*criticalForm f-m)*hdot
  have hh := gauge_bound hn hm0 hu hF hd (by rw [hdm]; norm_num)
  rw [hdm,log_one,mul_zero,add_zero,one_mul,H] at hh
  rw [hM]
  have hl := mul_le_mul_of_nonneg_right hm.le (localLq_nonneg m d)
  apply le_of_mul_le_mul_left _ hm0
  linarith only [hl,hh]
end Dot042
end
end

-- EntOrth
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ}

theorem esec_cancel {m t : ℝ} {f g d : Profile N} (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hg : maxer (offset N) m g)
    (ht : 0 < t) (he : ∀ x, t*d x=f x-g x) :
    (∫ x, esec m (f x) (g x)*d x) = 0 := by
  have hm0 := zero_lt_one.trans hm
  have hF := (domain_max hn hm0 hu hf).2
  have hG := (domain_max hn hm0 hu hg).2
  have h1 : Integrable (fun x => |f x|^m) := finite_power_integrable hm0 hF.lm
  have h2 : Integrable (fun x => |g x|^m) := finite_power_integrable hm0 hG.lm
  have h3 : Integrable (fun x => |f x|^2) := sq_int hF.l2
  have h4 : Integrable (fun x => |g x|^2) := sq_int hG.l2
  have h5 : Integrable (fun x => |f x|^m-|g x|^m) := h1.sub h2
  have h6 : Integrable (fun x => |f x|^2-|g x|^2) := h3.sub h4
  have h : (∫ x, ((|f x|^m-|g x|^m)-(|f x|^2-|g x|^2))/(2-m)) = 0 := by
    rw [integral_div,integral_sub h5 h6,integral_sub h1 h2,integral_sub h3 h4,
      hf.1.2.2.1,hg.1.2.2.1,hf.1.2.2.2,hg.1.2.2.2,sub_self,zero_div]
  apply mul_left_cancel₀ ht.ne'
  rw [mul_zero,←integral_const_mul]
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [hf.1.2.1,hg.1.2.1] with x hx hy
  rw [abs_of_nonneg hx,abs_of_nonneg hy,mul_left_comm t,he,esec,div_mul_eq_mul_div,
    sub_mul,secPower_mul]
  ring

variable {m : ℕ → ℝ} {f g d : ℕ → Profile N} {v : Profile N}

theorem ent_orth (hn : 1 ≤ N) (h : Normalized m f g d) (hw : WeakTo d v) :
    dot (entropyTest N) v = 0 := by
  obtain ⟨hv,hi,hl⟩ := error_limit hn h
  apply tendsto_nhds_unique (hw _ hv)
  have h0 := hl.mul_const (2+16*overlapCost)
  rw [zero_mul] at h0
  apply tendsto_sq h0
  filter_upwards [h.pos hn,hi] with i hp hi'
  have hm : 1 < m i := by linarith [h.lower i]
  have hu := (h.left i).2.1
  obtain ⟨t,ht,he⟩ := h.diff i
  have he' : ∀ x, (2*t)*d i x = f i x-g i x := fun x => by linarith [he x]
  have ht' : 0 < 2*t := by positivity
  obtain ⟨hd,hb⟩ := weighted_int hn hm hu (h.left i).2.2 (h.right i).2.2
    (h.dom i) (h.mass i) ht' he' hp
  let F := errorFn (m i) (f i) (g i)
  let D := weightedD (m i) (f i) (g i) (d i)
  have h1 : Integrable (fun x => entropyTest N x*d i x) := hv.integrable_mul (h.dom i).l2
  have h2 : Integrable (fun x => F x*D x) := hi'.integrable_mul hd
  have heq : dot (entropyTest N) (d i) + dot F D = 0 := by
    unfold dot
    rw [←integral_add h1 h2]
    refine Eq.trans (integral_congr_ae ?_) (esec_cancel hn hm hu (h.left i).2.2 (h.right i).2.2 ht' he')
    filter_upwards [hp] with x hx
    have hr := zero_lt_one.trans_le (root_lower hx.1 hx.2 hm)
    unfold F D errorFn weightedD relErr entropyTest
    rw [←mul_assoc ((esec _ _ _ - _)/_),div_mul_cancel₀ _ hr.ne']
    ring
  change (dot (entropyTest N) (d i))^2 ≤ massL2 F * _
  rw [eq_neg_of_add_eq_zero_left heq,neg_sq]
  apply (square_pair_bound hi' hd).trans
  apply mul_le_mul_of_nonneg_left _ (massL2_nonneg _)
  linarith only [hb,(h.estimates hn i).2.2]
end Dot042
end
end

-- Rigidity
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ}

def centering (N : ℕ) := 1+2*log (height N)-(N:ℝ)*log 2

theorem sign_mode (hn : 1 ≤ N) (x : Space N) (hx : mode N x ≠ 0) :
    0 < (-entropyTest N x-centering N*bubble N x)*mode N x := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hu : 0 < U N x := shell_pos _ _ _
  have hb := bubble_pos N x
  have he : -entropyTest N x-centering N*bubble N x =
      bubble N x * (N:ℝ)*(log 2 - logShell (width N) x) := by
    rw [entropyTest,entL,log_base,centering]
    ring
  rw [he,mode,mul_mul_mul_comm]
  apply mul_pos (by positivity)
  let r := ‖x‖^2/(width N)^2
  have hr : 0 < 1+r := by unfold r; positivity
  change 0 < (log 2-log (1+r))*((1-r)/(1+r))
  rcases lt_trichotomy r 1 with h|h|h
  · exact mul_pos (sub_pos.mpr (log_lt_log hr (by linarith))) (div_pos (by linarith) hr)
  · exfalso
    apply hx
    change U N x*((1-r)/(1+r)) = 0
    rw [h,sub_self,zero_div,mul_zero]
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (log_lt_log (by norm_num) (by linarith)))
      (div_neg_of_neg_of_pos (by linarith) hr)

theorem full_rigidity (N : ℕ) (hn : 1 ≤ N) : LinearRigidity N := by
  intro m f g d v h hv hw
  obtain ⟨c,hc⟩ := resolution hn h hv hw
  let H := fun x => (-entropyTest N x-centering N*bubble N x)*v x*c
  have hi : Integrable (fun x => entropyTest N x * v x) :=
    (error_limit hn h).1.integrable_mul hv
  have hj : Integrable (fun x => bubble N x * v x) := (bubble_l2 N hn).integrable_mul hv
  have he : H = fun x => (-(entropyTest N x*v x) - centering N*(bubble N x*v x))*c := by
    ext x
    unfold H
    ring
  have h1 : Integrable (fun x => -(entropyTest N x*v x)) := hi.neg
  have h2 : Integrable H := by rw [he]; exact (h1.sub (hj.const_mul _)).mul_const _
  have h0 : (∫ x, H x) = 0 := by
    rw [he,integral_mul_const,integral_sub h1 (hj.const_mul _),integral_neg,integral_const_mul,
      show (∫ x, entropyTest N x*v x) = 0 from ent_orth hn h hw,
      show (∫ x, bubble N x*v x) = 0 from weak_mass hn h hw]
    ring
  have hp : ∀ᵐ x, v x ≠ 0 → 0 < H x := by
    filter_upwards [hc] with x hx hne
    rw [hx] at hne
    have hpos := sign_mode hn x (right_ne_zero_of_mul hne)
    unfold H
    rw [hx]
    exact (mul_pos hpos (sq_pos_of_ne_zero (left_ne_zero_of_mul hne))).trans_eq (by ring)
  have hnn : 0 ≤ᵐ[volume] H := by
    filter_upwards [hp] with x hx
    by_cases hz : v x = 0
    · simp [H,hz]
    exact (hx hz).le
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn h2).mp h0
  filter_upwards [hp,hz] with x hx hx'
  by_contra hne
  exact (hx hne).ne' hx'

theorem complete : Frozen042 := rigidity_reduction full_rigidity
end Dot042
end
end
