import Conjectures.Tfc.Tf042.Variation
import Conjectures.Tfc.Tf055.PackSApprox
import Conjectures.Tfc.Tf055.PackNullEL
import Conjectures.Tfc.Tf055.PackKernel
import Conjectures.Tfc.Tf055.PackNullPeak

-- Conjectures.Tfc.Tf055.CrossPos
section UnitConjecturesTfcTf055CrossPos
open MeasureTheory TfcTf000 AlphaZero CriticalProfile Filter Topology
open Dot042 hiding Space
namespace TF55
variable {N : ℕ} {m : ℝ} {h g φ : Profile N}

theorem crossPos (hn : 2 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hh : Domain m h) (hg : Domain m g) (he : ∀ x, g x = max 0 (h x)) :
    mixed h g ≤ criticalForm g := by
  have hn' : 1 ≤ N := by omega
  have hm' := zero_lt_one.trans hm
  have hd : dot h g = massL2 g := by
    apply integral_congr_ae
    filter_upwards with x
    rw [he,sq_abs]
    rcases le_total 0 (h x) with hx|hx
    · rw [max_eq_right hx,sq]
    simp [max_eq_left hx]
  apply le_of_tendsto_of_tendsto (mixed_limit hn' hm' hu hh hg) (slope_tendsto hn' hm' hu hg)
  have hp : 1 < 2/m := (one_lt_div hm').mpr hu
  have hs : ∀ᶠ α in 𝓝[>] (0:ℝ), α < alphaZeroWindow N (2/m) :=
    (gt_mem_nhds (alphaZeroWindow_pos hn' hp)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hs] with α ha hwin
  have hp' := zeroParameters_isAdmissible hn' hp le_rfl ha hwin.le
  rw [←show 2/(2/m) = m by field_simp] at hh hg
  unfold mixedSlope slopeQ rieszDensityEnergy
  rw [hd]
  apply div_le_div_of_nonneg_right _ ha.le
  refine sub_le_sub ?_ le_rfl
  apply integral_mono (hh.pair_int hg ha hp'.alpha_lt_N hp') (hg.pair_int hg ha hp'.alpha_lt_N hp')
  intro z
  unfold pairIntegrand
  rw [he z.1,he z.2]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (rieszKernel_nonneg ha hp'.alpha_lt_N _))
    (le_max_left _ _)

theorem mixedSub (hn : 2 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hh : Domain m h) (hφ : Domain m φ) (hg : Domain m g) (C : ℝ) :
    mixed (fun x => h x-C*φ x) g = mixed h g-C*mixed φ g := by
  have he := mixed_diff (by omega : 1 ≤ N) (zero_lt_one.trans hm) hu hh
    (hh.sub (hφ.scale C)) hφ hg (t:=C) (fun x => by simp only [Pi.sub_apply]; ring)
  change C*mixed φ g = mixed h g-mixed (fun x => h x-C*φ x) g at he
  linarith only [he]

end TF55
end UnitConjecturesTfcTf055CrossPos

-- Conjectures.Tfc.Tf055.EulerAll
section UnitConjecturesTfcTf055EulerAll
-- Extend EntropyDerivative using the logarithmic integrability of |f|+|h|.
open MeasureTheory Set Filter Topology TfcTf000 TfcTf000.CriticalProfile Tf051Proof
open Dot042 (Domain perturb dot)
namespace TF55

variable {N : ℕ} {m : ℝ} {f h : Profile N}

private theorem logBoundAll (hm : 1 < m) (hu : m < 2) {z w R : ℝ}
    (hz : |z| ≤ R) (hw : |w| ≤ R) :
    |z*Real.log z*w| ≤ R^m/(2-m)+|ent R| := by
  have hr := (abs_nonneg z).trans hz
  have hd := sub_pos.mpr hu
  by_cases hzero : z = 0
  · rw [hzero,zero_mul,zero_mul,abs_zero]
    positivity
  have hp := abs_pos.mpr hzero
  rw [abs_mul,abs_mul,← Real.log_abs z]
  rcases le_total |z| 1 with h|h
  · rw [abs_of_nonpos (Real.log_nonpos hp.le h),← Real.log_inv]
    have he := Real.log_le_rpow_div (inv_nonneg.mpr hp.le) hd
    have haux : |z| * Real.log |z|⁻¹ ≤ R^(m-1)/(2-m) := by
      refine (mul_le_mul_of_nonneg_left he hp.le).trans ?_
      rw [Real.inv_rpow hp.le,← Real.rpow_neg hp.le,← mul_div_assoc,mul_comm |z|,
        ← Real.rpow_add_one hp.ne',show -(2-m)+1=m-1 by ring]
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hp.le hz (sub_nonneg.mpr hm.le)) hd.le
    refine (mul_le_mul haux hw (abs_nonneg w) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div,←Real.rpow_add_one (hp.trans_le hz).ne',sub_add_cancel]
    exact le_add_of_nonneg_right (by positivity)
  · rw [abs_of_nonneg (Real.log_nonneg h)]
    have hl := Real.log_le_log hp hz
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity : 0 ≤ R^m/(2-m)))
    refine le_trans ?_ (le_abs_self _)
    rw [ent,mul_comm |z|,sq,mul_comm (R*R),←mul_assoc]
    exact mul_le_mul (mul_le_mul hl hz hp.le (Real.log_nonneg (h.trans hz))) hw
      (abs_nonneg w) (by have := Real.log_nonneg (h.trans hz); positivity)

theorem entropyAll {A : ℝ} (hn : 2 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : Domain m f) (hh : Domain m h)
    (ha : ∀ᵐ x ∂volume, |f x| ≤ A) :
    (∀ s, Integrable (fun x => ent |perturb f h s x|) volume) ∧
    Integrable (fun x => f x*Real.log (f x)*h x) volume ∧
    HasDerivAt (fun s => entropy |perturb f h s|)
      (2 * (∫ x, f x*Real.log (f x)*h x) + dot f h) 0 := by
  let F := fun t x => ent |perturb f h t x|
  let D := fun t x => (2*((f x + t*h x)*Real.log (f x + t*h x)) + (f x+t*h x))*h x
  let R := fun x => |f x|+|h x|
  have hi (s : ℝ) : Integrable (F s) volume := by
    have he := logSob hn hm hu (hf.add (hh.scale s))
    apply he.congr
    filter_upwards with x
    change ent (perturb f h s x) = ent |perturb f h s x|
    rw [ent,ent,sq_abs,Real.log_abs]
  have hp := logProdInt hm hu hf hh ha
  have ih : Integrable (fun x => f x*h x) volume := hf.l2.integrable_mul hh.l2
  have dr : Domain m R := hf.abs.add hh.abs
  have im : Integrable (fun x => R x^m) volume := by
    apply (finite_power_integrable (zero_lt_one.trans hm) dr.lm).congr
    filter_upwards with x
    simp only [absPow,R,abs_of_nonneg (add_nonneg (abs_nonneg (f x)) (abs_nonneg (h x)))]
  have ic : Integrable (fun x => 2*((R x)^m/(2-m)+|ent (R x)|)+(R x)^2) volume :=
    (((im.div_const (2-m)).add (logSob hn hm hu dr).abs).const_mul 2).add dr.l2.integrable_sq
  have id0 : D 0 = fun x => 2*(f x*Real.log (f x)*h x)+f x*h x := by
    funext x
    simp only [D,zero_mul,add_zero]
    ring
  have hd : HasDerivAt (fun t => ∫ x, F t x) (∫ x, D 0 x) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D)
      (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)
      (Eventually.of_forall fun t => (hi t).aestronglyMeasurable) (hi 0)
      ?_ ?_ ic ?_).2
    · rw [id0]
      exact ((hp.const_mul 2).add ih).aestronglyMeasurable
    · filter_upwards with x
      intro t ht
      have hz : |f x+t*h x| ≤ R x := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ht))
      have hw : |h x| ≤ R x := le_add_of_nonneg_left (abs_nonneg _)
      have hl := logBoundAll hm hu hz hw
      dsimp only [D]
      rw [Real.norm_eq_abs,add_mul,mul_assoc 2]
      apply (abs_add_le _ _).trans
      rw [abs_mul 2, abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul (f x + _)]
      exact add_le_add (mul_le_mul_of_nonneg_left hl (by norm_num))
        (by rw [sq]; exact mul_le_mul hz hw (abs_nonneg _) ((abs_nonneg _).trans hw))
    · refine Eventually.of_forall fun x t _ => ?_
      have h' := (((hasDerivAt_id' t).mul_const (h x)).const_add (f x))
      rw [one_mul] at h'
      exact (entDeriv _).comp t h'
  rw [id0,integral_add (hp.const_mul 2) ih,integral_const_mul] at hd
  exact ⟨hi,hp,hd⟩

theorem eulerAll {p t : ℝ} (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hh : Domain (2/p) h) :
    Dot042.mixed f h = (J t f - coef N p t)*dot f h +
      coef N p t * Dot042.testPair (2/p) f h + t*(∫ x,f x*Real.log (f x)*h x) := by
  obtain ⟨hm,hm'⟩ := indices hp hu
  obtain ⟨g,hg,he⟩ := hf.center
  have hb' : ∀ᵐ x ∂volume, |f x| ≤ g 0 := by
    filter_upwards [he,hf.nn] with x hx hx'
    rw [abs_of_nonneg hx',hx]
    exact hg (mem_Ici.mpr le_rfl) (norm_nonneg x) (norm_nonneg x)
  obtain ⟨hi,_,hd⟩ := entropyAll hn hm hm' ⟨hf.lm,hf.l2,hf.near⟩ hh hb'
  exact eulerCore hn hp hu ht hf hh (fun s _ => hi s) hd

end TF55
end UnitConjecturesTfcTf055EulerAll

-- Conjectures.Tfc.Tf055.SuperCompare
section UnitConjecturesTfcTf055SuperCompare
open MeasureTheory TfcTf000 Tf051Proof Filter Topology
namespace TF55
variable {N : ℕ} {p t q b B r : ℝ} {f : Profile N}

theorem superBand (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) :
    ∃ q b B : ℝ, 0 < q ∧ 0 < b ∧ 0 < B ∧ ∀ᵐ x ∂volume, b*wt q x ≤ f x ∧ f x ≤ B*wt q x := by
  obtain ⟨b,B,hb,hB,h⟩ := twoSided hn hp hu ht |J t f|
  exact ⟨_,b,B,div_pos (Nat.cast_pos.mpr (show 0<N by omega)) (sub_pos.mpr (indices hp hu).1),
    hb,hB,h t f ⟨by linarith,by linarith,hf,le_rfl⟩⟩

theorem superCompare (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hr : 0 < r) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᵐ x ∂volume, c*f x ≤ f (r • x) ∧ f (r • x) ≤ C*f x := by
  obtain ⟨q,b,B,hq,hb,hB,h⟩ := superBand hn hp hu ht hf
  let s := max 1 r
  let d := min 1 r
  have hs : 0 < s := zero_lt_one.trans_le (le_max_left _ _)
  have hd : 0 < d := lt_min zero_lt_one hr
  refine ⟨b*s^(-q)/B,B*d^(-q)/b,by positivity,by positivity,?_⟩
  filter_upwards [h,(Measure.quasiMeasurePreserving_smul (volume : Measure (Space N)) hr.ne').ae h]
    with x hx hy
  have h1 : s^(-q)*wt q x ≤ wt q (r • x) := by
    rw [wt,wt,norm_smul,Real.norm_of_nonneg hr.le,←Real.mul_rpow hs.le (by positivity)]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    rw [mul_add,mul_one]
    exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have h2 : wt q (r • x) ≤ d^(-q)*wt q x := by
    rw [wt,wt,norm_smul,Real.norm_of_nonneg hr.le,←Real.mul_rpow hd.le (by positivity)]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    rw [mul_add,mul_one]
    exact add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
  constructor
  · refine (mul_le_mul_of_nonneg_left hx.2 (by positivity : 0 ≤ b*s^(-q)/B)).trans ?_
    rw [←mul_assoc,div_mul_cancel₀ _ hB.ne',mul_assoc]
    exact (mul_le_mul_of_nonneg_left h1 hb.le).trans hy.1
  refine hy.2.trans ((mul_le_mul_of_nonneg_left h2 hB.le).trans ?_)
  apply le_trans _ (mul_le_mul_of_nonneg_left hx.1 (by positivity : 0 ≤ B*d^(-q)/b))
  rw [←mul_assoc,←mul_assoc,div_mul_cancel₀ _ hb.ne']

theorem superDilation (hq : 0 < q) (hb : 0 < b) (_hB : 0 < B)
    (h : ∀ᵐ x ∂volume, b*wt q x ≤ f x ∧ f x ≤ B*wt q x)
    {k : ℝ} (hk : 0 < k) :
    ∃ r R : ℝ, 0 < r ∧ 1 ≤ R ∧ ∀ᵐ x ∂volume, R ≤ ‖x‖ →
      k*f x ≤ f (r • x) ∧ f (r • x) ≤ 1 := by
  obtain ⟨w,hw,hw'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_rpow_atTop hq).eventually (eventually_ge_atTop (k*B/b)))).exists
  let s := w⁻¹
  have hs : 0 < s := inv_pos.mpr hw
  have hl' : k*B ≤ b*s^(-q) := by
    rw [show s = w⁻¹ from rfl,Real.inv_rpow hw.le,Real.rpow_neg hw.le,inv_inv,mul_comm b]
    exact (div_le_iff₀ hb).mp hw'
  let r := s/2
  have hr : 0 < r := half_pos hs
  have te := ((tendsto_rpow_neg_atTop hq).comp
    ((tendsto_atTop_add_const_left atTop (1:ℝ)) (tendsto_id.atTop_mul_const hr))).const_mul B
  rw [mul_zero] at te
  obtain ⟨R,hR⟩ := eventually_atTop.1 (((eventually_ge_atTop (1:ℝ)).and
    (eventually_ge_atTop r⁻¹)).and (te.eventually_lt_const zero_lt_one))
  refine ⟨r,R,hr,(hR R le_rfl).1.1,?_⟩
  filter_upwards [h,(Measure.quasiMeasurePreserving_smul (volume : Measure (Space N)) hr.ne').ae h]
    with x hx hy hxR
  have ht := hR ‖x‖ hxR
  constructor
  · have hl : 1 ≤ ‖x‖*r := by
      rw [←div_le_iff₀ hr,one_div];exact ht.1.2
    have he : s^(-q)*wt q x ≤ wt q (r • x) := by
      rw [wt,wt,norm_smul,Real.norm_of_nonneg hr.le,←Real.mul_rpow hs.le (by positivity)]
      apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
      unfold r at *
      linarith
    refine (mul_le_mul_of_nonneg_left hx.2 hk.le).trans ?_
    rw [←mul_assoc]
    refine (mul_le_mul_of_nonneg_right hl' (wt_pos _ _).le).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left he hb.le).trans hy.1
  refine hy.2.trans ?_
  rw [wt,norm_smul,Real.norm_of_nonneg hr.le,mul_comm r]
  exact ht.2.le

end TF55
end UnitConjecturesTfcTf055SuperCompare

-- Conjectures.Tfc.Tf055.Supersolve
section UnitConjecturesTfcTf055Supersolve
open MeasureTheory TfcTf000 Tf051Proof Filter Topology
namespace TF55
variable {N : ℕ} {p t : ℝ} {f : Profile N}

private theorem superScalar {e k u v a c d A z : ℝ}
    (he : e < 0) (hk : 1 ≤ k) (hu : 0 < u) (hv : k*u ≤ v) (hv1 : v ≤ 1)
    (ht : 0 < t) (ha : 0 < a) (_hc : 0 < c) (hk' : a*k^e ≤ c/2)
    (hx : c*u^e-d ≤ z) (hx' : A+d+1 ≤ c/2*u^e) :
    u ≤ z*v-(A*v+a*v^(e+1)+t*(v*Real.log v)) := by
  have kp := zero_lt_one.trans_le hk
  have vg := (le_mul_of_one_le_left hu.le hk).trans hv
  have vp := hu.trans_le vg
  have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos kp hu) hv he.le
  rw [Real.mul_rpow kp.le hu.le] at h1
  have h2 : a*v^e ≤ c/2*u^e := by
    refine (mul_le_mul_of_nonneg_left h1 ha.le).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right hk' (by positivity)
  have h3 : 1 + A + a*v^e ≤ z := by linarith
  have h4 := mul_nonpos_of_nonneg_of_nonpos ht.le
    (mul_nonpos_of_nonneg_of_nonpos vp.le (Real.log_nonpos vp.le hv1))
  rw [Real.rpow_add_one vp.ne']
  linarith only [mul_le_mul_of_nonneg_right h3 vp.le,h4,vg]

theorem supersolve (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) :
    ∃ r R : ℝ, 0 < r ∧ 1 ≤ R ∧ ∀ᵐ x ∂volume, R ≤ ‖x‖ →
      f x ≤ pot p t f x * f (r • x) -
        ((J t f-coef N p t-Real.log r)*f (r • x)+coef N p t*f (r • x)^(2/p-1)+
          t*(f (r • x)*Real.log (f (r • x)))) := by
  obtain ⟨q,b,B,hq,hb,hB,h⟩ := superBand hn hp hu ht hf
  obtain ⟨c,d,hc,_,hz⟩ := potBounds hn hp hu ht hf
  let a := coef N p t
  have ha : 0 < a := coef_pos N hp hu ht
  let e := 2/p-2
  have he : e < 0 := sub_neg.mpr (indices hp hu).2
  have tx := (tendsto_rpow_neg_atTop (neg_pos.mpr he)).const_mul a
  rw [mul_zero] at tx
  simp only [neg_neg] at tx
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop (1:ℝ)).and (tx.eventually_lt_const (half_pos hc))).exists
  obtain ⟨r,R,hr,hR,hd⟩ := superDilation hq hb hB h (zero_lt_one.trans_le hk)
  let A := J t f-a-Real.log r
  have te : 0 < -q*e := mul_pos_of_neg_of_neg (neg_neg_of_pos hq) he
  have E := (tendsto_rpow_atTop te).eventually (eventually_ge_atTop ((A+d+1)/(c/2*B^e)))
  obtain ⟨M,hM⟩ := eventually_atTop.1 E
  refine ⟨r,max R M,hr,hR.trans (le_max_left _ _),?_⟩
  filter_upwards [h,hz,hd] with x hx hx' hxD he'
  have ht' := hM (1+‖x‖) (by linarith [(max_le_iff.mp he').2])
  have hp' := (mul_pos hb (wt_pos _ x)).trans_le hx.1
  have h1 : A+d+1 ≤ c/2*(f x)^e := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hp' hx.2 he.le) (half_pos hc).le)
    rw [Real.mul_rpow hB.le (wt_pos _ _).le,wt,←Real.rpow_mul (by positivity),
      ←mul_assoc,mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < c/2*B^e)).mp ht'
  obtain ⟨h2,h3⟩ := hxD (max_le_iff.mp he').1
  rw [show 2/p-1=e+1 by unfold e; ring]
  exact superScalar he hk hp' h2 h3 ht ha hc hk'.le hx'.1 h1

end TF55
end UnitConjecturesTfcTf055Supersolve

-- Conjectures.Tfc.Tf055.SuperPair
section UnitConjecturesTfcTf055SuperPair
open MeasureTheory TfcTf000 AlphaZero Tf051Proof
open Dot042 (Domain mixed dot testPair test_int)
namespace TF55
variable {N : ℕ} {p t r R : ℝ} {f g : Profile N}

set_option maxHeartbeats 700000 in
private theorem superMixed (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hr : 0 < r) (dg : Domain (2/p) g) :
    let φ := fun x => f (r • x)
    let A := J t f-coef N p t-Real.log r
    let E := fun x => (A*φ x+coef N p t*φ x^(2/p-1)+t*(φ x*Real.log (φ x)))*g x
    Integrable E volume ∧ (∫ x,E x) = mixed φ g := by
  intro φ A E
  obtain ⟨hm,hm'⟩ := indices hp hu
  have df : Domain (2/p) f := ⟨hf.lm,hf.l2,hf.near⟩
  have dφ := domainScale df hr
  have hφ : NonnegativeAE φ :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Space N)) hr.ne').ae hf.nn
  obtain ⟨F,hF,eF⟩ := hf.center
  have hb : ∀ᵐ x ∂volume, |φ x| ≤ F 0 := by
    filter_upwards [hφ,(Measure.quasiMeasurePreserving_smul
      (volume : Measure (Space N)) hr.ne').ae eF] with x hx hy
    rw [abs_of_nonneg hx]
    exact hy.trans_le (hF (Set.mem_Ici.mpr le_rfl) (norm_nonneg _) (norm_nonneg _))
  have i : Integrable (fun x => φ x*g x) volume := dφ.l2.integrable_mul dg.l2
  have j := test_int hm dφ dg hφ
  have k := logProdInt hm hm' dφ dg hb
  have ij : Integrable (fun x => A*(φ x*g x)+coef N p t*(φ x^(2/p-1)*g x)) volume :=
    (i.const_mul A).add (j.const_mul _)
  have eq : E = fun x => A*(φ x*g x)+coef N p t*(φ x^(2/p-1)*g x)+
      t*(φ x*Real.log (φ x)*g x) := by funext x; unfold E; ring
  rw [eq]
  refine ⟨ij.add (k.const_mul t),?_⟩
  change Integrable (fun x => φ x^(2/p-1)*g x) volume at j
  change Integrable (fun x => φ x*Real.log (φ x)*g x) volume at k
  rw [integral_add ij (k.const_mul t),integral_add (i.const_mul A) (j.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul]
  let w := fun x => g (r⁻¹ • x)
  have dw := domainScale dg (inv_pos.mpr hr)
  have eg : (fun x => w (r • x)) = g := by funext x; simp [w,inv_smul_smul₀ hr.ne']
  have em := mixedScale (by omega) (zero_lt_one.trans hm) hm' df dw hr
  have h1 : testPair (2/p) φ (fun x => w (r • x)) = r^(-(N:ℝ))*testPair (2/p) f w :=
    dotScale (fun x => f x^(2/p-1)) w hr
  have h2 : (∫ x,φ x*Real.log (φ x)*w (r • x)) = r^(-(N:ℝ))*(∫ x,f x*Real.log (f x)*w x) :=
    dotScale (fun x => f x*Real.log (f x)) w hr
  have h3 : dot φ (fun x => w (r • x)) = r^(-(N:ℝ))*dot f w := dotScale f w hr
  change mixed φ (fun x => w (r • x)) = r ^ (-(N:ℝ)) * (mixed f w - Real.log r * dot f w) at em
  rw [eg,eulerAll hn hp hu ht hf dw] at em
  rw [eg] at h1 h3
  have gw (x : Space N) : w (r • x) = g x := congrFun eg x
  simp only [gw] at h2
  change A*dot φ g+coef N p t*testPair (2/p) φ g+t*(∫ x,φ x*Real.log (φ x)*g x) = _
  rw [h1,h2,h3,em]
  unfold A
  ring


set_option maxHeartbeats 500000 in
theorem superPair (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hr : 0 < r)
    (hs : ∀ᵐ x ∂volume, R ≤ ‖x‖ → f x ≤ pot p t f x*f (r • x) -
      ((J t f-coef N p t-Real.log r)*f (r • x)+coef N p t*f (r • x)^(2/p-1)+
        t*(f (r • x)*Real.log (f (r • x)))))
    (dg : Domain (2/p) g) (hg : ∀ᵐ x ∂volume,0 ≤ g x)
    (hg0 : ∀ᵐ x ∂volume, ‖x‖ < R → g x = 0)
    (hi : Integrable (fun x => pot p t f x*g x^2) volume) :
    Integrable (fun x => pot p t f x*f (r • x)*g x) volume ∧
    dot f g ≤ (∫ x,pot p t f x*f (r • x)*g x)-mixed (fun x => f (r • x)) g := by
  obtain ⟨c,C,hc,hC,h⟩ := superCompare hn hp hu ht hf hr
  have wf := (potSelf hn hp hu ht hf).1
  have df : Domain (2/p) f := ⟨hf.lm,hf.l2,hf.near⟩
  have ic : Integrable (fun x => pot p t f x*f (r • x)*g x) volume := by
    refine ((wf.norm.add hi.norm).const_mul C).mono' ?_ ?_
    · have hm : AEMeasurable (pot p t f) volume := by
        have hm := hf.l2.aemeasurable
        unfold pot
        exact (aemeasurable_const.add (aemeasurable_const.mul (hm.pow_const _))).add (aemeasurable_const.mul hm.log)
      exact ((hm.mul (domainScale df hr).l2.aemeasurable).mul dg.l2.aemeasurable).aestronglyMeasurable
    filter_upwards [h,hf.nn] with x hx hx'
    simp only [Pi.add_apply,Real.norm_eq_abs,abs_mul,abs_pow,
      abs_of_nonneg ((mul_nonneg hc.le hx').trans hx.1),abs_of_nonneg hx']
    calc
      _ ≤ |pot p t f x| *(C*f x)*|g x| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _)) (abs_nonneg _)
      _ = C*|pot p t f x| *(f x*|g x|) := by ring
      _ ≤ C*|pot p t f x| *(f x^2+|g x|^2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [sq_nonneg (f x-|g x|)]
      _ = _ := by ring
  refine ⟨ic,?_⟩
  obtain ⟨ie,ee⟩ := superMixed hn hp hu ht hf hr dg
  rw [← ee,← integral_sub ic ie]
  apply integral_mono_ae (hf.l2.integrable_mul dg.l2) (ic.sub ie)
  filter_upwards [hs,hg,hg0] with x hx gx zx
  simp only [Pi.sub_apply,Pi.mul_apply]
  rcases lt_or_ge ‖x‖ R with hz|hz
  · simp [zx hz]
  simpa only [sub_mul] using mul_le_mul_of_nonneg_right (hx hz) gx

end TF55
end UnitConjecturesTfcTf055SuperPair

-- Conjectures.Tfc.Tf055.NullDecay
section UnitConjecturesTfcTf055NullDecay
open MeasureTheory TfcTf000 TfcTf000.AlphaZero Tf051Proof Filter
open Dot042 (Domain dot mixed)
namespace TF55
variable {N : ℕ} {p t : ℝ} {h f g φ : Profile N}

private theorem clippedCost (hh : Mode p t f h) (dg : Domain (2/p) g)
    (he : ∀ᵐ x ∂volume, 0 ≤ g x ∧ g x ≤ |h x|) :
    Integrable (fun x => pot p t f x*g x^2) volume ∧
    Integrable (fun x => pot p t f x*h x*g x) volume := by
  let a := fun x => g x / h x
  have am : AEStronglyMeasurable a volume :=
    (dg.l2.aemeasurable.div hh.dom.l2.aemeasurable).aestronglyMeasurable
  have ap : ∀ᵐ x ∂volume, ‖a x‖ ≤ 1 ∧ h x*a x = g x := by
    filter_upwards [he] with x hx
    by_cases e : h x = 0
    · have eg := le_antisymm (hx.2.trans_eq (by rw [e,abs_zero])) hx.1
      simp [a,e,eg]
    rw [Real.norm_eq_abs,show a x = g x/h x from rfl,abs_div,abs_of_nonneg hx.1]
    exact ⟨(div_le_one (abs_pos.mpr e)).mpr hx.2,mul_div_cancel₀ _ e⟩
  have iv : Integrable (fun x => pot p t f x*h x*g x) volume := by
    apply (hh.cost.mul_bdd am (ap.mono fun _ hx => hx.1)).congr
    filter_upwards [ap] with x hx
    simp only [sq,mul_assoc,hx.2]
  refine ⟨(iv.mul_bdd am (ap.mono fun _ hx => hx.1)).congr ?_,iv⟩
  filter_upwards [ap] with x hx
  change pot p t f x*h x*g x*a x = _
  rw [show pot p t f x*h x*g x*a x = pot p t f x*(h x*a x)*g x by ring,hx.2]
  ring

private theorem positiveTest (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2)
    (hf : Champion p t f) (hh : Mode p t f h) (hk : KernelEq p t f h)
    (hpos : ∀ᵐ x ∂volume, 0 < f x) (dφ : Domain (2/p) φ)
    (dg : Domain (2/p) g) {C D : ℝ} (hd : 0 < D) (hc : D < C)
    (he : ∀ x, g x = max 0 (h x-C*φ x)) (hg : ∀ᵐ x ∂volume, 0 ≤ g x ∧ g x ≤ |h x|)
    (hi : Integrable (fun x => pot p t f x*g x^2) volume)
    (hj : Integrable (fun x => pot p t f x*h x*g x) volume)
    (hr : criticalForm g ≤ (∫ x,pot p t f x*g x^2)+D*(dot f g)^2)
    (hv : Integrable (fun x => pot p t f x*φ x*g x) volume)
    (hs : dot f g ≤ (∫ x,pot p t f x*φ x*g x)-mixed φ g) :
    ∀ᵐ x ∂volume, g x = 0 := by
  have ig : Integrable (fun x => f x*g x) volume := hf.l2.integrable_mul dg.l2
  have fg : ∀ᵐ x ∂volume, 0 ≤ f x*g x := by
    filter_upwards [hpos,hg] with x hx hy
    exact mul_nonneg hx.le hy.1
  have h0 : 0 ≤ dot f g := integral_nonneg_of_ae fg
  have h1 : dot f g ≤ 1 := by
    have h2 : 2*dot f g ≤ massL2 f+massL2 h := by
      unfold dot massL2
      rw [←integral_const_mul,←integral_add (f:=fun x=>|f x|^2) (g:=fun x=>|h x|^2) hf.l2.abs.integrable_sq hh.dom.l2.abs.integrable_sq]
      apply integral_mono_ae (ig.const_mul _) (hf.l2.abs.integrable_sq.add hh.dom.l2.abs.integrable_sq)
      filter_upwards [hpos,hg] with x hx hy
      change 2*(f x*g x) ≤ |f x|^2+|h x|^2
      rw [abs_of_pos hx]
      nlinarith only [sq_nonneg (f x-|h x|),mul_le_mul_of_nonneg_left hy.2 hx.le]
    linarith only [h2,hf.unit,hh.unit]
  have hx : (∫ x,pot p t f x*g x^2) = mixed h g - C*(∫ x,pot p t f x*φ x*g x) := by
    rw [← hk g dg hi,←integral_const_mul,← integral_sub hj (hv.const_mul C)]
    apply integral_congr_ae
    filter_upwards with x
    rw [he]
    rcases le_total (h x) (C*φ x) with hle|hle
    · rw [max_eq_left (sub_nonpos.mpr hle)]
      ring
    rw [max_eq_right (sub_nonneg.mpr hle)]
    ring
  obtain ⟨hm,hm'⟩ := indices hp hu
  have dc : Domain (2/p) (fun x => h x-C*φ x) := hh.dom.sub (dφ.scale C)
  have hu' := crossPos hn hm hm' dc dg he
  rw [mixedSub hn hm hm' hh.dom dφ dg C] at hu'
  have hz : dot f g = 0 := by
    apply le_antisymm _ h0
    by_contra! ht
    have hc' := mul_lt_mul_of_pos_right hc ht
    linarith only [hc',hu',hr,hx,mul_le_mul_of_nonneg_left hs (hd.trans hc).le,
      mul_le_mul_of_nonneg_left (show dot f g ^ 2 ≤ dot f g by nlinarith only [h0,h1]) hd.le]
  filter_upwards [hpos,(integral_eq_zero_iff_of_nonneg_ae fg ig).mp hz] with x hx hy
  exact (mul_eq_zero.mp hy).resolve_left hx.ne'

private theorem boundSuper (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hh : Mode p t f h) (hk : KernelEq p t f h)
    {r R : ℝ} (hr : 0 < r) (hR : 1 ≤ R)
    (sp : ∀ g : Profile N, Domain (2/p) g → (∀ᵐ x ∂volume, 0 ≤ g x) →
      (∀ᵐ x ∂volume, ‖x‖ < R → g x = 0) →
      Integrable (fun x => pot p t f x*g x^2) volume →
      Integrable (fun x => pot p t f x*f (r • x)*g x) volume ∧
      dot f g ≤ (∫ x,pot p t f x*f (r • x)*g x)-mixed (fun x => f (r • x)) g) :
    ∃ A : ℝ, 0 < A ∧ ∀ᵐ x ∂volume, h x ≤ A*wt ((N:ℝ)/(2/p-1)) x := by
  let q := (N:ℝ)/(2/p-1)
  have hq : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (indices hp hu).1.le)
  obtain ⟨c,K,hc,hK,he⟩ := superCompare hn hp hu ht hf hr
  obtain ⟨b,B,hb,hB,hbnd⟩ := twoSided hn hp hu ht |J t f|
  have hbnd' := hbnd t f ⟨by linarith,by linarith,hf,le_rfl⟩
  have hpos : ∀ᵐ x ∂volume, 0 < f x :=
    hbnd'.mono fun x hx => (mul_pos hb (wt_pos _ x)).trans_le hx.1
  obtain ⟨D,hd,hRank⟩ := rank (N:=N) hn hp hu ht
  obtain ⟨L,hL,peak⟩ := nullPeak hn hp hu ht hf hh hk
  let d := c*(b*(1+R)^(-q))
  have hR' := zero_lt_one.trans_le hR
  have hd' : 0 < d := by unfold d; positivity
  let C := D+1+L/d
  have hC : D < C := by unfold C; linarith [div_pos hL hd']
  have hCp := hd.trans hC
  let φ := fun x => f (r • x)
  let g := fun x => max 0 (h x-C*φ x)
  have df : Domain (2/p) f := ⟨hf.lm,hf.l2,hf.near⟩
  have dφ : Domain (2/p) φ := domainScale df hr
  have dg : Domain (2/p) g := by
    simpa only [sub_zero,Pi.sub_apply,g] using
      truncDomain (hh.dom.sub (dφ.scale C)) (le_refl (0:ℝ))
  have hg : ∀ᵐ x ∂volume, 0 ≤ g x ∧ g x ≤ |h x| := by
    filter_upwards [he,hpos] with x hx hx'
    have hφ : 0 ≤ φ x := (mul_pos hc hx').le.trans hx.1
    exact ⟨le_max_left _ _,max_le (abs_nonneg _)
      ((sub_le_self _ (mul_nonneg hCp.le hφ)).trans (le_abs_self _))⟩
  have hg0 : ∀ᵐ x ∂volume, ‖x‖ < R → g x = 0 := by
    filter_upwards [peak,he,hbnd'] with x hx hi hj
    intro hxr
    have hw : (1+R)^(-q) ≤ wt q x := Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith) (neg_nonpos.mpr hq)
    have hφ : d ≤ φ x := (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hw hb.le).trans hj.1) hc.le).trans hi.1
    have hl : L ≤ C*d := (div_le_iff₀ hd').mp (by unfold C; linarith)
    exact max_eq_left (sub_nonpos.mpr (((le_abs_self _).trans hx).trans
      (hl.trans (mul_le_mul_of_nonneg_left hφ hCp.le))))
  obtain ⟨i,j⟩ := clippedCost hh dg hg
  obtain ⟨v,s⟩ := sp g dg (hg.mono fun _ x => x.1) hg0 i
  have hz := positiveTest hn hp hu hf hh hk hpos dφ dg hd hC (fun _ => rfl) hg i j
    (hRank hf dg.l2 dg.near i) v s
  refine ⟨C*(K*B),by positivity,?_⟩
  filter_upwards [hz,he,hbnd'] with x hx hy hw
  have hl : h x ≤ C*φ x := sub_nonpos.mp ((le_max_right 0 (h x-C*φ x)).trans_eq hx)
  rw [mul_assoc C,mul_assoc K]
  exact hl.trans (mul_le_mul_of_nonneg_left
    (hy.2.trans (mul_le_mul_of_nonneg_left hw.2 hK.le)) hCp.le)

theorem nullDecay (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hh : Mode p t f h) (hk : KernelEq p t f h) :
    ∃ A : ℝ, 0 < A ∧ ∀ᵐ x ∂volume, |h x| ≤ A*wt ((N:ℝ)/(2/p-1)) x := by
  obtain ⟨r,R,hr,hR,hs⟩ := supersolve hn hp hu ht hf
  obtain ⟨A,hA,ha⟩ := boundSuper hn hp hu ht hf hh hk hr hR
    (fun _ dg => superPair hn hp hu ht hf hr hs dg)
  obtain ⟨B,_,hb⟩ := boundSuper hn hp hu ht hf (negMode hh) (negKernel hn hp hu hh hk) hr hR
    (fun _ dg => superPair hn hp hu ht hf hr hs dg)
  refine ⟨max A B,hA.trans_le (le_max_left _ _),?_⟩
  filter_upwards [ha,hb] with x hx hy
  exact abs_le'.mpr ⟨hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (wt_pos _ x).le),
    hy.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (wt_pos _ x).le)⟩

theorem nullInt (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hh : Mode p t f h) (hk : KernelEq p t f h) :
    Integrable h volume := by
  obtain ⟨A,_,ha⟩ := nullDecay hn hp hu ht hf hh hk
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hm,hm'⟩ := indices hp hu
  have hq : (N:ℝ) < (N:ℝ)/(2/p-1) := (lt_div_iff₀ (sub_pos.mpr hm)).mpr
    (mul_lt_of_lt_one_right hn' (by linarith))
  apply ((wtInt hq).const_mul A).mono' hh.dom.l2.aestronglyMeasurable
  simpa only [Real.norm_eq_abs] using ha

end TF55
end UnitConjecturesTfcTf055NullDecay
