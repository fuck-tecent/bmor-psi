import Conjectures.Tfc.Tf055.PackShellKernel
import Conjectures.Tfc.Tf055.PackSApprox
import Conjectures.Tfc.Tf055.Prior45Tangent
import Conjectures.Tfc.Tf055.PackNegative

-- Conjectures.Tfc.Tf055.LogSob
section UnitConjecturesTfcTf055LogSob
open MeasureTheory Set TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Tf051Proof
open Dot042 (Domain)
noncomputable section
namespace TF55
variable {N : ℕ} {m : ℝ} {h : Profile N}

private theorem annulus (hn : 1 ≤ N) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (∫ z : Space N, (Ioo r 1).indicator (fun t : ℝ => t^(-(N:ℝ))) ‖z‖) =
      sphereCoefficient N * (-Real.log r) := by
  let : NeZero N := ⟨by omega⟩
  let : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let f := (Ioo r 1).indicator (fun t : ℝ => t^(-(N:ℝ)))
  have hscalar : (∫ x in Ioi (0:ℝ), x^(N-1)*f x) = -Real.log r := by
    calc
      _ = ∫ x in Ioi (0:ℝ), (Ioo r 1).indicator (fun t : ℝ => t⁻¹) x := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx0
        by_cases hx : x ∈ Ioo r 1
        · simp only [f,indicator_of_mem hx]
          rw [← Real.rpow_natCast x (N-1),Nat.cast_sub hn,Nat.cast_one,
            ← Real.rpow_add (show 0 < x from hx0),show (N:ℝ)-1+ -(N:ℝ) = -1 by ring,
            Real.rpow_neg_one]
        · simp only [f,indicator_of_notMem hx,mul_zero]
      _ = _ := by
        rw [setIntegral_indicator measurableSet_Ioo,inter_eq_self_of_subset_right
          (show Ioo r 1 ⊆ Ioi 0 from fun _ hx => hr.trans hx.1),
          ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hr1,
          integral_inv_of_pos hr one_pos,one_div,Real.log_inv]
  change (∫ z : Space N, f ‖z‖ ∂lebesgue N) = _
  rw [integral_fun_norm_addHaar (lebesgue N) f]
  simp only [finrank_euclideanSpace_fin,nsmul_eq_mul,smul_eq_mul,hscalar]
  rw [← mul_assoc,← sphereCoefficient_eq_dimension_ballVolume hn]

private def osc (h : Profile N) (p : Space N × Space N) :=
  criticalNearKernel N 0 p.2 * (h p.1 - h (p.1-p.2))^2

private theorem osc_nn (h : Profile N) (x z : Space N) : 0 ≤ osc h (x,z) :=
  mul_nonneg (indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _) (sq_nonneg _)

set_option maxHeartbeats 600000 in
private theorem osc_int (hh : Domain m h) :
    Integrable (osc h) (volume.prod volume) := by
  have hk : Measurable (criticalNearKernel N 0) :=
    (measurable_norm.pow_const _).indicator measurableSet_ball
  have hm : AEStronglyMeasurable (fun p : Space N × Space N => h (p.1-p.2))
      (volume.prod volume) :=
    hh.l2.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub (volume : Measure (Space N)) volume)
  have hs : AEStronglyMeasurable (osc h) (volume.prod volume) :=
    (hk.comp measurable_snd).aestronglyMeasurable.mul
      ((hh.l2.aestronglyMeasurable.comp_fst.sub hm).pow 2)
  refine (integrable_prod_iff' hs).mpr ⟨Filter.Eventually.of_forall fun z => ?_,?_⟩
  · exact ((hh.l2.sub (memLp_translate hh.l2 z)).integrable_sq).const_mul (criticalNearKernel N 0 z)
  · have hn : Integrable (nearIntegrand h) volume := hh.near
    apply hn.congr
    filter_upwards with z
    have he (x : Space N) : ‖osc h (x,z)‖ = osc h (x,z) := by
      rw [Real.norm_eq_abs,abs_of_nonneg (osc_nn h x z)]
    simp only [he]
    simp only [osc,integral_const_mul,
      nearIntegrand,translationError,massL2,Pi.sub_apply,TfcTf000.translate,sq_abs,lebesgue]

set_option maxHeartbeats 600000 in
private theorem large_ent (hn : 1 ≤ N) (hh : Domain m h) (x : Space N)
    (hx : Integrable (fun z => osc h (x,z)) volume) (h1 : 1 ≤ |h x|) :
    |ent (h x)| ≤ (2*(∫ z, osc h (x,z)) + 2*(h x)^2*massL2 h) /
      (sphereCoefficient N*(2/(N:ℝ))) := by
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast hn
  have hpos := zero_lt_one.trans_le h1
  let r := |h x|^(-(2:ℝ)/(N:ℝ))
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) hn0.le)
  have hr2 : r^(-(N:ℝ)) = (h x)^2 := by
    unfold r
    rw [← Real.rpow_mul hpos.le,
      show -(2:ℝ)/(N:ℝ)* -(N:ℝ) = 2 by field_simp,Real.rpow_two,sq_abs]
  let F := (Ioo r 1).indicator (fun t : ℝ => t^(-(N:ℝ)))
  have htr : Integrable (fun z => h (x-z)^2) volume := (show Integrable (fun z => h z^2) volume from hh.l2.integrable_sq).comp_sub_left x
  have hi : (∫ z : Space N, (h x)^2 * F ‖z‖) ≤
      ∫ z : Space N, 2*osc h (x,z) + 2*(h x)^2*h (x-z)^2 := by
    refine integral_mono_of_nonneg ?_ ((hx.const_mul 2).add (htr.const_mul (2*(h x)^2))) ?_
    · filter_upwards with z
      exact mul_nonneg (sq_nonneg _) (indicator_nonneg
        (fun t (ht : t ∈ Ioo r 1) => Real.rpow_nonneg (hr.trans ht.1).le (-(N:ℝ))) _)
    · filter_upwards with z
      by_cases hz : ‖z‖ ∈ Ioo r 1
      · have hball : z ∈ Metric.ball (0 : Space N) 1 := by
          simpa only [Metric.mem_ball,dist_zero_right] using hz.2
        have hk := Real.rpow_le_rpow_of_nonpos hr hz.1.le (neg_nonpos.mpr hn0.le)
        rw [hr2] at hk
        have hs : (h x)^2 ≤ 2*(h x - h (x-z))^2 + 2*h (x-z)^2 := by
          linarith [sq_nonneg (h x-2*h (x-z))]
        simp only [F,indicator_of_mem hz,osc,criticalNearKernel,indicator_of_mem hball,zero_sub]
        linarith only [mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg (norm_nonneg z) (-(N:ℝ))),
          mul_le_mul_of_nonneg_right hk (sq_nonneg (h (x-z)))]
      · simp only [F,indicator_of_notMem hz,mul_zero]
        exact add_nonneg (mul_nonneg (by norm_num) (osc_nn h x z)) (by positivity)
  have htr' : (∫ z, h (x-z)^2) = massL2 h := by
    simpa only [massL2,sq_abs,lebesgue] using integral_sub_left_eq_self (fun z => h z^2) volume x
  rw [integral_add (hx.const_mul 2) (htr.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,htr'] at hi
  unfold F at hi
  rw [annulus hn hr hr1] at hi
  unfold r at hi
  rw [Real.log_rpow hpos,Real.log_abs] at hi
  have hsc := sphereCoefficient_pos hn
  apply (le_div_iff₀ (by positivity : 0 < sphereCoefficient N*(2/(N:ℝ)))).mpr
  rw [ent,abs_of_nonneg (mul_nonneg (sq_nonneg _) (by
    rw [← Real.log_abs]; exact Real.log_nonneg h1))]
  exact le_trans (le_of_eq (by ring : _ = (h x)^2*(sphereCoefficient N * -(-(2:ℝ)/↑N*Real.log (h x))))) hi

private theorem small_ent (hu : m < 2) {z : ℝ} (h : |z| ≤ 1) :
    |ent z| ≤ |z|^m/(2-m) := by
  have hd := sub_pos.mpr hu
  by_cases hz : z = 0
  · subst z
    rw [ent,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,abs_zero]
    positivity
  have hp := abs_pos.mpr hz
  rw [ent,abs_mul,abs_of_nonneg (sq_nonneg z),← Real.log_abs z,
    abs_of_nonpos (Real.log_nonpos hp.le h),← Real.log_inv]
  have hl := Real.log_le_rpow_div (inv_nonneg.mpr hp.le) hd
  refine (mul_le_mul_of_nonneg_left hl (sq_nonneg z)).trans_eq ?_
  rw [Real.inv_rpow hp.le,← Real.rpow_neg hp.le,← mul_div_assoc,← sq_abs z,
    ← Real.rpow_two,← Real.rpow_add hp,show (2:ℝ)+ -(2-m)=m by ring]

theorem logSob (hn : 2 ≤ N) (hm : 1 < m) (hu : m < 2) (hh : Domain m h) :
    Integrable (fun x => ent (h x)) volume := by
  have ho := osc_int hh
  have hi := ((ho.integral_prod_left.const_mul (2:ℝ)).add
    ((hh.l2.integrable_sq.const_mul (2:ℝ)).mul_const (massL2 h))).div_const
      (sphereCoefficient N*(2/(N:ℝ)))
  have hj := (finite_power_integrable (zero_lt_one.trans hm) hh.lm).div_const (2-m)
  apply (hj.add hi).mono' (ent_cont.comp_aestronglyMeasurable hh.l2.aestronglyMeasurable)
  filter_upwards [ho.prod_right_ae] with x hx
  rw [Real.norm_eq_abs]
  have hn' : 1 ≤ N := by omega
  have hd := sub_pos.mpr hu
  have hsc := sphereCoefficient_pos hn'
  change |ent (h x)| ≤ |h x|^m/(2-m) + (2*(∫ z, osc h (x,z)) +
    2*(h x)^2*massL2 h)/(sphereCoefficient N*(2/(N:ℝ)))
  rcases le_total |h x| 1 with hz|hz
  · have ha : 0 ≤ ∫ z, osc h (x,z) := integral_nonneg (osc_nn h x)
    have hb : 0 ≤ massL2 h := integral_nonneg fun _ => sq_nonneg _
    exact (small_ent hu hz).trans (le_add_of_nonneg_right (by positivity))
  · exact (large_ent hn' hh x hx hz).trans (le_add_of_nonneg_left (by positivity))

end TF55
end
end UnitConjecturesTfcTf055LogSob

-- Conjectures.Tfc.Tf055.PotPair
section UnitConjecturesTfcTf055PotPair
open MeasureTheory TfcTf000 AlphaZero Tf051Proof
open Dot042 (Domain mixed dot testPair test_int)
namespace TF55
variable {N : ℕ} {p t : ℝ} {f h : Profile N}

private theorem potData (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) :
    (∀ᵐ x ∂volume, 0 < f x) ∧ ∃ A : ℝ, ∀ᵐ x ∂volume, |f x| ≤ A := by
  obtain ⟨b,B,hb,hB,he⟩ := twoSided hn hp hu ht |J t f|
  have he' := he t f ⟨by linarith,by linarith,hf,le_rfl⟩
  have hpos : ∀ᵐ x ∂volume, 0 < f x :=
    he'.mono fun x hx => (mul_pos hb (wt_pos _ x)).trans_le hx.1
  refine ⟨hpos,B,?_⟩
  filter_upwards [he',hpos] with x hx hx'
  rw [abs_of_pos hx']
  exact hx.2.trans (mul_le_of_le_one_right hB.le
    (wt_le (div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (indices hp hu).1.le)) x))

private theorem formula (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hh : Domain (2/p) h) :
    Integrable (fun x => pot p t f x*f x*h x) volume ∧
    (∫ x,pot p t f x*f x*h x) = (J t f-coef N p t+t)*dot f h +
      coef N p t*(2/p-1)*testPair (2/p) f h + t*(∫ x,f x*Real.log (f x)*h x) := by
  obtain ⟨hpos,_,hb⟩ := potData hn hp hu ht hf
  obtain ⟨hm,hm'⟩ := indices hp hu
  have df : Domain (2/p) f := ⟨hf.lm,hf.l2,hf.near⟩
  have i : Integrable (fun x => f x*h x) volume := hf.l2.integrable_mul hh.l2
  have j := test_int hm df hh hf.nn
  have k := logProdInt hm hm' df hh hb
  let A := J t f-coef N p t+t
  let B := coef N p t*(2/p-1)
  have he : (fun x => pot p t f x*f x*h x) =ᵐ[volume]
      (fun x => A*(f x*h x)+B*(f x^(2/p-1)*h x)+t*(f x*Real.log (f x)*h x)) := by
    filter_upwards [hpos] with x hx
    rw [show f x^(2/p-1) = f x^(2/p-2)*f x by
      rw [← Real.rpow_add_one hx.ne',show 2/p-2+1=2/p-1 by ring]]
    unfold A B pot
    ring
  have ij : Integrable (fun x => A*(f x*h x)+B*(f x^(2/p-1)*h x)) volume :=
    (i.const_mul A).add (j.const_mul B)
  refine ⟨(ij.add (k.const_mul t)).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_add ij (k.const_mul t),
    integral_add (i.const_mul A) (j.const_mul B),integral_const_mul,integral_const_mul,
    integral_const_mul]
  rfl

theorem potPair (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hh : Domain (2/p) h)
    (hi : Integrable (fun x => f x^(2/p-2)*h x^2) volume) :
    Integrable (fun x => pot p t f x*f x*h x) volume ∧
    (∫ x,pot p t f x*f x*h x)-mixed f h =
      t*dot f h+coef N p t*(2/p-2)*testPair (2/p) f h := by
  obtain ⟨hpos,_,hb⟩ := potData hn hp hu ht hf
  obtain ⟨hm,hm'⟩ := indices hp hu
  have df : Domain (2/p) f := ⟨hf.lm,hf.l2,hf.near⟩
  obtain ⟨hed,_,hpr,_⟩ := entropyBoth hm hm' df hh hpos
    (hb.mono fun x hx => (le_abs_self _).trans hx) hi (logSob hn hm hm' hh)
  have el := eulerCore hn hp hu ht hf hh (fun s _ => hpr s) hed
  obtain ⟨hi',eq⟩ := formula hn hp hu ht hf hh
  refine ⟨hi',?_⟩
  rw [eq,el]
  unfold coef
  ring

theorem potSelf (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) :
    Integrable (fun x => pot p t f x*f x^2) volume ∧
    (∫ x,pot p t f x*f x^2) = criticalForm f + t - (2/p)*(t+2/(N:ℝ))/2 := by
  have df : Domain (2/p) f := ⟨hf.lm,hf.l2,hf.near⟩
  obtain ⟨i,e⟩ := formula hn hp hu ht hf df
  have hpos := (potData hn hp hu ht hf).1
  have hd : dot f f = 1 := by simpa only [dot,massL2,lebesgue,←sq,sq_abs] using hf.unit
  have ht' : testPair (2/p) f f = 1 := by
    apply Eq.trans _ hf.mass
    apply integral_congr_ae
    filter_upwards [hpos] with x hx
    rw [absPow,abs_of_pos hx,← Real.rpow_add_one hx.ne',sub_add_cancel]
  have hl : (∫ x,f x*Real.log (f x)*f x) = entropy f := by
    apply integral_congr_ae
    filter_upwards with x
    unfold ent
    ring
  simp only [mul_assoc,sq] at i e ⊢
  refine ⟨i,?_⟩
  rw [hd,ht'] at e
  simp only [mul_assoc] at hl
  rw [e,hl,J,coef,liftA]
  have hne := (sub_pos.mpr (indices hp hu).2).ne'
  field_simp
  ring

end TF55
end UnitConjecturesTfcTf055PotPair

-- Conjectures.Tfc.Tf055.Stable
section UnitConjecturesTfcTf055Stable
open MeasureTheory TfcTf000 AlphaZero CriticalProfile Tf051Proof
namespace TF55
variable {N : ℕ} {p t : ℝ} {f h : Profile N}

theorem stableData (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hh : MemLp h 2 volume)
    (hnf : FiniteNearForm h) (hi : Integrable (fun x => pot p t f x*h x^2) volume) :
    Dot042.Domain (2/p) h ∧ Integrable (fun x => f x ^ (2/p-2)*h x^2) volume ∧
      (∀ᵐ x ∂volume, 0 < f x) ∧ ∃ B : ℝ, ∀ᵐ x ∂volume, f x ≤ B := by
  have hm := indices hp hu
  have df : Dot042.Domain (2/p) f := ⟨hf.lm,hf.l2,hf.near⟩
  obtain ⟨b,B,hb,hB',hfg⟩ := twoSided hn hp hu ht |J t f|
  have he := hfg t f ⟨by linarith,by linarith,hf,le_rfl⟩
  have hpos : ∀ᵐ x ∂volume, 0 < f x :=
    he.mono fun x hx => (mul_pos hb (wt_pos _ x)).trans_le hx.1
  have hB : ∀ᵐ x ∂volume, f x ≤ B :=
    he.mono fun x hx => hx.2.trans (mul_le_of_le_one_right hB'.le
      (wt_le (div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hm.1.le)) x))
  have hw : Integrable (fun x => f x^(2/p-2)*h x^2) volume := by
    obtain ⟨c,C,hc,_,he⟩ := potBounds hn hp hu ht hf
    refine ((hi.add (hh.integrable_sq.const_mul C)).div_const c).mono'
      ((hf.l2.aemeasurable.pow_const (2/p-2)).mul
        (hh.aemeasurable.pow_const 2)).aestronglyMeasurable ?_
    filter_upwards [he,hpos] with x hx hx'
    simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg
      (Real.rpow_nonneg hx'.le (2/p-2)) (sq_nonneg (h x))),Pi.add_apply]
    rw [le_div_iff₀ hc]
    linarith only [mul_le_mul_of_nonneg_right hx.1 (sq_nonneg (h x))]
  have dh := TF45.jacDomain hm.1 hm.2 df hpos hh hnf hw
  exact ⟨dh,hw,hpos,B,hB⟩

theorem stable (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hh : MemLp h 2 volume) (hd : Dot042.dot f h = 0)
    (hnf : FiniteNearForm h) (hi : Integrable (fun x => pot p t f x*h x^2) volume) :
    Dot042.Domain (2/p) h ∧ Integrable (fun x => f x ^ (2/p-2)*h x^2) volume ∧
      2/p*coef N p t*(Dot042.testPair (2/p) f h)^2 ≤
        (∫ x, pot p t f x*h x^2) - criticalForm h := by
  have hm := indices hp hu
  have df : Dot042.Domain (2/p) f := ⟨hf.lm,hf.l2,hf.near⟩
  obtain ⟨dh,hw,hpos,B,hB⟩ := stableData hn hp hu ht hf hh hnf hi
  refine ⟨dh,hw,?_⟩
  have il := logSquareInt hm.2 df dh hpos hB hw
  have eq : (∫ x, pot p t f x*h x^2) = (J t f-coef N p t+t)*massL2 h +
      coef N p t*(2/p-1)*(∫ x, f x^(2/p-2)*h x^2) + t*(∫ x,Real.log (f x)*h x^2) := by
    have h2 : massL2 h = ∫ x, h x^2 := by simp only [massL2,sq_abs,lebesgue]
    rw [h2,← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_add (hh.integrable_sq.const_mul _) (hw.const_mul _),
      ← integral_add (show Integrable (fun x => (J t f-coef N p t+t)*h x^2 +
        coef N p t*(2/p-1)*(f x^(2/p-2)*h x^2)) volume from ((hh.integrable_sq.const_mul (J t f-coef N p t+t)).add
        (hw.const_mul (coef N p t*(2/p-1))))) (il.const_mul t)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [pot,add_mul,mul_assoc]
  rw [eq]
  exact hessian hn hp hu ht hf dh hd hpos hB hw (logSob hn hm.1 hm.2 dh)

end TF55
end UnitConjecturesTfcTf055Stable

-- Conjectures.Tfc.Tf055.NullCross
section UnitConjecturesTfcTf055NullCross
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open Tf051Proof
namespace TF55
variable {N : ℕ} {p t : ℝ} {f h v : Profile N}
open Dot042 (Domain dot mixed perturb testPair)

private theorem nullCrossAux {g W : Profile N} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (wf : Integrable (fun x => W x*f x^2) volume)
    (wg : Integrable (fun x => W x*g x^2) volume) :
    Integrable (fun x => W x*f x*g x) volume := by
  refine (wf.norm.add wg.norm).mono' ?_ ?_
  · have eq : (fun x => W x*f x*g x) = fun x => (W x*f x^2/f x)*g x := by
      funext x
      by_cases h : f x = 0
      · simp [h]
      field_simp
    rw [eq]
    exact ((wf.aemeasurable.div hf.aestronglyMeasurable.aemeasurable).mul
      hg.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  filter_upwards with x
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_mul,abs_pow]
  rw [mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  nlinarith [sq_nonneg (|f x|-|g x|)]

theorem modeCross (hh : Mode p t f h) (hv : MemLp v 2 volume)
    (hw : Integrable (fun x => pot p t f x*v x^2) volume) :
    Integrable (fun x=>pot p t f x*h x*v x) volume :=
  nullCrossAux hh.dom.l2 hv hh.cost hw

theorem nullPoly {A B : ℝ} (h : ∀ s : ℝ, 0 ≤ (0:ℝ) + 2*s*A+s^2*B) : A=0 := by
  have hl : IsLocalMin (fun s:ℝ=> (0:ℝ)+2*s*A+s^2*B) 0 := by
    filter_upwards with s
    simpa using h s
  have he := hl.hasDerivAt_eq_zero (Dot042.quadratic_deriv 0 A B)
  linarith

theorem nullDot (hf : MemLp f 2 volume) (hh : Mode p t f h) (hv : MemLp v 2 volume) (s : ℝ) :
    dot f (perturb h v s) = s*dot f v := by
  have e : (fun x=>f x*perturb h v s x) =
      fun x=>f x*h x+s*(f x*v x) := by
    funext x
    simp only [perturb,Pi.add_apply,P2Mass.amplitude]
    ring
  unfold dot
  rw [e,integral_add (f:=fun x=>f x*h x) (g:=fun x=>s*(f x*v x)) (hf.integrable_mul hh.dom.l2) ((hf.integrable_mul hv).const_mul s),
    integral_const_mul,show (∫ x, f x*h x) = 0 from hh.ortho,zero_add]

end TF55
end
end UnitConjecturesTfcTf055NullCross

-- Conjectures.Tfc.Tf055.Rank
section UnitConjecturesTfcTf055Rank
open MeasureTheory TfcTf000 AlphaZero CriticalProfile Tf051Proof
open Dot042 hiding entropy
namespace TF55
variable {N : ℕ} {p t : ℝ} {f h : Profile N}

theorem rankDiagonal (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) :
    Integrable (fun x => pot p t f x*f x^2) volume ∧
    (∫ x, pot p t f x*f x^2) = criticalForm f+t+coef N p t*(2/p-2) := by
  obtain ⟨hi,he⟩ := potSelf hn hp hu ht hf
  refine ⟨hi,?_⟩
  rw [he,coef,liftA]
  have hne := (sub_pos.mpr (indices hp hu).2).ne'
  field_simp
  ring

theorem rankSquareExpand {V : Profile N} (s : ℝ)
    (hh : Integrable (fun x => V x*h x^2) volume)
    (hf : Integrable (fun x => V x*f x^2) volume)
    (hp : Integrable (fun x => V x*f x*h x) volume) :
    Integrable (fun x => V x*perturb h f s x^2) volume ∧
    (∫ x, V x*perturb h f s x^2) = (∫ x, V x*h x^2) +
      2*s*(∫ x, V x*f x*h x)+s^2*(∫ x, V x*f x^2) := by
  have eq : (fun x => V x*perturb h f s x^2) =
      (fun x => V x*h x^2+2*s*(V x*f x*h x)+s^2*(V x*f x^2)) := by
    ext x
    simp only [perturb,P2Mass.amplitude,Pi.add_apply]
    ring
  rw [eq]
  have ha : Integrable (fun x => V x*h x^2+2*s*(V x*f x*h x)) volume :=
    hh.add (hp.const_mul (2*s))
  have hb := hf.const_mul (s^2)
  refine ⟨ha.add hb,?_⟩
  rw [integral_add ha hb,integral_add hh (hp.const_mul (2*s)),integral_const_mul,
    integral_const_mul]

private theorem rankAlg {m L t r k a b c d a' : ℝ}
    (hm : 1 < m) (hL : 0 < L) (ht : 0 < t)
    (hw : m*L*r^2 ≤ a-b)
    (hp : c-d = t*0 + L*(m-2)*r) :
    b+2*k*d+k^2*a' ≤ a+2*k*c+k^2*(a'+t+L*(m-2))+(3*L)*k^2 := by
  have hs := mul_nonneg hL.le (sq_nonneg (r-k))
  have hm2 := mul_nonneg (mul_nonneg (sub_pos.mpr hm).le hL.le) (sq_nonneg (r+k))
  have htk := mul_nonneg ht.le (sq_nonneg k)
  have hLk := mul_nonneg hL.le (sq_nonneg k)
  linarith only [hw,congrArg (fun x => 2*k*x) hp, hs,hm2,htk,hLk]

theorem rank (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t) :
    ∃ D : ℝ, 0 < D ∧ ∀ {f h : Profile N}, Champion p t f → MemLp h 2 volume →
      FiniteNearForm h → Integrable (fun x => pot p t f x*h x^2) volume →
      criticalForm h ≤ (∫ x, pot p t f x*h x^2)+D*(dot f h)^2 := by
  have hc := coef_pos N hp hu ht
  refine ⟨3*coef N p t,by positivity,?_⟩
  intro f h hf hh hnf hi
  obtain ⟨dh,hi',_,_⟩ := stableData hn hp hu ht hf hh hnf hi
  have df : Domain (2/p) f := ⟨hf.lm,hf.l2,hf.near⟩
  obtain ⟨hf2,ef⟩ := rankDiagonal hn hp hu ht hf
  let k := dot f h
  let w := perturb h f (-k)
  have dw : Domain (2/p) w := dh.add (df.scale (-k))
  have fw : dot f w = 0 := by
    have e : (fun x => f x*w x) = fun x => f x*h x + (-k)*(f x^2) := by
      ext x
      simp only [w,perturb,P2Mass.amplitude,Pi.add_apply]
      ring
    have hf' : MemLp f 2 volume := hf.l2
    have hfsmall : Integrable (fun x => f x*h x) volume := hf'.integrable_mul hh
    have hs : (∫ x, f x^2) = 1 := (sq_mass f).trans hf.unit
    rw [dot,e,integral_add hfsmall (hf'.integrable_sq.const_mul _),integral_const_mul,hs]
    simp [k,dot]
  have wi := (rankSquareExpand (-k) hi hf2 (potPair hn hp hu ht hf dh hi').1).1
  obtain ⟨_,wi',hw⟩ := stable hn hp hu ht hf dw.l2 fw dw.near wi
  obtain ⟨hfw,ew⟩ := potPair hn hp hu ht hf dw wi'
  rw [fw] at ew
  have em : mixed f w = mixed w f := by
    unfold mixed
    rw [add_comm f w]
    ring
  rw [em] at ew
  have hm := indices hp hu
  have eg := energy_expand (by omega : 1 ≤ N) (zero_lt_one.trans hm.1) hm.2 dw df k
  have es := (rankSquareExpand k (h:=w) wi hf2 hfw).2
  have eh : perturb w f k = h := by
    ext x
    simp only [w,perturb,Pi.add_apply,P2Mass.amplitude]
    ring
  rw [eh] at eg es
  rw [ef] at es
  rw [eg,es]
  exact rankAlg hm.1 hc ht hw ew
end TF55
end UnitConjecturesTfcTf055Rank

-- Conjectures.Tfc.Tf055.NullEL
section UnitConjecturesTfcTf055NullEL
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open Tf051Proof
namespace TF55
variable {N : ℕ} {p t : ℝ} {f h v : Profile N}
open Dot042 (Domain dot mixed perturb testPair)

theorem modeKernel (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hh : Mode p t f h) : KernelEq p t f h := by
  obtain ⟨D,_,hr⟩ := rank hn hp hu ht
  obtain ⟨hm,hm'⟩ := indices hp hu
  intro v hv hw
  have ic := modeCross hh hv.l2 hw
  have ec : (∫ x, pot p t f x*h x*v x) = (∫ x, pot p t f x*v x*h x) := by
    simp only [mul_right_comm (pot p t f _) (h _) (v _)]
  have ic' : Integrable (fun x=>pot p t f x*v x*h x) volume := by
    simpa only [mul_right_comm (pot p t f _) (h _) (v _)] using ic
  rw [ec,←sub_eq_zero]
  apply nullPoly (B:=(∫ x,pot p t f x*v x^2) + D*(dot f v)^2-criticalForm v)
  intro s
  obtain ⟨isq,esq⟩ := rankSquareExpand s hh.cost hw ic'
  have hd : Domain (2/p) (perturb h v s) := hh.dom.add (hv.scale s)
  have hle := hr hf hd.l2 hd.near isq
  rw [esq,hh.eq,Dot042.energy_expand (by omega : 1 ≤ N) (zero_lt_one.trans hm) hm' hh.dom hv,
    nullDot hf.l2 hh hv.l2] at hle
  linarith only [hle]

theorem nullEL (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hh : Mode p t f h) :
    KernelEq p t f h ∧ testPair (2/p) f h=0 := by
  have hk := modeKernel hn hp hu ht hf hh
  refine ⟨hk,?_⟩
  have df : Domain (2/p) f := ⟨hf.lm,hf.l2,hf.near⟩
  have hi := (stableData hn hp hu ht hf hh.dom.l2 hh.dom.near hh.cost).2.1
  have he := (potPair hn hp hu ht hf hh.dom hi).2
  have hf' := (potSelf hn hp hu ht hf).1
  have eq := hk f df hf'
  have es : mixed h f = mixed f h := by
    unfold mixed
    rw [add_comm h f]
    ring
  simp only [mul_right_comm (pot p t f _) (h _) (f _),es] at eq
  rw [eq,sub_self,hh.ortho,mul_zero,zero_add] at he
  exact (mul_eq_zero.mp he.symm).resolve_left
    (mul_ne_zero (coef_pos N hp hu ht).ne' (sub_ne_zero.mpr (indices hp hu).2.ne))

end TF55
end
end UnitConjecturesTfcTf055NullEL
