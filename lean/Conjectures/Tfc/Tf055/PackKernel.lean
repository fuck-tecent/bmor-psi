import Conjectures.Tfc.Tf042.Variation
import Conjectures.Tfc.Tf042.Obstruction

-- Conjectures.Tfc.Tf055.CoreBound
section UnitConjecturesTfcTf055CoreBound
open TfcTf000 TfcTf000.AlphaZero MeasureTheory Metric Set
namespace TF55

variable {N : ℕ} {R : ℝ} {f : Profile N}

theorem coreScale (f : Profile N) (hr : 0 < R) :
    (∫ x in ball 0 1, f (R • x)) = R ^ (-(N:ℝ)) * (∫ x in ball 0 R, f x) := by
  have he : (ball (0 : Space N) 1).indicator (fun x => f (R • x)) =
      fun x => (ball (0 : Space N) R).indicator f (R • x) := by
    funext x
    have hm : R • x ∈ ball (0 : Space N) R ↔ x ∈ ball (0 : Space N) 1 := by
      rw [mem_ball, mem_ball, dist_zero_right, dist_zero_right, norm_smul,
        Real.norm_of_nonneg hr.le, mul_lt_iff_lt_one_right hr]
    by_cases hx : x ∈ ball (0 : Space N) 1
    · rw [indicator_of_mem hx, indicator_of_mem (hm.mpr hx)]
    rw [indicator_of_notMem hx, indicator_of_notMem (mt hm.mp hx)]
  rw [← integral_indicator measurableSet_ball, he,
    ← integral_indicator (f := f) measurableSet_ball]
  simpa only [inv_inv, smul_eq_mul, Space, finrank_euclideanSpace_fin, Real.rpow_neg hr.le,
    Real.rpow_natCast, inv_pow] using
    Measure.integral_comp_inv_smul_of_nonneg volume ((ball 0 R).indicator f) (inv_pos.mpr hr).le

theorem coreLower (hR : 1 ≤ R) (hf : IntegrableOn f (ball 0 R)) (hp : ∀ᵐ x, 0 ≤ f x) :
    R^(-(N:ℝ)) * (∫ x in ball 0 1, f x) ≤ ∫ x in ball 0 1, f (R • x) := by
  have hr := zero_lt_one.trans_le hR
  rw [coreScale f hr]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hf (ae_restrict_of_ae hp) (ball_subset_ball hR).eventuallySubset)
    (by positivity)

theorem coreBound (hn : 1 ≤ N) {q : ℝ} (hq : 0 < q) (hne : q ≠ (N:ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ) (f : Profile N) (R : ℝ), 0 ≤ B →
      AEStronglyMeasurable f volume → (∀ᵐ x, 0 ≤ f x) →
      (∀ᵐ x, f x ≤ B ∧ (1 ≤ ‖x‖ → f x ≤ B*‖x‖^(-q))) → 1 ≤ R →
      (∫ x in ball 0 1, f (R • x)) ≤ C * B * R^(-min q (N:ℝ)) := by
  rcases hne.lt_or_gt with hl | hl
  · have : NeZero N := ⟨by omega⟩
    let g : Profile N := fun x => ‖x‖^(-q)
    have hi : IntegrableOn g (ball 0 1) := by
      apply (integrable_indicator_iff measurableSet_ball).mp
      have hk := criticalNearKernel_integrable hn (sub_pos.mpr hl) (sub_lt_self _ hq)
      unfold criticalNearKernel at hk
      rw [show (N:ℝ) - q - N = -q by ring] at hk
      exact hk
    refine ⟨max 1 (∫ x in ball 0 1, g x), lt_max_of_lt_left zero_lt_one, ?_⟩
    intro B f R hb _ hp hu hR
    have hr := zero_lt_one.trans_le hR
    have hs := Measure.quasiMeasurePreserving_smul (volume : Measure (Space N)) hr.ne'
    have hu' : ∀ᵐ x, f (R • x) ≤ (B * R^(-q)) * g x := by
      filter_upwards [hs.ae hu, volume.ae_ne (0 : Space N)] with x h hx
      change f (R • x) ≤ B ∧ _ at h
      unfold g
      rw [mul_assoc, ← Real.mul_rpow hr.le (norm_nonneg _),
        show R * ‖x‖ = ‖R • x‖ by rw [norm_smul, Real.norm_of_nonneg hr.le]]
      by_cases ht : 1 ≤ ‖R • x‖
      · exact h.2 ht
      exact h.1.trans (le_mul_of_one_le_right hb
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
          (norm_pos_iff.mpr (smul_ne_zero hr.ne' hx)) (le_of_not_ge ht) (neg_nonpos.mpr hq.le)))
    have h := integral_mono_of_nonneg (ae_restrict_of_ae (hs.ae hp))
      (hi.const_mul (B * R^(-q))) (ae_restrict_of_ae hu')
    rw [integral_const_mul] at h
    rw [min_eq_left hl.le]
    exact h.trans ((mul_le_mul_of_nonneg_left (le_max_right 1 _) (by positivity)).trans_eq (by ring))
  · let g : Profile N := fun x => (1 + ‖x‖)^(-q)
    have hi : Integrable g volume := integrable_one_add_norm
      (by simpa only [Space, finrank_euclideanSpace_fin] using hl)
    refine ⟨max 1 (2^q * ∫ x, g x), lt_max_of_lt_left zero_lt_one, ?_⟩
    intro B f R hb hm hp hu hR
    have hr := zero_lt_one.trans_le hR
    have hu' : ∀ᵐ x, f x ≤ (B * 2^q) * g x := by
      filter_upwards [hu] with x h
      unfold g
      rw [mul_assoc, Real.rpow_neg (by positivity : 0 ≤ 1+‖x‖), ← div_eq_mul_inv,
        ← Real.div_rpow (by norm_num) (by positivity)]
      by_cases ht : 1 ≤ ‖x‖
      · apply (h.2 ht).trans
        apply mul_le_mul_of_nonneg_left _ hb
        rw [Real.rpow_neg (norm_nonneg x), ← Real.inv_rpow (norm_nonneg x)]
        apply Real.rpow_le_rpow (by positivity) _ hq.le
        rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by positivity)]
        linarith
      exact h.1.trans (le_mul_of_one_le_right hb
        (Real.one_le_rpow ((le_div_iff₀ (by positivity)).mpr (by linarith)) hq.le))
    have hf := (hi.const_mul (B * 2^q)).mono' hm (by
      filter_upwards [hp, hu'] with x h h'
      rwa [Real.norm_of_nonneg h])
    have h := (setIntegral_le_integral (s := ball 0 R) hf hp).trans
      (integral_mono_ae hf (hi.const_mul (B * 2^q)) hu')
    rw [integral_const_mul] at h
    rw [coreScale f hr, min_eq_right hl.le]
    calc
      _ ≤ R^(-(N:ℝ)) * (B * (2^q * ∫ x, g x)) :=
        mul_le_mul_of_nonneg_left (by rwa [← mul_assoc]) (by positivity)
      _ ≤ _ := by
        rw [mul_comm, mul_comm B]
        gcongr
        exact le_max_right _ _

end TF55
end UnitConjecturesTfcTf055CoreBound

-- Conjectures.Tfc.Tf055.Shell
section UnitConjecturesTfcTf055Shell
noncomputable section
open MeasureTheory TfcTf000 AlphaZero CriticalProfile Set
namespace TF55

variable {N : ℕ} {m : ℝ}

def shell (x : Space N) : ℝ := max 0 (1 - |2*‖x‖ - 3|)

theorem shellBound (x : Space N) : 0 ≤ shell x ∧ shell x ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ (abs_nonneg _))⟩

theorem shellPos (x : Space N) : 0 < shell x ↔ 1 < ‖x‖ ∧ ‖x‖ < 2 := by
  simp only [shell,lt_max_iff,lt_self_iff_false,false_or,sub_pos,abs_lt]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

theorem shellLip (N : ℕ) : LipschitzWith 2 (shell (N:=N)) := by
  have h : LipschitzWith 2 (fun x : Space N => 1 - |2*‖x‖ - 3|) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,dist_eq_norm,NNReal.coe_ofNat,sub_sub_sub_cancel_left]
    apply (abs_abs_sub_abs_le _ _).trans
    rw [sub_sub_sub_cancel_right,←mul_sub,abs_mul,abs_of_pos two_pos]
    exact mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le y x).trans_eq
      (norm_sub_rev _ _)) two_pos.le
  unfold shell
  simpa only [zero_le,max_eq_right] using (LipschitzWith.const (0:ℝ)).max h

theorem shellCompact (N : ℕ) : HasCompactSupport (shell (N:=N)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space N) 2)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact ((shellPos x).mp ((shellBound x).1.lt_of_ne (Ne.symm hx))).2.le

theorem shellInt (hn : 2 ≤ N) : 0 < ∫ x : Space N, shell x := by
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨x,hx⟩ := exists_norm_eq (Space N) (by norm_num : (0:ℝ) ≤ 3/2)
  exact (shellLip N).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (shellCompact N) (fun y => (shellBound y).1) ((shellPos x).mpr (by rw [hx]; norm_num)).ne'

private theorem shellError (z : Space N) :
    translationError shell z ≤ (4 * ∫ x : Space N, shell x) * ‖z‖ := by
  have hi : Integrable (shell (N:=N)) volume :=
    (shellLip N).continuous.integrable_of_hasCompactSupport (shellCompact N)
  calc
    _ ≤ ∫ x, 2*‖z‖*(shell x + shell (x-z)) := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
        ((hi.add (hi.comp_sub_right z)).const_mul _)
      filter_upwards with x
      change |shell x - shell (x-z)|^2 ≤ 2*‖z‖*(shell x + shell (x-z))
      have h := (shellLip N).dist_le_mul x (x-z)
      rw [Real.dist_eq,NNReal.coe_ofNat,dist_eq_norm,sub_sub_cancel] at h
      rw [sq]
      exact mul_le_mul h (abs_le.mpr (by constructor <;>
        linarith [(shellBound x).1,(shellBound (x-z)).1])) (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [integral_const_mul,integral_add hi (hi.comp_sub_right z),
        integral_sub_right_eq_self shell z]
      ring

-- The one-power cancellation in Tf039.AlphaZeroCriticalBallLayer,
-- now obtained from the Lipschitz estimate for an annular test.
theorem shellDomain (hn : 2 ≤ N) (_hm : 1 < m) (_hu : m < 2) :
    Dot042.Domain m (shell (N:=N)) := by
  let _ : NeZero N := ⟨by omega⟩
  have h2 : MemLp (shell (N:=N)) 2 volume :=
    (shellLip N).continuous.memLp_of_hasCompactSupport (shellCompact N)
  refine ⟨(shellLip N).continuous.memLp_of_hasCompactSupport (μ:=volume) (shellCompact N),h2,?_⟩
  have hk : Measurable (criticalNearKernel N 0) :=
    (measurable_norm.pow_const _).indicator measurableSet_ball
  have hi : IntegrableOn (nearIntegrand shell) (Metric.ball (0 : Space N) 1) volume := by
    refine integrableOn_ball_of_norm_le_rpow (C:=4 * ∫ x : Space N, shell x) (α:=(N:ℝ)-1)
      (by rw [finrank_euclideanSpace_fin]; omega)
      (by rw [finrank_euclideanSpace_fin]; linarith) ?_
      (hk.mul (continuous_translationError h2).measurable).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae ((volume : Measure (Space N)).ae_ne 0)] with z hz hz'
    have hk' := Real.rpow_nonneg (norm_nonneg z) (0-(N:ℝ))
    rw [nearIntegrand,criticalNearKernel,indicator_of_mem hz,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hk' (show 0 ≤ translationError shell z from massL2_nonneg _))]
    apply (mul_le_mul_of_nonneg_left (shellError z) hk').trans_eq
    rw [mul_left_comm,←Real.rpow_add_one (norm_pos_iff.mpr hz').ne',
      show (0:ℝ)-N+1 = -((N:ℝ)-1) by ring]
  have he : (Metric.ball (0 : Space N) 1).indicator (nearIntegrand shell) = nearIntegrand shell := by
    funext z
    by_cases hz : z ∈ Metric.ball (0 : Space N) 1
    · exact indicator_of_mem hz _
    · simp only [indicator_of_notMem hz,nearIntegrand,criticalNearKernel,zero_mul]
  have h := hi.integrable_indicator measurableSet_ball
  rw [he] at h
  exact h

end TF55
end
end UnitConjecturesTfcTf055Shell

-- Conjectures.Tfc.Tf055.KernelAux
section UnitConjecturesTfcTf055KernelAux
-- Polarization of the physical-space critical form from Tf039.AlphaZeroCriticalIdentity.
noncomputable section
open MeasureTheory TfcTf000 AlphaZero CriticalProfile Filter Set
namespace TF55
variable {N : ℕ} {m : ℝ} {f h : Profile N}

def farPair (f h : Profile N) (z : Space N) :=
  criticalFarKernel N 0 z * ∫ x, f (x+z)*h x

def nearPair (f h : Profile N) (z : Space N) :=
  criticalNearKernel N 0 z * ∫ x, (f (x+z)-f x)*(h (x+z)-h x)

theorem farPair_prod_int (hn : 2 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : Dot042.Domain m f) (hh : Dot042.Domain m h) : Integrable (fun y : Space N × Space N => criticalFarKernel N 0 y.2 * (f (y.1+y.2)*h y.1)) (volume.prod volume) := by
  have hN : 1 ≤ N := by omega
  let p := 2/m
  have hm' := zero_lt_one.trans hm
  have hp : 1 < p := (one_lt_div hm').mpr hu
  let a := alphaZeroWindow N p
  have ha : 0 < a := alphaZeroWindow_pos hN hp
  have hpar := zeroParameters_isAdmissible hN hp le_rfl ha le_rfl
  have hu' : a < (N : ℝ) := alphaZeroWindow_lt_N hN hp
  have eq : m = 2/p := by unfold p; field_simp
  rw [eq] at hf hh
  have hi := (hh.pair_int hf ha hu' hpar).const_mul ((rieszConstant N a)⁻¹)
  let μ := (volume : Measure (Space N))
  have hmp := measurePreserving_prod_add μ μ
  let F := fun y : Space N × Space N => criticalFarKernel N 0 y.2 * (f (y.1+y.2)*h y.1)
  have hmeas : AEMeasurable F (μ.prod μ) :=
    ((criticalFarKernel_measurable N 0).comp measurable_snd).aemeasurable.mul
      (((hf.l2.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).comp_quasiMeasurePreserving
        hmp.quasiMeasurePreserving).mul
        (hh.l2.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst))
  have hfi : Integrable F (μ.prod μ) := by
    apply (hmp.integrable_comp_of_integrable hi).mono hmeas.aestronglyMeasurable
    filter_upwards with y
    simp only [F,Function.comp_apply,pairIntegrand,Real.norm_eq_abs,abs_mul,
      sub_add_eq_sub_sub,sub_self,zero_sub,rieszKernel_eq_norm_rpow hu',norm_neg]
    have hk := criticalTailKernel_le_fixed (R:=1) ha.le y.2
    rw [criticalTailKernel_one,criticalTailKernel_one] at hk
    have hk' : |criticalFarKernel N 0 y.2| ≤ ‖y.2‖^(a-(N:ℝ)) := by
      apply hk.trans
      unfold criticalFarKernel
      exact Set.indicator_le_self' (fun _ _ => by positivity) _
    have hc := rieszConstant_pos ha hu'
    rw [abs_inv,abs_of_pos hc,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact (mul_le_mul_of_nonneg_right hk' (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq
      (by field_simp)
  exact hfi

theorem farPair_int (hn : 2 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : Dot042.Domain m f) (hh : Dot042.Domain m h) : Integrable (farPair f h) volume := by
  have hfi := farPair_prod_int hn hm hu hf hh
  apply hfi.integral_prod_right.congr
  exact .of_forall fun z => by simp only [farPair,integral_const_mul]

end TF55
end
end UnitConjecturesTfcTf055KernelAux

-- Conjectures.Tfc.Tf055.ScalePair
section UnitConjecturesTfcTf055ScalePair
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Topology
open Dot042 (Domain mixed dot mixedSlope mixed_limit)
namespace TF55

variable {N : ℕ} {m R : ℝ} {f h : Profile N}

theorem domainScale (hf : Domain m f) (hR : 0 < R) :
    Domain m (fun x => f (R • x)) := by
  have hv := Tf042Selection.Height041.near_scale_general (c := 1) (inv_pos.mpr hR) hf.near hf.l2
  have hd : Domain m (dilate R⁻¹ f) :=
    ⟨memLp_dilate hf.lm (inv_pos.mpr hR), memLp_dilate hf.l2 (inv_pos.mpr hR),
      by rw [show P2Mass.amplitude 1 (dilate R⁻¹ f) = dilate R⁻¹ f by ext; simp [P2Mass.amplitude]] at hv; exact hv⟩
  rw [show dilate R⁻¹ f = fun x => f (R • x) by ext; simp [dilate]] at hd
  exact hd

theorem dotScale (f h : Profile N) (hR : 0 < R) :
    dot (fun x => f (R • x)) (fun x => h (R • x)) = R ^ (-(N : ℝ)) * dot f h := by
  simpa [dot, Real.rpow_neg hR.le, smul_eq_mul] using
    (Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Space N))
      (fun x => f x * h x) (inv_pos.mpr hR).le)

private theorem pairScale (f h : Profile N) (hR : 0 < R) (α : ℝ) :
    pairEnergy (rieszKernel N α) (fun x => f (R • x)) (fun x => h (R • x)) =
    R ^ (-(N : ℝ)) * (R⁻¹ ^ α * pairEnergy (rieszKernel N α) f h) := by
  let F := pairIntegrand (rieszKernel N α) f h
  have e : pairIntegrand (rieszKernel N α) (fun x => f (R • x)) (fun x => h (R • x)) =
      fun z => R⁻¹ ^ (α - (N:ℝ)) * F (R • z) := by
    funext z
    change f (R • z.1) * rieszKernel N α (z.1-z.2) * h (R • z.2) =
      R⁻¹ ^ (α - (N:ℝ)) *
        (f (R • z.1) * rieszKernel N α (R • z.1-R • z.2) * h (R • z.2))
    have hi := rieszKernel_smul α (inv_pos.mpr hR) (R • (z.1-z.2))
    rw [inv_smul_smul₀ hR.ne'] at hi
    rw [← smul_sub, hi]
    ring
  have hi := Measure.integral_comp_inv_smul_of_nonneg
    ((volume : Measure (Space N)).prod (volume : Measure (Space N))) F (inv_pos.mpr hR).le
  simp only [inv_inv, smul_eq_mul, Module.finrank_prod, Space, finrank_euclideanSpace,
    Fintype.card_fin] at hi
  unfold pairEnergy
  rw [e,integral_const_mul]
  change _ * (∫ z, F (R • z) ∂volume.prod volume) = _ * (_ * (∫ z, F z ∂volume.prod volume))
  rw [hi, pow_add, Real.rpow_sub (inv_pos.mpr hR), Real.rpow_natCast, Real.rpow_neg hR.le,
    Real.rpow_natCast, inv_pow]
  field_simp

theorem mixedScale (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2)
    (hf : Domain m f) (hh : Domain m h) (hR : 0 < R) :
    mixed (fun x => f (R • x)) (fun x => h (R • x)) =
      R ^ (-(N : ℝ)) * (mixed f h - Real.log R * dot f h) := by
  have hd : HasDerivAt (fun α : ℝ => R⁻¹ ^ α) (-Real.log R) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_rpow (inv_pos.mpr hR)
  have hd' : Tendsto (fun α : ℝ => (R⁻¹ ^ α - 1)/α) (𝓝[>] 0) (𝓝 (-Real.log R)) := by
    simpa only [zero_add, Real.rpow_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
      using hd.tendsto_slope_zero_right
  have ht : Tendsto (fun α : ℝ => R⁻¹ ^ α) (𝓝[>] 0) (𝓝 1) := by
    simpa using hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have he := ((ht.mul (mixed_limit hn hm hu hf hh)).add (hd'.mul_const (dot f h))).const_mul
    (R ^ (-(N:ℝ)))
  rw [one_mul, neg_mul, ← sub_eq_add_neg] at he
  apply tendsto_nhds_unique (mixed_limit hn hm hu (domainScale hf hR) (domainScale hh hR))
  apply he.congr
  intro α
  simp only [mixedSlope, pairScale f h hR, dotScale f h hR]
  ring

end TF55
end UnitConjecturesTfcTf055ScalePair

-- Conjectures.Tfc.Tf055.Kernel
section UnitConjecturesTfcTf055Kernel
noncomputable section
open MeasureTheory TfcTf000 AlphaZero CriticalProfile Filter Set
namespace TF55
variable {N : ℕ} {m : ℝ} {f h : Profile N}

private theorem mass_add (hf : MemLp f 2 volume) (hh : MemLp h 2 volume) :
    massL2 (f+h) = massL2 f + massL2 h + 2 * Dot042.dot f h := by
  have hi : Integrable (fun x => f x ^ 2 + h x ^ 2) volume :=
    hf.integrable_sq.add hh.integrable_sq
  have hj : Integrable (fun x => f x * h x) volume := hf.integrable_mul hh
  simp only [massL2,lebesgue,sq_abs,Dot042.dot,Pi.add_apply]
  rw [← integral_add hf.integrable_sq hh.integrable_sq,← integral_const_mul,
    ← integral_add hi (hj.const_mul _)]
  apply integral_congr_ae
  exact .of_forall fun x => by dsimp; ring

private theorem near_eq (hf : Dot042.Domain m f) (hh : Dot042.Domain m h) (z : Space N) :
    nearIntegrand (f+h) (-z) = nearIntegrand f (-z) + nearIntegrand h (-z) + 2*nearPair f h z := by
  have he : (f+h-TfcTf000.translate (-z) (f+h)) = (f-TfcTf000.translate (-z) f)+(h-TfcTf000.translate (-z) h) := by
    ext x
    simp only [TfcTf000.translate,Pi.add_apply,Pi.sub_apply]
    ring
  have hk : criticalNearKernel N 0 (-z) = criticalNearKernel N 0 z := by
    simp [criticalNearKernel,Set.indicator,Metric.mem_ball]
  unfold nearIntegrand translationError
  rw [he,mass_add (hf.l2.sub (memLp_translate hf.l2 _)) (hh.l2.sub (memLp_translate hh.l2 _)),hk]
  have hd : Dot042.dot (f-TfcTf000.translate (-z) f) (h-TfcTf000.translate (-z) h) =
      ∫ x,(f (x+z)-f x)*(h (x+z)-h x) := by
    apply integral_congr_ae
    exact .of_forall fun x => by simp only [Pi.sub_apply,TfcTf000.translate,sub_neg_eq_add]; ring
  rw [hd,nearPair]
  ring

theorem nearPair_int (hf : Dot042.Domain m f) (hh : Dot042.Domain m h) :
    Integrable (nearPair f h) volume := by
  have hi (g : Profile N) (hg : Dot042.Domain m g) : Integrable (nearIntegrand g) volume := hg.near
  apply (((hi _ (hf.add hh)).comp_neg.sub ((hi _ hf).comp_neg.add (hi _ hh).comp_neg)).div_const 2).congr
  exact .of_forall fun z => by simp only [Pi.sub_apply,Pi.add_apply,near_eq hf hh]; ring

private theorem near_add (hf : Dot042.Domain m f) (hh : Dot042.Domain m h) :
    nearTranslationIntegral 0 (f+h) = nearTranslationIntegral 0 f + nearTranslationIntegral 0 h +
      2 * ∫ z,nearPair f h z := by
  have hi (g : Profile N) (hg : Dot042.Domain m g) : Integrable (nearIntegrand g) volume := hg.near
  change (∫ z,nearIntegrand (f+h) z) = (∫ z,nearIntegrand f z) + (∫ z,nearIntegrand h z) + _
  rw [← integral_neg_eq_self (nearIntegrand (f+h)) volume]
  simp_rw [near_eq hf hh]
  have haj : Integrable (fun z => nearIntegrand f (-z)+nearIntegrand h (-z)) volume :=
    (hi _ hf).comp_neg.add (hi _ hh).comp_neg
  rw [integral_add haj ((nearPair_int hf hh).const_mul 2),
    integral_add (hi _ hf).comp_neg (hi _ hh).comp_neg,integral_const_mul,
    integral_neg_eq_self,integral_neg_eq_self]

private theorem far_eq (f h : Profile N) (z : Space N) :
    farPair f h z = criticalFarKernel N 0 z * ∫ x, f x*h (x-z) := by
  rw [farPair,← integral_add_right_eq_self (fun x => f x*h (x-z)) z]
  simp only [add_sub_cancel_right]

private theorem far_add (hn : 2 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : Dot042.Domain m f) (hh : Dot042.Domain m h) :
    farCorrelationIntegral 0 (f+h) = farCorrelationIntegral 0 f + farCorrelationIntegral 0 h +
      2 * ∫ z,farPair f h z := by
  have he (g : Profile N) : farCorrelationIntegral 0 g = ∫ z, farPair g g z := by
    simp only [far_eq,farCorrelationIntegral,correlation,lebesgue]
  have h1 (z : Space N) : farPair (f+h) (f+h) z =
      farPair f f z + farPair h h z + (farPair f h z + farPair h f z) := by
    have h2 (a b : Profile N) (ha : Dot042.Domain m a) (hb : Dot042.Domain m b) :
        Integrable (fun x => a x*b (x-z)) volume := ha.l2.integrable_mul (memLp_translate hb.l2 z)
    simp only [far_eq,←mul_add]
    rw [←integral_add (h2 _ _ hf hf) (h2 _ _ hh hh),←integral_add (h2 _ _ hf hh) (h2 _ _ hh hf)]
    rw [←integral_add (f:=fun x => f x*f (x-z)+h x*h (x-z))
      (g:=fun x => f x*h (x-z)+h x*f (x-z))
      ((h2 _ _ hf hf).add (h2 _ _ hh hh)) ((h2 _ _ hf hh).add (h2 _ _ hh hf))]
    congr 1
    apply integral_congr_ae
    exact .of_forall fun x => by simp only [Pi.add_apply]; ring
  have hs : (∫ z,farPair h f z) = ∫ z,farPair f h z := by
    rw [← integral_neg_eq_self (farPair h f) volume]
    apply integral_congr_ae
    filter_upwards with z
    rw [far_eq f h,farPair]
    simp only [← sub_eq_add_neg,show criticalFarKernel N 0 (-z) = criticalFarKernel N 0 z by
      simp [criticalFarKernel,Set.indicator,Metric.mem_ball]]
    congr 1
    apply integral_congr_ae
    exact .of_forall fun x => mul_comm _ _
  have hD : Integrable (fun z => farPair f f z + farPair h h z) volume :=
    (farPair_int hn hm hu hf hf).add (farPair_int hn hm hu hh hh)
  have hE : Integrable (fun z => farPair f h z + farPair h f z) volume :=
    (farPair_int hn hm hu hf hh).add (farPair_int hn hm hu hh hf)
  rw [he,he,he]
  simp_rw [h1]
  rw [integral_add hD hE,integral_add (farPair_int hn hm hu hf hf) (farPair_int hn hm hu hh hh),
    integral_add (farPair_int hn hm hu hf hh) (farPair_int hn hm hu hh hf),hs,two_mul]

theorem kernel (hn : 2 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : Dot042.Domain m f) (hh : Dot042.Domain m h) :
    Dot042.mixed f h = firstCoefficient N * Dot042.dot f h + (sphereCoefficient N)⁻¹ *
      ((∫ z,farPair f h z) - (1/2)*(∫ z,nearPair f h z)) := by
  unfold Dot042.mixed criticalForm
  rw [mass_add hf.l2 hh.l2,near_add hf hh,far_add hn hm hu hf hh]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
end TF55
end
end UnitConjecturesTfcTf055Kernel
