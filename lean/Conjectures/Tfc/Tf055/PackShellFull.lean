import Conjectures.Tfc.Tf051.Variational
import Conjectures.Tfc.Tf055.PackKernel

-- Conjectures.Tfc.Tf055.ShellFar
section UnitConjecturesTfcTf055ShellFar
open MeasureTheory Filter Topology Set TfcTf000
namespace TF55

theorem shellFar {N : ℕ} {h : Space N → ℝ} (hi : Integrable h volume)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ R : ℝ in atTop, ∀ x : Space N, 1 ≤ ‖x‖ → ‖x‖ ≤ 2 →
      |(∫ y in Metric.ball (0:Space N) (R/2), (R^N / ‖R • x - y‖^N)*h y) -
        (∫ y, h y)/‖x‖^N| ≤ ε := by
  by_contra fail
  rw [not_eventually, frequently_atTop] at fail
  push Not at fail
  choose R hR x hx ux ex using fun n : ℕ => fail (n:ℝ)
  obtain ⟨a,_,σ,hσ,tx⟩ := (isCompact_closedBall (0:Space N) 2).tendsto_subseq
    (x:=x) (fun i=>by simpa using ux i)
  have tr := (tendsto_atTop_mono hR tendsto_natCast_atTop_atTop).comp hσ.tendsto_atTop
  have ha : 1 ≤ ‖a‖ := ge_of_tendsto tx.norm (.of_forall fun i => hx (σ i))
  have ha' : ‖a‖^N ≠ 0 := by positivity
  let f (i : ℕ) := (Metric.ball (0:Space N) (R (σ i)/2)).indicator
    (fun y => (R (σ i)^N / ‖R (σ i) • x (σ i) - y‖^N)*h y)
  have tf : Tendsto (fun i => ∫ y, f i y) atTop (𝓝 (∫ y, h y/‖a‖^N)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => (2:ℝ)^N * ‖h y‖) _ _
      (hi.norm.const_mul _)
    · refine .of_forall fun y => ?_
      have tv : Tendsto (fun i => (R (σ i))⁻¹ • y) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp tr).smul (tendsto_const_nhds (x:=y))
      have td : Tendsto (fun i => ‖x (σ i) - (R (σ i))⁻¹ • y‖^N) atTop (𝓝 (‖a‖^N)) := by
        simpa only [sub_zero,Function.comp_apply] using (tx.sub tv).norm.pow N
      apply ((tendsto_const_nhds (x:=h y)).div td ha').congr'
      filter_upwards [tr.eventually (eventually_gt_atTop (2*‖y‖))] with i hr
      change 2*‖y‖ < R (σ i) at hr
      have rp : 0 < R (σ i) := by linarith [norm_nonneg y]
      have hy : y ∈ Metric.ball (0:Space N) (R (σ i)/2) := by
        rw [Metric.mem_ball,dist_zero_right]; linarith
      unfold f
      rw [indicator_of_mem hy,show R (σ i) • x (σ i)-y =
         R (σ i) • (x (σ i)-(R (σ i))⁻¹ • y) by rw [smul_sub,smul_inv_smul₀ rp.ne'],
         norm_smul,Real.norm_of_nonneg rp.le,mul_pow,div_mul_eq_div_div,
         div_self (pow_ne_zero N rp.ne')]
      simp only [Pi.div_apply]; ring
    · refine .of_forall fun i => ?_
      exact (AEStronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop)) hi.aestronglyMeasurable).indicator
        measurableSet_ball
    · filter_upwards [tr.eventually (eventually_gt_atTop 0)] with i hr
      change 0 < R (σ i) at hr
      refine .of_forall fun y => ?_
      unfold f
      by_cases hy : y ∈ Metric.ball (0:Space N) (R (σ i)/2)
      · rw [indicator_of_mem hy,norm_mul,Real.norm_of_nonneg (by positivity)]
        gcongr
        rw [Metric.mem_ball,dist_zero_right] at hy
        have le := norm_sub_norm_le (R (σ i) • x (σ i)) y
        rw [norm_smul,Real.norm_of_nonneg hr.le] at le
        have lt := mul_le_mul_of_nonneg_left (hx (σ i)) hr.le
        rw [← div_pow]
        apply pow_le_pow_left₀ (by positivity)
        exact (div_le_iff₀ (by linarith)).mpr (by linarith)
      rw [indicator_of_notMem hy,norm_zero]
      positivity
  rw [integral_div] at tf
  have tc := (tf.sub ((tendsto_const_nhds (x:=∫ y, h y)).div (tx.norm.pow N) ha')).abs
  rw [sub_self,abs_zero] at tc
  obtain ⟨i,hh⟩ := (tc.eventually (gt_mem_nhds he)).exists
  change |(∫ y, f i y) - (∫ y, h y)/‖x (σ i)‖^N| < ε at hh
  unfold f at hh
  rw [integral_indicator measurableSet_ball] at hh
  exact (ex (σ i)).not_ge hh.le

end TF55
end UnitConjecturesTfcTf055ShellFar

-- Conjectures.Tfc.Tf055.ShellFull
section UnitConjecturesTfcTf055ShellFull
open MeasureTheory Filter Topology Set TfcTf000
namespace TF55
noncomputable section
variable {N : ℕ}

private def ker (z : Space N) : ℝ := (Metric.ball (0:Space N) 1).indicator
  (fun y => ‖y‖ / ‖y‖^N) z

private lemma ker0 (z : Space N) : 0 ≤ ker z :=
  indicator_nonneg (fun y _ => by positivity) z

private lemma kerInt (hn : 2 ≤ N) : Integrable (ker (N:=N)) volume := by
  apply IntegrableOn.integrable_indicator _ measurableSet_ball
  apply integrableOn_ball_of_norm_le_rpow (C:=1) (α:=(N:ℝ)-1)
    (by rw [finrank_euclideanSpace_fin]; omega) (by rw [finrank_euclideanSpace_fin]; linarith)
    _ (Measurable.aestronglyMeasurable (by fun_prop))
  let _ : NeZero N := ⟨by omega⟩
  filter_upwards [ae_restrict_of_ae ((volume : Measure (Space N)).ae_ne 0)] with z hz
  rw [Real.norm_of_nonneg (by positivity),neg_sub,Real.rpow_sub (norm_pos_iff.mpr hz),
    Real.rpow_one,Real.rpow_natCast,one_mul]

private lemma topBound (x y : Space N) {a b : ℝ} (h : |a| ≤ b) :
    |(1/‖x-y‖^N)*(shell x-shell y)*a| ≤ 2*b*ker (x-y) + |a| := by
  have bd := (abs_nonneg _).trans h
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/‖x-y‖^N)]
  by_cases hy : x-y ∈ Metric.ball (0:Space N) 1
  · have hl := (shellLip N).dist_le_mul x y
    rw [Real.dist_eq,dist_eq_norm,NNReal.coe_ofNat] at hl
    refine le_add_of_le_of_nonneg ?_ (abs_nonneg _)
    unfold ker
    rw [indicator_of_mem hy]
    calc
      _ ≤ 1/‖x-y‖^N * (2*‖x-y‖)*b := by gcongr
      _ = _ := by ring
  rw [Metric.mem_ball,dist_zero_right,not_lt] at hy
  have hl : |shell x-shell y| ≤ 1 := abs_le.mpr (by
    constructor <;> linarith [(shellBound x).1,(shellBound x).2,(shellBound y).1,(shellBound y).2])
  have hr : 1/‖x-y‖^N ≤ 1 := div_le_self zero_le_one (one_le_pow₀ hy)
  apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (ker0 _))
  exact mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left (abs_nonneg _) hr).trans hl)

private lemma tailInt {h : Space N → ℝ} (hi : Integrable h volume) :
    Tendsto (fun R : ℝ => ∫ y, (Metric.ball (0:Space N) (R/2))ᶜ.indicator (fun z => |h z|) y)
      atTop (𝓝 0) := by
  rw [← integral_zero (α:=Space N) (μ:=volume) (G:=ℝ)]
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ hi.abs
  · refine .of_forall fun y => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (2*‖y‖)] with R hR
    exact (indicator_of_notMem (by simp; linarith : y ∉ (Metric.ball (0:Space N) (R/2))ᶜ) _).symm
  · exact .of_forall fun _ => hi.abs.aestronglyMeasurable.indicator measurableSet_ball.compl
  · exact .of_forall fun R => .of_forall fun y => by
      simp only [Real.norm_eq_abs,indicator]; split <;> simp

theorem shellFull (hn : 2 ≤ N) {h : Space N → ℝ} (hi : Integrable h volume)
    {q C : ℝ} (hq : (N:ℝ)<q) (hc : 0<C)
    (hb : ∀ᵐ y ∂volume, |h y| ≤ C * (1 + ‖y‖)^(-q)) {ε:ℝ} (he:0<ε) :
    ∀ᶠ R : ℝ in atTop, ∀ x:Space N, 1≤‖x‖ → ‖x‖≤2 →
    |(∫ y, (R^N/‖R • x-y‖^N)*(shell x-shell (R⁻¹ • y))*h y) -
      shell x*((∫ y,h y)/‖x‖^N)| ≤ ε := by
  have qp : 0 < q := lt_of_le_of_lt (Nat.cast_nonneg _) hq
  let L := ∫ z : Space N, ker z
  have tl : Tendsto (fun R : ℝ => 2 * (C*(R/2)^(-q)) * (R^N * L)) atTop (𝓝 0) := by
    have tt := (tendsto_rpow_neg_atTop (sub_pos.mpr hq)).mul_const (2*C / 2^(-q)*L)
    rw [zero_mul] at tt
    apply tt.congr'
    filter_upwards [eventually_gt_atTop 0] with R r
    rw [Real.div_rpow r.le two_pos.le,neg_sub,Real.rpow_sub r,Real.rpow_natCast,Real.rpow_neg r.le]
    ring
  filter_upwards [eventually_gt_atTop 0,shellFar hi (show 0 < ε/3 by positivity),
    tl.eventually (gt_mem_nhds (show 0 < ε/3 by positivity)),
    (tailInt hi).eventually (gt_mem_nhds (show 0 < ε/3 by positivity))] with R r hfar hsmall htail
  intro x hx ux
  let B := Metric.ball (0:Space N) (R/2)
  let G := fun y : Space N => (R^N/‖R • x-y‖^N)*(shell x-shell (R⁻¹ • y))*h y
  let F := fun y : Space N => ker (x - R⁻¹ • y)
  have fi : Integrable F volume := ((kerInt hn).comp_sub_left x).comp_smul (inv_ne_zero r.ne')
  have fe : (∫ y, F y) = R^N * L := by
    unfold F
    rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun z => ker (x-z)) r.le,
      integral_sub_left_eq_self,finrank_euclideanSpace_fin,smul_eq_mul]
  have point (y : Space N) (b : ℝ) (hy : |h y| ≤ b) : |G y| ≤ 2*b*F y+|h y| := by
    unfold G F
    rw [show R • x-y=R • (x-R⁻¹ • y) by rw [smul_sub,smul_inv_smul₀ r.ne'],
      norm_smul,Real.norm_of_nonneg r.le,mul_pow,div_mul_eq_div_div,div_self (pow_ne_zero N r.ne')]
    exact topBound x _ hy
  have gi : Integrable G volume := by
    have cs : Continuous (shell (N:=N)) := (shellLip N).continuous
    have meas : Measurable (fun y : Space N => (R^N/‖R • x-y‖^N)*(shell x-shell (R⁻¹ • y))) := by
      have m₁ : Measurable (fun y : Space N => R^N/‖R • x-y‖^N) := by fun_prop
      have m₂ : Continuous (fun y : Space N => R⁻¹ • y) := by fun_prop
      exact m₁.mul (continuous_const.sub (cs.comp m₂)).measurable
    refine ((fi.const_mul (2*C)).add hi.abs).mono'
      (meas.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
    filter_upwards [hb] with y hy
    rw [Real.norm_eq_abs]
    exact point y C (hy.trans (mul_le_of_le_one_right hc.le
      (Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith))))
  have cpart : |∫ y in Bᶜ, G y| ≤ ε/3 + ε/3 := by
    let b := C*(R/2)^(-q)
    have it := hi.abs.indicator (show MeasurableSet Bᶜ from measurableSet_ball.compl)
    have rhs := (fi.const_mul (2*b)).add it
    rw [←integral_indicator (show MeasurableSet Bᶜ from measurableSet_ball.compl)]
    apply abs_integral_le_integral_abs.trans
    refine (integral_mono_ae (gi.indicator measurableSet_ball.compl).abs rhs ?_).trans ?_
    · filter_upwards [hb] with y hy
      rw [Pi.add_apply]
      by_cases mem : y ∈ Bᶜ
      · rw [indicator_of_mem mem,indicator_of_mem mem]
        apply point
        unfold B at mem
        rw [mem_compl_iff,Metric.mem_ball,dist_zero_right,not_lt] at mem
        exact hy.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
          (by positivity) (by linarith) (by linarith)) hc.le)
      rw [indicator_of_notMem mem,indicator_of_notMem mem,abs_zero,add_zero]
      exact mul_nonneg (by unfold b; positivity) (ker0 _)
    · simp only [Pi.add_apply]
      rw [integral_add (fi.const_mul _) it,integral_const_mul,fe]
      exact add_le_add (le_of_lt hsmall) (le_of_lt htail)
  have fpart : (∫ y in B, G y) =
      shell x * (∫ y in B, (R^N / ‖R • x - y‖^N)*h y) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    rw [Metric.mem_ball,dist_zero_right] at hy
    have eq : shell (R⁻¹ • y) = 0 := by
      apply le_antisymm _ (shellBound _).1
      by_contra! ht
      have hz := ((shellPos _).mp ht).1
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr r.le),inv_mul_eq_div,lt_div_iff₀ r] at hz
      linarith
    unfold G
    rw [eq]
    ring
  have hh := mul_le_of_le_one_left (abs_nonneg _) (shellBound x).2
    |>.trans (hfar x hx ux)
  rw [←abs_of_nonneg (shellBound x).1,←abs_mul,mul_sub] at hh
  change |(∫ y, G y) - _| ≤ ε
  rw [←integral_add_compl (show MeasurableSet B from measurableSet_ball) gi,fpart]
  rw [abs_le] at cpart hh ⊢
  unfold B at *
  constructor <;> linarith

end
end TF55
end UnitConjecturesTfcTf055ShellFull

-- Conjectures.Tfc.Tf055.Commute
section UnitConjecturesTfcTf055Commute
open MeasureTheory TfcTf000 AlphaZero CriticalProfile Filter Set
open scoped NNReal
noncomputable section
namespace TF55
variable {N : ℕ} {m : ℝ} {χ h : Profile N} {L : ℝ≥0}

private def defect (χ h : Profile N) (p : Space N × Space N) :=
  h (p.1+p.2) * (χ p.1^2 * h p.1) - (χ (p.1+p.2)*h (p.1+p.2))*(χ p.1*h p.1)

private def small (χ h : Profile N) (p : Space N × Space N) :=
  criticalNearKernel N 0 p.2 * defect χ h p

private lemma smallInt (hn : 2 ≤ N) (hl : LipschitzWith L χ) (hh : Dot042.Domain m h)
    (ha : Dot042.Domain m (fun x=>χ x*h x)) :
    Integrable (small χ h) (volume.prod volume) := by
  let _ : NeZero N := ⟨by omega⟩
  let μ := (volume : Measure (Space N))
  let K := fun z : Space N => criticalNearKernel N 0 z * ((L:ℝ)*‖z‖)
  have km : Measurable (criticalNearKernel N 0) :=
    (measurable_norm.pow_const _).indicator measurableSet_ball
  have ki : Integrable K volume := by
    have hi : IntegrableOn K (Metric.ball 0 1) volume := by
      apply integrableOn_ball_of_norm_le_rpow (C:=(L:ℝ)) (α:=(N:ℝ)-1)
        (by rw [finrank_euclideanSpace_fin]; omega) (by rw [finrank_euclideanSpace_fin];linarith)
        _ (Measurable.aestronglyMeasurable (km.mul (by fun_prop)))
      filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (μ.ae_ne 0)] with z hz h
      rw [Pi.mul_apply]
      rw [criticalNearKernel,indicator_of_mem hz,Real.norm_of_nonneg (by positivity),
        mul_left_comm,←Real.rpow_add_one (norm_pos_iff.mpr h).ne',
        show (0:ℝ)-N+1 = -((N:ℝ)-1) by ring]
    apply (hi.integrable_indicator measurableSet_ball).congr
    filter_upwards with z
    by_cases hz : z ∈ Metric.ball (0 : Space N) 1
    · exact indicator_of_mem hz _
    simp [indicator_of_notMem hz,K,criticalNearKernel]
  let A := measurePreserving_add_prod μ μ
  have hi := A.integrable_comp_of_integrable (hh.l2.integrable_sq.mul_prod ki)
  have hj := ha.l2.integrable_sq.mul_prod ki
  have h1 : AEMeasurable (fun p : Space N × Space N => h p.1) (μ.prod μ) :=
    hh.l2.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have h2 : AEMeasurable (fun p : Space N × Space N => h (p.1+p.2)) (μ.prod μ) :=
    h1.comp_quasiMeasurePreserving A.quasiMeasurePreserving
  have hc := hl.continuous.measurable
  have meas : AEMeasurable (small χ h) (μ.prod μ) := by
    unfold small defect
    exact (km.comp measurable_snd).aemeasurable.mul ((h2.mul
      ((((hc.comp measurable_fst).pow_const 2).aemeasurable).mul h1)).sub
      ((((hc.comp (measurable_fst.add measurable_snd)).aemeasurable).mul h2).mul
        ((hc.comp measurable_fst).aemeasurable.mul h1)))
  refine (hi.add hj).mono' meas.aestronglyMeasurable ?_
  filter_upwards with p
  rcases p with ⟨x,z⟩
  change ‖small χ h (x,z)‖ ≤ h (x+z)^2*K z + (χ x*h x)^2*K z
  have kp : 0 ≤ criticalNearKernel N 0 z := indicator_nonneg (fun _ _ => by positivity) z
  have hb := hl.dist_le_mul x (x+z)
  rw [Real.dist_eq,dist_eq_norm,show x-(x+z) = -z by abel,norm_neg] at hb
  have he : defect χ h (x,z) = (χ x-χ (x+z))*((χ x*h x)*h (x+z)) := by
    unfold defect;dsimp;ring
  simp only [small,he,Real.norm_eq_abs,abs_mul,abs_of_nonneg kp]
  unfold K
  rw [←add_mul,abs_mul (χ x) (h x) |>.symm]
  have hy : |χ x*h x| * |h (x+z)| ≤ h (x+z)^2+(χ x*h x)^2 := by
    nlinarith [sq_nonneg (|χ x*h x|-|h (x+z)|),sq_abs (χ x*h x),sq_abs (h (x+z)),
      sq_nonneg (h (x+z)),sq_nonneg (χ x*h x)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hb hy (by positivity) (by positivity)) kp).trans_eq
    (by ring)

private lemma pairSelf (hn : 2 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hh : Dot042.Domain m h) : Dot042.mixed h h = criticalForm h := by
  have e := Dot042.energy_expand (by omega) (zero_lt_one.trans hm) hu hh hh (-1)
  have ez : Dot042.perturb h h (-1) = 0 := by
    ext; simp [Dot042.perturb,P2Mass.amplitude]
  have eq : criticalForm (0 : Profile N) = 0 := by
    simp [criticalForm,nearTranslationIntegral,farCorrelationIntegral,translationError,
      correlation,massL2,TfcTf000.translate]
  rw [ez,eq] at e
  linarith

private lemma defInt (hh : Dot042.Domain m h)
    (ha : Dot042.Domain m (fun x=>χ x*h x)) (hb : Dot042.Domain m (fun x=>χ x^2*h x))
    (z : Space N) : Integrable (fun x=>defect χ h (x,z)) volume := by
  have h1 := hh.l2.comp_measurePreserving (measurePreserving_add_right volume z)
  have h2 := ha.l2.comp_measurePreserving (measurePreserving_add_right volume z)
  exact (h1.integrable_mul hb.l2).sub (h2.integrable_mul ha.l2)

private lemma symSmall (hh : Dot042.Domain m h)
    (ha : Dot042.Domain m (fun x=>χ x*h x)) (hb : Dot042.Domain m (fun x=>χ x^2*h x))
    (z : Space N) :
    (∫ x,small χ h (x,z)) + (∫ x,small χ h (x,-z)) =
    nearPair (fun x=>χ x*h x) (fun x=>χ x*h x) z - nearPair h (fun x=>χ x^2*h x) z := by
  have hk : criticalNearKernel N 0 (-z) = criticalNearKernel N 0 z := by
    simp [criticalNearKernel,Set.indicator,Metric.mem_ball]
  simp only [small,hk,integral_const_mul,nearPair]
  rw [←integral_add_right_eq_self (fun x=>defect χ h (x,-z)) z,←mul_add,←mul_sub]
  have hi {g f : Profile N} (hg : Dot042.Domain m g) (hf : Dot042.Domain m f) :
      Integrable (fun x => (g (x+z)-g x)*(f (x+z)-f x)) volume :=
    ((hg.l2.comp_measurePreserving (measurePreserving_add_right volume z)).sub hg.l2).integrable_mul
      ((hf.l2.comp_measurePreserving (measurePreserving_add_right volume z)).sub hf.l2)
  rw [←integral_add (defInt hh ha hb z) ((defInt hh ha hb (-z)).comp_add_right z),
    ←integral_sub (hi ha ha) (hi hh hb)]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp only [defect,add_neg_cancel_right]
  ring

private lemma symFar (hh : Dot042.Domain m h)
    (ha : Dot042.Domain m (fun x=>χ x*h x)) (hb : Dot042.Domain m (fun x=>χ x^2*h x))
    (z : Space N) :
    (∫ x,criticalFarKernel N 0 z * defect χ h (x,z)) =
      farPair h (fun x=>χ x^2*h x) z - farPair (fun x=>χ x*h x) (fun x=>χ x*h x) z := by
  have h1 := hh.l2.comp_measurePreserving (measurePreserving_add_right volume z)
  have h2 := ha.l2.comp_measurePreserving (measurePreserving_add_right volume z)
  rw [integral_const_mul,farPair,farPair,←mul_sub]
  congr 1
  exact integral_sub (h1.integrable_mul hb.l2) (h2.integrable_mul ha.l2)

theorem commute (hn : 2 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hl : LipschitzWith L χ) (hh : Dot042.Domain m h)
    (ha : Dot042.Domain m (fun x=>χ x*h x)) (hb : Dot042.Domain m (fun x=>χ x^2*h x)) :
    Integrable (fun x => χ x*h x * ∫ y, ((χ x-χ y)/‖x-y‖^N)*h y) volume ∧
    Dot042.mixed h (fun x=>χ x^2*h x) - criticalForm (fun x=>χ x*h x) =
      (sphereCoefficient N)⁻¹ * (∫ x, χ x*h x * ∫ y, ((χ x-χ y)/‖x-y‖^N)*h y) := by
  let a := fun x => χ x*h x
  let b := fun x => χ x^2*h x
  let F := fun p : Space N × Space N => criticalFarKernel N 0 p.2 * defect χ h p
  let G := F + small χ h
  let J := fun x => χ x*h x * ∫ y, ((χ x-χ y)/‖x-y‖^N)*h y
  have hf : Integrable F (volume.prod volume) := by
    refine ((farPair_prod_int hn hm hu hh hb).sub (farPair_prod_int hn hm hu ha ha)).congr ?_
    exact .of_forall fun p => by simp only [F,defect,Pi.sub_apply,mul_sub]
  have hs := smallInt hn hl hh ha
  have hg : Integrable G (volume.prod volume) := hf.add hs
  have eq : (fun x=> ∫ z, G (x,z)) = J := by
    ext x
    unfold J
    rw [←integral_const_mul,←integral_add_left_eq_self
      (fun y => χ x*h x * ((χ x-χ y)/‖x-y‖^N*h y)) x]
    apply integral_congr_ae
    filter_upwards with z
    have ek : criticalFarKernel N 0 z + criticalNearKernel N 0 z = (‖z‖^N)⁻¹ := by
      unfold criticalFarKernel criticalNearKernel
      by_cases hz : z ∈ Metric.ball (0:Space N) 1 <;>
        simp [hz]
    simp only [G,Pi.add_apply,F,small,←add_mul,ek,show x-(x+z) = -z by abel,norm_neg,defect]
    ring
  refine ⟨hg.integral_prod_left.congr (EventuallyEq.of_eq eq),?_⟩
  have eF : (∫ p,F p ∂volume.prod volume) = (∫ z,farPair h b z) - (∫ z,farPair a a z) := by
    rw [integral_prod_symm _ hf,←integral_sub (farPair_int hn hm hu hh hb)
      (farPair_int hn hm hu ha ha)]
    exact integral_congr_ae (.of_forall (symFar hh ha hb))
  have eS : (∫ p,small χ h p ∂volume.prod volume) =
      ((∫ z,nearPair a a z) - (∫ z,nearPair h b z))/2 := by
    rw [integral_prod_symm _ hs,eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_two]
    have i := hs.integral_prod_right
    calc
      _ = (∫ z, ∫ x,small χ h (x,z)) + (∫ z, ∫ x,small χ h (x,-z)) := by
        rw [integral_neg_eq_self (fun z=>∫ x,small χ h (x,z)) volume]
      _ = _ := by
        rw [←integral_add i i.comp_neg,←integral_sub (nearPair_int ha ha) (nearPair_int hh hb)]
        exact integral_congr_ae (.of_forall (symSmall hh ha hb))
  have mJ : (∫ x,J x) = (∫ p,F p ∂volume.prod volume) + (∫ p,small χ h p ∂volume.prod volume) := by
    rw [←eq,←integral_prod G hg,←integral_add hf hs]
    rfl
  have dd : Dot042.dot h b = Dot042.dot a a := by
    exact integral_congr_ae (.of_forall fun x => by unfold a b; ring)
  change Dot042.mixed h b - criticalForm a = (sphereCoefficient N)⁻¹ * (∫ x,J x)
  rw [←pairSelf hn hm hu ha,kernel hn hm hu hh hb,kernel hn hm hu ha ha,
    dd,mJ,eF,eS]
  ring

end TF55
end
end UnitConjecturesTfcTf055Commute
