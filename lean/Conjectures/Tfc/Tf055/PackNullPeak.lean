import Conjectures.Tfc.Tf042.Obstruction
import Conjectures.Tfc.Tf055.PackKernel
import Conjectures.Tfc.Tf051.Bounds
import Conjectures.Tfc.Tf055.PackNegative
import Conjectures.Tfc.Tf055.PackSApprox

-- Conjectures.Tfc.Tf055.Barrier
section UnitConjecturesTfcTf055Barrier
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Tf042Selection.Selection033
open Dot042 (Domain sq_int)
namespace TF55

variable {N : ℕ} {m q : ℝ} {f : Profile N}

-- Adapt the one-sided logarithmic shift from Tf042.CriticalValue to linear radial weights.
private theorem weightShift (hq : 0 < q) (x z : Space N) :
    (1 - q*‖z‖)*(1+‖x‖)^(-q) ≤ (1+‖x-z‖)^(-q) := by
  have h : 1+‖x-z‖ ≤ (1+‖x‖)*(1+‖z‖) := by
    nlinarith [norm_sub_le x z, mul_nonneg (norm_nonneg x) (norm_nonneg z)]
  have hl := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity)] at hl
  have hk : log (1+‖x-z‖) - log (1+‖x‖) ≤ ‖z‖ := by
    linarith [log_le_sub_one_of_pos (show 0 < 1+‖z‖ by positivity)]
  rw [← le_div_iff₀ (by positivity : 0 < (1+‖x‖)^(-q))]
  apply le_trans _ ((add_one_le_exp _).trans_eq (exp_log (by positivity)))
  rw [log_div (by positivity) (by positivity), log_rpow (by positivity), log_rpow (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hk hq.le]

theorem weightDiff (hq : 0 < q) (x z : Space N) (hz : ‖z‖ ≤ 1) :
    |(1+‖x-z‖)^(-q) - (1+‖x‖)^(-q)| ≤ (q*2^(q+1))*‖z‖*(1+‖x‖)^(-q) := by
  have ha := weightShift hq x z
  have hb := weightShift hq (x-z) (-z)
  rw [norm_neg, sub_neg_eq_add, sub_add_cancel] at hb
  have hi : (1+‖x-z‖)^(-q) ≤ 2^(q+1)*(1+‖x‖)^(-q) := by
    have hc : 1+‖x‖ ≤ 2*(1+‖x-z‖) := by
      linarith [norm_sub_norm_le x (x-z), sub_sub_cancel x z ▸
        (norm_sub_norm_le x (x-z)), norm_nonneg (x-z)]
    rw [rpow_neg (by positivity), rpow_neg (by positivity), ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    apply (rpow_le_rpow (by positivity) hc hq.le).trans
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    gcongr
    · norm_num
    · linarith
  have hu : 1 ≤ (2:ℝ)^(q+1) := Real.one_le_rpow (by norm_num) (by linarith)
  rw [abs_le]
  constructor
  · have hc := mul_le_mul_of_nonneg_left hu
      (show 0 ≤ q*‖z‖*(1+‖x‖)^(-q) by positivity)
    linarith
  · have hc := mul_le_mul_of_nonneg_left hi (show 0 ≤ q*‖z‖ by positivity)
    linarith

theorem weightDomain (hn : 2 ≤ N) (hm : 1 < m) (hq : (N:ℝ)<q) :
    Domain m (fun x : Space N => (1+‖x‖)^(-q)) := by
  let w : Profile N := fun x => (1+‖x‖)^(-q)
  have hq0 := lt_of_le_of_lt (Nat.cast_nonneg _) hq
  have hw : Measurable w := (measurable_const.add measurable_norm).pow_const _
  have hwi : Integrable w volume :=
    integrable_one_add_norm (by simpa only [Space,finrank_euclideanSpace_fin] using hq)
  have hnw (x) : 0 ≤ w x := by unfold w; positivity
  have hw1 (x) : w x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by simp) (neg_nonpos.mpr hq0.le)
  have hp (p : ℝ) (hp : 1 ≤ p) : MemLp w (ENNReal.ofReal p) volume := by
    refine (integrable_norm_rpow_iff hw.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hp)).ne' ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)]
    refine hwi.mono' ((hw.norm.pow_const _).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (hnw x), Real.norm_of_nonneg (rpow_nonneg (hnw x) _)]
    exact (rpow_le_rpow_of_exponent_ge (by unfold w; positivity) (hw1 x) hp).trans_eq
      (rpow_one _)
  have h2 : MemLp w 2 volume := by simpa using hp 2 (by norm_num)
  refine ⟨hp m hm.le, h2, ?_⟩
  apply fixedTrial_zero_near_integrable (by omega) hw h2 (C := 2*q*massL2 w)
  intro z
  let c := 1 - q*‖z‖
  have hc : c * massL2 w ≤ correlation w z := by
    have he : (∫ x, c*(w x)^2) = c * massL2 w := by
      rw [integral_const_mul]
      simp only [massL2, lebesgue, sq_abs]
    refine he.ge.trans (integral_mono (h2.integrable_sq.const_mul c)
      (correlation_integrable h2 z) ?_)
    intro x
    change c * (w x)^2 ≤ w x * w (x-z)
    rw [sq, ← mul_assoc, mul_comm (c * _)]
    exact mul_le_mul_of_nonneg_left (weightShift hq0 x z) (hnw x)
  rw [translationError_eq h2]
  unfold c at hc
  linarith

-- Translation errors decrease under this 1-Lipschitz truncation, as for the
-- upper truncation in Tf042.SelectionProfiles.
theorem truncDomain (hf : Domain m f) {δ : ℝ} (hd : 0 ≤ δ) :
    Domain m (fun x => max 0 (f x - δ)) := by
  let g := fun x => max 0 (f x - δ)
  have hmem {r : ENNReal} (h : MemLp f r (lebesgue N)) : MemLp g r (lebesgue N) := by
    apply h.mono (aestronglyMeasurable_const.sup (h.aestronglyMeasurable.sub
      aestronglyMeasurable_const))
    filter_upwards with x
    change ‖g x‖ ≤ ‖f x‖
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ g x from le_max_left _ _), Real.norm_eq_abs]
    exact max_le (abs_nonneg _) ((sub_le_self _ hd).trans (le_abs_self _))
  have h2 := hmem hf.l2
  refine ⟨hmem hf.lm, h2, ?_⟩
  have hk : Measurable (criticalNearKernel N 0) :=
    (measurable_norm.pow_const _).indicator measurableSet_ball
  have hi : Integrable (nearIntegrand f) (lebesgue N) := hf.near
  apply hi.mono' (hk.mul (continuous_translationError h2).measurable).aestronglyMeasurable
  filter_upwards with z
  unfold nearIntegrand
  rw [Pi.mul_apply,Real.norm_of_nonneg (criticalNearIntegrand_nonneg _ _ _)]
  apply mul_le_mul_of_nonneg_left _ (nearK_nn N z)
  apply integral_mono (sq_int (h2.sub (memLp_translate h2 z)))
    (sq_int (hf.l2.sub (memLp_translate hf.l2 z)))
  intro x
  apply pow_le_pow_left₀ (abs_nonneg _) _ 2
  change |g x - g (x-z)| ≤ |f x - f (x-z)|
  simpa only [g, sub_self, abs_zero, sub_sub_sub_cancel_right, max_eq_right (abs_nonneg (f x - f (x-z)))] using
    (abs_max_sub_max_le_max 0 (f x-δ) 0 (f (x-z)-δ))

theorem truncWeightDomain (hn : 2 ≤ N) (hm : 1 < m) (hq : (N:ℝ) < q)
    (hf : Domain m f) (δ : ℝ) :
    Domain m (fun x => max 0 (f x - δ * (1+‖x‖)^(-q))) := by
  simpa only [Pi.sub_apply, sub_zero] using
    truncDomain (hf.sub ((weightDomain hn hm hq).scale δ)) (le_refl (0:ℝ))

end TF55
end UnitConjecturesTfcTf055Barrier

-- Conjectures.Tfc.Tf055.HighAux
section UnitConjecturesTfcTf055HighAux
noncomputable section
open MeasureTheory Metric Set Filter Topology TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
namespace TF55
variable {N : ℕ} {m δ : ℝ}

theorem highCut (hn : 1 ≤ N) (L : ℝ) :
    ∃ (K : Profile N) (M : ℝ), 0 ≤ M ∧ Integrable K volume ∧
      (∀ z, 0 ≤ K z ∧ K z ≤ M ∧ K z ≤ criticalNearKernel N 0 z) ∧ L < ∫ z,K z := by
  let F := criticalNearKernel N 0
  let K := fun (i : ℕ) (z : Space N) => min (i:ℝ) (F z)
  have hn' (i z) : 0 ≤ K i z := le_min (Nat.cast_nonneg _)
    (indicator_nonneg (fun _ _=> Real.rpow_nonneg (norm_nonneg _) _) _)
  have hi (i) : Integrable (K i) volume := by
    have hh : Integrable ((ball (0:Space N) 1).indicator (fun _=>(i:ℝ))) volume :=
      (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
    have hm : Measurable F := (measurable_norm.pow_const _).indicator measurableSet_ball
    refine hh.mono' (measurable_const.min hm).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (hn' i _)]
    by_cases hx : x ∈ ball (0:Space N) 1
    · rw [indicator_of_mem hx]
      exact min_le_left _ _
    rw [indicator_of_notMem hx]
    exact (min_le_right _ _).trans_eq (indicator_of_notMem hx _)
  have ex : ∃ i, L < ∫ x,K i x := by
    by_contra! h
    refine criticalNearKernel_zero_not_integrable hn (Tf051Proof.l1_closed hi ?_
      (fun i=>Eventually.of_forall (hn' i)) (Eventually.of_forall h))
    filter_upwards with x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (F x))] with i he
    exact (min_eq_right he).symm
  obtain ⟨i,h⟩ := ex
  exact ⟨K i,i,Nat.cast_nonneg _,hi i,fun z=>⟨hn' i z,min_le_left _ _,min_le_right _ _⟩,h⟩

theorem highPoint (hd : 0 < δ) {k K M : ℝ} (hk : 0 ≤ k) (hm : k ≤ M) (hK : k ≤ K)
    {a b A B : ℝ} (ha : A = max 0 (a-δ)) (hb : B = max 0 (b-δ)) :
    (k*(δ/2))*A ≤ K*((b-a)*(B-A)) + (M*(2/δ))*(A*b^2) := by
  have hA : 0 ≤ A := ha.symm ▸ le_max_left _ _
  have hnn : 0 ≤ (b-a)*(B-A) := by
    rcases le_total a b with h|h
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr
        (by rw [ha,hb]; exact max_le_max le_rfl (sub_le_sub h le_rfl)))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr
      (by rw [ha,hb]; exact max_le_max le_rfl (sub_le_sub h le_rfl)))
  have hpos := hk.trans hK
  have hp := hk.trans hm
  by_cases h : δ/2 ≤ b
  · apply le_add_of_nonneg_of_le (mul_nonneg hpos hnn)
    have h' : δ/2 ≤ 2/δ*b^2 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hd]
      nlinarith
    have hi := mul_le_mul hm h' (by positivity) hp
    linarith only [mul_le_mul_of_nonneg_right hi hA]
  have ht : B = 0 := hb.trans (max_eq_left (by linarith))
  apply le_add_of_le_of_nonneg _ (mul_nonneg (mul_nonneg hp (by positivity)) (mul_nonneg hA (sq_nonneg b)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hK hnn)
  rw [mul_assoc,ht]
  apply mul_le_mul_of_nonneg_left _ hk
  rcases hA.eq_or_lt with hzero|hpos'
  · rw [←hzero]; ring_nf; exact le_rfl
  have h₀ : δ < a := by
    rw [ha,lt_max_iff] at hpos'
    linarith [hpos'.resolve_left (lt_irrefl _)]
  linarith only [mul_le_mul_of_nonneg_right (by linarith : δ/2 ≤ a-b) hA]

end TF55
end
end UnitConjecturesTfcTf055HighAux

-- Conjectures.Tfc.Tf055.High
section UnitConjecturesTfcTf055High
noncomputable section
open MeasureTheory Metric Set Filter Topology TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
namespace TF55
variable {N : ℕ} {m δ : ℝ}

theorem highInt {f g : Profile N} (hd : 0 < δ) (hf : Dot042.Domain m f)
    (hg : Dot042.Domain m g) (he : ∀ x, g x=max 0 (f x-δ)) :
    Integrable g volume := by
  refine (hf.l2.integrable_sq.div_const δ).mono' hg.l2.aestronglyMeasurable ?_
  filter_upwards with x
  rw [he,Real.norm_of_nonneg (le_max_left _ _)]
  refine max_le (by positivity) ((le_div_iff₀ hd).mpr ?_)
  nlinarith [sq_nonneg (f x-δ)]

private theorem badShift {f g : Profile N} (hf : MemLp f 2 volume)
    (hg : Integrable g volume) :
    (∀ᵐ z ∂volume, Integrable (fun x=>g x*f (x+z)^2) volume) ∧
    Integrable (fun z=>∫ x,g x*f (x+z)^2) volume ∧
    (∫ z,∫ x,g x*f (x+z)^2) = massL2 f * ∫ x,g x := by
  let μ := (volume : Measure (Space N))
  let F := fun y : Space N × Space N => g y.1 * f (y.1+y.2)^2
  have hi : Integrable F (μ.prod μ) :=
    (measurePreserving_prod_add μ μ).integrable_comp_of_integrable (hg.mul_prod hf.integrable_sq)
  refine ⟨hi.prod_left_ae,hi.integral_prod_right,?_⟩
  change (∫ z,∫ x,F (x,z)) = _
  rw [←integral_prod_symm F hi,integral_prod F hi]
  change (∫ x, ∫ z, g x*f (x+z)^2) = _
  simp only [integral_const_mul]
  have eq (x : Space N) : (∫ z,f (x+z)^2) = massL2 f := by
    simpa only [massL2,lebesgue,sq_abs] using integral_add_left_eq_self (fun y=>f y^2) x
  simp_rw [eq]
  rw [integral_mul_const,mul_comm]

private theorem highEstimate {K f g : Profile N} {M : ℝ} (hd : 0 < δ)
    (hf : Dot042.Domain m f) (hg : Dot042.Domain m g) (he : ∀ x, g x=max 0 (f x-δ))
    (hi : Integrable K volume)
    (hk : ∀ z, 0 ≤ K z ∧ K z ≤ M ∧ K z ≤ criticalNearKernel N 0 z) :
    ((∫ z,K z)*(δ/2))*(∫ x,g x) ≤
      (∫ z,nearPair f g z)+(M*(2/δ))*(massL2 f * ∫ x,g x) := by
  have ig := highInt hd hf hg he
  obtain ⟨ha,hb,eq⟩ := badShift hf.l2 ig
  let D := M*(2/δ)
  let R := fun z=>∫ x,g x*f (x+z)^2
  have hj : Integrable (fun z=>K z*(δ/2)*(∫ x,g x)) volume :=
    (hi.mul_const _).mul_const _
  have hm : Integrable (nearPair f g) volume := nearPair_int hf hg
  have aux : ∀ᵐ z ∂volume, K z*(δ/2)*(∫ x,g x) ≤ nearPair f g z+D*R z := by
    filter_upwards [ha] with z hz
    have hdiff (a : Profile N) (h : MemLp a 2 (lebesgue N)) :
        MemLp (fun x=>a (x+z)-a x) 2 volume := by
      refine ((memLp_translate h (-z)).sub h).ae_eq (Eventually.of_forall fun x=>?_)
      simp only [TfcTf000.translate,Pi.sub_apply,sub_neg_eq_add]
    have hx : Integrable (fun x=>(f (x+z)-f x)*(g (x+z)-g x)) volume :=
      (hdiff f hf.l2).integrable_mul (hdiff g hg.l2)
    unfold nearPair R
    rw [←integral_const_mul,←integral_const_mul,←integral_const_mul,
      ←integral_add (hx.const_mul (criticalNearKernel N 0 z)) (hz.const_mul D)]
    exact integral_mono (ig.const_mul _) ((hx.const_mul _).add (hz.const_mul _))
      (fun x=>highPoint hd (hk z).1 (hk z).2.1 (hk z).2.2 (he x) (he (x+z)))
  have hv : (∫ z,K z*(δ/2)*(∫ x,g x)) ≤ ∫ z,nearPair f g z+D*R z :=
    integral_mono_ae hj (hm.add (hb.const_mul D)) aux
  rw [integral_mul_const,integral_mul_const,integral_add hm (hb.const_mul D),
    integral_const_mul,eq] at hv
  exact hv

theorem high {h g : ℕ → Profile N} (hn : 2 ≤ N) (hd : 0 < δ)
    (hh : ∀ i, Dot042.Domain m (h i)) (hg : ∀ i, Dot042.Domain m (g i))
    (he : ∀ i x, g i x=max 0 (h i x-δ))
    (ht : Tendsto (fun i=>massL2 (h i)) atTop (𝓝 0)) (C : ℝ) :
    ∀ᶠ i in atTop, C*(∫ x,g i x) ≤ ∫ z,nearPair (h i) (g i) z := by
  obtain ⟨K,M,_,hi,hk,hl⟩ := highCut (N:=N) (by omega) ((C+1)/(δ/2))
  rw [div_lt_iff₀ (half_pos hd)] at hl
  have hδ := ht.const_mul (M*(2/δ))
  rw [mul_zero] at hδ
  filter_upwards [hδ.eventually_lt_const zero_lt_one] with i hsmall
  have hp : 0 ≤ ∫ x,g i x := integral_nonneg fun x=> (he i x).symm ▸ le_max_left _ _
  have hlo : C+M*(2/δ)*massL2 (h i) ≤ (∫ z,K z)*(δ/2) := by linarith only [hsmall,hl]
  linarith only [mul_le_mul_of_nonneg_right hlo hp,highEstimate hd (hh i) (hg i) (he i) hi hk]
end TF55
end
end UnitConjecturesTfcTf055High

-- Conjectures.Tfc.Tf055.NullPeak
section UnitConjecturesTfcTf055NullPeak
noncomputable section
open MeasureTheory Metric Set Filter Topology TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open Tf051Proof
open Dot042 (Domain dot mixed)
namespace TF55
variable {N : ℕ} {m δ p t : ℝ} {h f g : Profile N}

private theorem nullPoint (hd : 0 < δ) {k K M : ℝ} (hk : 0 ≤ k) (hm : k ≤ M) (hK : k ≤ K)
    {a b A B : ℝ} (ha : A = max 0 (a-δ)) (hb : B = max 0 (b-δ)) :
    (k/4)*(a*A) ≤ K*((b-a)*(B-A)) + (M*(2/δ))*(A*b^2) := by
  have hA : 0 ≤ A := ha.symm ▸ le_max_left _ _
  have hnn : 0 ≤ (b-a)*(B-A) := by
    rcases le_total a b with h|h
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr
        (by rw [ha,hb]; exact max_le_max le_rfl (sub_le_sub h le_rfl)))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr
      (by rw [ha,hb]; exact max_le_max le_rfl (sub_le_sub h le_rfl)))
  have hp := hk.trans hm
  have hz := mul_nonneg (hk.trans hK) hnn
  have hh := mul_nonneg (mul_nonneg hp (by positivity : 0 ≤ 2/δ)) (mul_nonneg hA (sq_nonneg b))
  rcases hA.eq_or_lt with h0|h0
  · conv_lhs => rw [←h0,mul_zero,mul_zero]
    exact add_nonneg hz hh
  have ha' := sub_pos.mp ((lt_max_iff.mp (h0.trans_eq ha)).resolve_left (lt_irrefl _))
  have hA' : A = a-δ := ha.trans (max_eq_right (by linarith))
  by_cases h : a/2 ≤ b
  · apply le_add_of_nonneg_of_le hz
    have h' : a/4 ≤ 2/δ*b^2 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hd]
      nlinarith [mul_nonneg (sub_nonneg.mpr ha'.le) (hd.trans ha').le]
    have hi := mul_le_mul hm h' (by linarith) hp
    linarith only [mul_le_mul_of_nonneg_right hi hA]
  apply le_add_of_le_of_nonneg _ hh
  apply le_trans _ (mul_le_mul_of_nonneg_right hK hnn)
  have hs : a*A/4 ≤ (b-a)*(B-A) := by
    rcases le_total b δ with h'|h'
    · rw [hb,max_eq_left (sub_nonpos.mpr h')]
      nlinarith
    · rw [hb,max_eq_right (sub_nonneg.mpr h'),hA']
      nlinarith [sq_nonneg (a/2-b)]
  linarith only [mul_le_mul_of_nonneg_left hs hk]

private theorem nullShift {f g : Profile N} (hf : MemLp f 2 volume)
    (hg : Integrable g volume) :
    (∀ᵐ z ∂volume, Integrable (fun x=>g x*f (x+z)^2) volume) ∧
    Integrable (fun z=>∫ x,g x*f (x+z)^2) volume ∧
    (∫ z,∫ x,g x*f (x+z)^2) = massL2 f * ∫ x,g x := by
  let μ := (volume : Measure (Space N))
  let F := fun y : Space N × Space N => g y.1 * f (y.1+y.2)^2
  have hi : Integrable F (μ.prod μ) :=
    (measurePreserving_prod_add μ μ).integrable_comp_of_integrable (hg.mul_prod hf.integrable_sq)
  refine ⟨hi.prod_left_ae,hi.integral_prod_right,?_⟩
  change (∫ z,∫ x,F (x,z)) = _
  rw [←integral_prod_symm F hi,integral_prod F hi]
  change (∫ x, ∫ z, g x*f (x+z)^2) = _
  simp only [integral_const_mul]
  have eq (x : Space N) : (∫ z,f (x+z)^2) = massL2 f := by
    simpa only [massL2,lebesgue,sq_abs] using integral_add_left_eq_self (fun y=>f y^2) x
  simp_rw [eq]
  rw [integral_mul_const,mul_comm]

private theorem nullEstimate {K f g : Profile N} {M : ℝ} (hd : 0 < δ)
    (hf : Dot042.Domain m f) (hg : Dot042.Domain m g) (he : ∀ x, g x=max 0 (f x-δ))
    (hi : Integrable K volume)
    (hk : ∀ z, 0 ≤ K z ∧ K z ≤ M ∧ K z ≤ criticalNearKernel N 0 z) :
    ((∫ z,K z)/4)*dot f g ≤
      (∫ z,nearPair f g z)+(M*(2/δ))*(massL2 f * ∫ x,g x) := by
  have ig := highInt hd hf hg he
  obtain ⟨ha,hb,eq⟩ := nullShift hf.l2 ig
  let D := M*(2/δ)
  let R := fun z=>∫ x,g x*f (x+z)^2
  have igg := hf.l2.integrable_mul hg.l2
  have hj : Integrable (fun z=>K z/4*(∫ x,f x*g x)) volume :=
    (hi.div_const _).mul_const _
  have hm : Integrable (nearPair f g) volume := nearPair_int hf hg
  have aux : ∀ᵐ z ∂volume, K z/4*(∫ x,f x*g x) ≤ nearPair f g z+D*R z := by
    filter_upwards [ha] with z hz
    have hdiff (a : Profile N) (h : MemLp a 2 (lebesgue N)) :
        MemLp (fun x=>a (x+z)-a x) 2 volume := by
      refine ((memLp_translate h (-z)).sub h).ae_eq (Eventually.of_forall fun x=>?_)
      simp only [TfcTf000.translate,Pi.sub_apply,sub_neg_eq_add]
    have hx : Integrable (fun x=>(f (x+z)-f x)*(g (x+z)-g x)) volume :=
      (hdiff f hf.l2).integrable_mul (hdiff g hg.l2)
    unfold nearPair R
    rw [←integral_const_mul,←integral_const_mul,←integral_const_mul,
      ←integral_add (hx.const_mul (criticalNearKernel N 0 z)) (hz.const_mul D)]
    exact integral_mono (igg.const_mul _) ((hx.const_mul _).add (hz.const_mul _))
      (fun x=>nullPoint hd (hk z).1 (hk z).2.1 (hk z).2.2 (he x) (he (x+z)))
  have hv : (∫ z,K z/4*(∫ x,f x*g x)) ≤ ∫ z,nearPair f g z+D*R z :=
    integral_mono_ae hj (hm.add (hb.const_mul D)) aux
  rw [integral_mul_const,integral_div,integral_add hm (hb.const_mul D),
    integral_const_mul,eq] at hv
  exact hv

private theorem nullFar (hn : 2 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : Domain m f) (hg : Domain m g) (ng : ∀ x, 0 ≤ g x) (ig : Integrable g volume) :
    (∫ z,farPair f g z) ≤
      massL2 (criticalFarKernel N 0)^((1:ℝ)/2)*massL2 f^((1:ℝ)/2)*(∫ x,g x) := by
  have hn' : 1 ≤ N := by omega
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr hn'
  have hk := criticalFarKernel_memLp (a := (N : ℝ)/4) (t := 2)
    hn' (by positivity) (by linarith) (by norm_num) (by linarith)
  have h₀ := criticalTailKernel_memLp (R := 1) (alpha := 0) hk (by positivity)
  rw [criticalTailKernel_one, ENNReal.ofReal_ofNat] at h₀
  let F := fun x z => criticalFarKernel N 0 z*(f (x+z)*g x)
  have hi := farPair_prod_int hn hm hu hf hg
  have ew : (∫ z,farPair f g z) = ∫ x, ∫ z,F x z := by
    rw [integral_integral_swap (f:=F) hi]
    simp only [F,farPair,integral_const_mul]
  rw [ew,← integral_const_mul]
  apply integral_mono hi.integral_prod_left (ig.const_mul _)
  intro x
  have hv := (le_abs_self _).trans (crossCorrelation_abs_le h₀ hf.l2 (-x))
  simpa only [crossCorrelation,lebesgue,sub_neg_eq_add,add_comm _ x,← integral_mul_const,
    mul_assoc] using mul_le_mul_of_nonneg_right hv (ng x)

private theorem lowerDot {V : Profile N} {C : ℝ}
    (hh : Domain m h) (hg : Domain m g) (hv : Integrable (fun x => V x*h x^2) volume)
    (he : ∀ x, g x = max 0 (h x-δ)) (hd : 0 < δ) (hl : ∀ᵐ x ∂volume, -C ≤ V x) :
    Integrable (fun x => V x*g x^2) volume ∧
    -C * dot h g ≤ ∫ x,V x*h x*g x := by
  let a := fun x => g x / h x
  have am : AEStronglyMeasurable a volume := (hg.l2.aemeasurable.div hh.l2.aemeasurable).aestronglyMeasurable
  have ap (x) : 0 ≤ a x ∧ a x ≤ 1 ∧ h x*a x = g x ∧ 0 ≤ h x*g x := by
    unfold a
    rw [he]
    rcases le_total (h x) δ with hx|hx
    · simp [max_eq_left (sub_nonpos.mpr hx)]
    rw [max_eq_right (sub_nonneg.mpr hx)]
    have h0 := hd.trans_le hx
    exact ⟨div_nonneg (sub_nonneg.mpr hx) h0.le,(div_le_one h0).mpr (by linarith),
      mul_div_cancel₀ _ h0.ne',mul_nonneg h0.le (sub_nonneg.mpr hx)⟩
  have iv : Integrable (fun x => V x*h x*g x) volume := by
    convert (hv.mul_bdd am (c:=1) (Eventually.of_forall fun x => by
      simpa only [Real.norm_of_nonneg (ap x).1] using (ap x).2.1)) using 1
    ext x
    simp only [sq,mul_assoc,(ap x).2.2.1]
  constructor
  · convert (iv.mul_bdd am (c:=1) (Eventually.of_forall fun x => by
      simpa only [Real.norm_of_nonneg (ap x).1] using (ap x).2.1)) using 1
    ext x
    simp only [sq]
    rw [show V x*h x*g x*a x=V x*(h x*a x)*g x by ring,(ap x).2.2.1]
    ring
  · unfold dot
    rw [←integral_const_mul]
    apply integral_mono_ae ((hh.l2.integrable_mul hg.l2).const_mul _) iv
    filter_upwards [hl] with x hx
    rw [mul_assoc (V x)]
    exact mul_le_mul_of_nonneg_right hx (ap x).2.2.2

theorem negMode (hh : Mode p t f h) : Mode p t f (-h) := by
  have hd : Domain (2/p) (-h) := by simpa [Pi.neg_def] using hh.dom.scale (-1)
  refine ⟨hd,?_,?_,?_,?_⟩
  · simpa [massL2] using hh.unit
  · simp only [dot,Pi.neg_apply,mul_neg,integral_neg]
    exact neg_eq_zero.mpr hh.ortho
  · simpa using (show Integrable (fun x => pot p t f x*(-h x)^2) volume by simpa using hh.cost)
  · have hcrit : criticalForm (-h) = criticalForm h := by
      simp only [criticalForm,massL2,Pi.neg_apply,abs_neg,farCorrelationIntegral,correlation,
        neg_mul_neg,nearTranslationIntegral,translationError,Pi.sub_apply,TfcTf000.translate,neg_sub_neg,
        abs_sub_comm]
    simpa only [Pi.neg_apply,neg_sq,hcrit] using hh.eq

theorem negKernel (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2)
    (hh : Mode p t f h) (hk : KernelEq p t f h) : KernelEq p t f (-h) := by
  intro v hv hc
  obtain ⟨hm,hm'⟩ := indices hp hu
  rw [kernel hn hm hm' (negMode hh).dom hv]
  have hi := hk v hv hc
  rw [kernel hn hm hm' hh.dom hv] at hi
  simp only [dot,nearPair,farPair,Pi.neg_apply,← neg_sub',neg_mul,mul_neg,integral_neg] at hi ⊢
  linarith only [hi]

private theorem nullUpper (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hh : Mode p t f h) (hk : KernelEq p t f h) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ x ∂volume, h x ≤ C := by
  obtain ⟨hm,hm'⟩ := indices hp hu
  obtain ⟨c,C,hc,_,hl⟩ := potGrowth hn hp hu ht hf
  have hl' : ∀ᵐ x ∂volume, -C ≤ pot p t f x := by
    filter_upwards [hl] with x hx
    exact le_trans (neg_le_sub_iff_le_add.mpr (by
      have hh' := mul_nonneg hc.le (Real.rpow_nonneg (by positivity : 0 ≤ 1+‖x‖)
        ((N:ℝ)/(2/p-1)-(N:ℝ)))
      linarith only [hh'])) hx.1
  let S := sphereCoefficient N
  have hs : 0 < S := sphereCoefficient_pos (by omega)
  let B := massL2 (criticalFarKernel N 0)^((1:ℝ)/2)*massL2 h^((1:ℝ)/2)
  obtain ⟨K,M,hM,hi,htk,htl⟩ := highCut (N:=N) (by omega)
    (4*(2*S*(firstCoefficient N+C)+4))
  let L := 1+2*M+|B|
  have hL : 0 < L := by unfold L; positivity
  let g := fun x => max 0 (h x-L)
  have hg : Domain (2/p) g := truncDomain hh.dom hL.le
  have gn (x) : 0 ≤ g x := le_max_left _ _
  have ig := highInt hL hh.dom hg (fun _ => rfl)
  have gi : 0 ≤ ∫ x,g x := integral_nonneg gn
  have dl : L*(∫ x,g x) ≤ dot h g := by
    unfold dot
    rw [←integral_const_mul]
    apply integral_mono (ig.const_mul _) (hh.dom.l2.integrable_mul hg.l2)
    intro x
    rcases le_total (h x) L with hx|hx
    · simp only [g,Pi.mul_apply,max_eq_left (sub_nonpos.mpr hx),mul_zero,le_refl]
    exact mul_le_mul_of_nonneg_right hx (gn x)
  obtain ⟨ic,lb⟩ := lowerDot hh.dom hg hh.cost (fun _ => rfl) hL hl'
  rw [hk g hg ic,kernel hn hm hm' hh.dom hg] at lb
  have el : -C*dot h g-firstCoefficient N*dot h g ≤
      S⁻¹*((∫ z,farPair h g z) - (1/2)*(∫ z,nearPair h g z)) := by
    exact sub_le_iff_le_add'.mpr lb
  rw [← div_eq_inv_mul,le_div_iff₀ hs] at el
  have lo := nullEstimate hL hh.dom hg (fun _ => rfl) hi htk
  rw [hh.unit,one_mul] at lo
  have err : M*(2/L) ≤ L := by
    rw [←mul_div_assoc,div_le_iff₀ hL]
    have h1 : 1 ≤ L := by unfold L; linarith [abs_nonneg B]
    have h2 : M*2 ≤ L := by unfold L; linarith [abs_nonneg B]
    nlinarith
  have eb : B ≤ L := by unfold L; linarith [le_abs_self B]
  have dp := (mul_nonneg hL.le gi).trans dl
  have fa : (∫ z,farPair h g z) ≤ dot h g :=
    (nullFar hn hm hm' hh.dom hg gn ig).trans ((mul_le_mul_of_nonneg_right eb gi).trans dl)
  have hz : ∫ x,g x = 0 := by
    have he := (mul_le_mul_of_nonneg_right err gi).trans dl
    have hj := mul_le_mul_of_nonneg_right htl.le dp
    have hz : dot h g ≤ 0 := by linarith only [he,hj,el,fa,lo]
    exact le_antisymm (nonpos_of_mul_nonpos_right (dl.trans hz) hL) gi
  refine ⟨L,hL,?_⟩
  filter_upwards [(integral_eq_zero_iff_of_nonneg gn ig).mp hz] with x hx
  exact sub_nonpos.mp ((le_max_right 0 (h x-L)).trans_eq hx)

theorem nullPeak (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hh : Mode p t f h) (hk : KernelEq p t f h) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ x ∂volume, |h x| ≤ C := by
  obtain ⟨A,hA,ha⟩ := nullUpper hn hp hu ht hf hh hk
  obtain ⟨B,_,hb⟩ := nullUpper hn hp hu ht hf (negMode hh) (negKernel hn hp hu hh hk)
  refine ⟨max A B,hA.trans_le (le_max_left _ _),?_⟩
  filter_upwards [ha,hb] with x hx hy
  exact abs_le'.mpr ⟨hx.trans (le_max_left _ _),hy.trans (le_max_right _ _)⟩

end TF55
end
end UnitConjecturesTfcTf055NullPeak
