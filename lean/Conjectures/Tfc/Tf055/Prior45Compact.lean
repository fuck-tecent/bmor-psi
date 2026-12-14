import Conjectures.Tfc.Tf039.CriticalProfileAttainment
import Mathlib

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.CompactLoss (Apache-2.0).
section UnitConjecturesTfcTf045CompactLoss
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology Metric
open scoped ENNReal
noncomputable section
namespace TF45
variable {N : ℕ}

theorem kernelNN (δ : ℝ) (z : Space N) : 0 ≤ cutoffNearKernel N δ z := by
  unfold cutoffNearKernel criticalNearKernel
  simp only [Set.indicator]
  split_ifs <;> positivity

theorem pairLower {δ α C : ℝ} (hd : 0 < δ) (hc : 0 < C) (ha : 1/2 ≤ δ^|α|)
    {f : Profile N} (hf : MemLp f 2 volume) (hu : massL2 f = 1)
    (he : (∫⁻ z : Space N, if 0 < ‖z‖ ∧ ‖z‖ < 1 then
      ENNReal.ofReal (‖z‖^(α-(N:ℝ)) * (∫ x, |f (x-z) - f x|^2)) else 0) ≤ ENNReal.ofReal C) :
    (∫ z, cutoffNearKernel N δ z ∂lebesgue N) - pairEnergy (cutoffNearKernel N δ) f f ≤ C := by
  have hk := cutoffNearKernel_integrable (N:=N) hd
  have hp := pairIntegrable_L2_L1 hf hk
  have hi := weighted_correlation_integrable hp
  have hle (z : Space N) : correlation f z ≤ 1 :=
    (le_abs_self _).trans ((correlation_abs_le hf z).trans_eq hu)
  rw [pairEnergy_eq_correlation hp, ← integral_sub hk hi]
  apply (ENNReal.ofReal_le_ofReal_iff hc.le).mp
  erw [ofReal_integral_eq_lintegral_ofReal (hk.sub hi) (Eventually.of_forall fun z =>
    sub_nonneg.mpr (mul_le_of_le_one_right (kernelNN δ z) (hle z)))]
  refine le_trans (lintegral_mono ?_) he
  intro z
  simp only [Pi.sub_apply]
  by_cases h : δ < ‖z‖ ∧ ‖z‖ < 1
  · have hz := hd.trans h.1
    simp only [hz, h.2, and_self, ↓reduceIte]
    apply ENNReal.ofReal_le_ofReal
    have hK : cutoffNearKernel N δ z = ‖z‖^(-(N:ℝ)) := by
      simp [cutoffNearKernel,criticalNearKernel,Metric.mem_ball,h.1,h.2]
    have hE : (∫ x, |f (x-z) - f x|^2) = 2*1 - 2*correlation f z := by
      rw [← hu, ← translationError_eq hf]
      exact integral_congr_ae (Eventually.of_forall fun x => congrArg (· ^ 2) (abs_sub_comm _ _))
    have hpow := ha.trans ((rpow_le_rpow hd.le h.1.le (abs_nonneg α)).trans
      (rpow_le_rpow_of_exponent_ge hz h.2.le (le_abs_self _)))
    rw [hE,hK,sub_eq_add_neg α,rpow_add hz]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hpow)
      (mul_nonneg (rpow_nonneg (norm_nonneg z) (-(N:ℝ))) (sub_nonneg.mpr (hle z)))]
  · have hK : cutoffNearKernel N δ z = 0 := by
      by_cases hz : δ < ‖z‖
      · simp [cutoffNearKernel,criticalNearKernel,Metric.mem_ball,hz,show ¬ ‖z‖ < 1 from fun hh => h ⟨hz,hh⟩]
      · simp [cutoffNearKernel,hz]
    simp [hK]
end TF45
end
end UnitConjecturesTfcTf045CompactLoss

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.CompactTail (Apache-2.0).
section UnitConjecturesTfcTf045CompactTail
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology Metric
noncomputable section
namespace TF45
variable {N : ℕ}

theorem truncateUniform {γ C ε : ℝ} (hg : 0 < γ) (hc : 0 < C) (he : 0 < ε) :
    ∃ R : ℝ, ∀ f : Profile N, MemLp f 2 volume → massL2 f = 1 →
      Integrable (fun x => (1+‖x‖)^γ*(f x)^2) volume →
      (∫ x, (1+‖x‖)^γ*(f x)^2) ≤ C →
      ∀ z, correlation f z ≤ ε + correlation ((ball 0 R).indicator f) z := by
  let R := (C / (ε/2)^2)^(γ⁻¹)
  have hr : 0 < R := by unfold R; positivity
  have hR : R^γ * (ε/2)^2 = C := by
    unfold R
    rw [Real.rpow_inv_rpow (by positivity) hg.ne', div_mul_cancel₀ _ (by positivity)]
  refine ⟨R, ?_⟩
  intro f hf hu hi hw z
  let g := (ball 0 R).indicator f
  have hg' : MemLp g 2 volume := hf.indicator measurableSet_ball.nullMeasurableSet
  have htail : massL2 (f-g) ≤ (ε/2)^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < R^γ)
    rw [hR, massL2, ← integral_const_mul]
    have hfg : Integrable (fun x => |(f-g) x| ^ 2) (lebesgue N) := by
      simpa only [Real.norm_eq_abs,lebesgue] using (hf.sub hg').integrable_norm_pow (p := 2) (by decide)
    refine le_trans (integral_mono (hfg.const_mul _) hi ?_) hw
    intro x
    simp only [Pi.sub_apply, g]
    by_cases hx : x ∈ ball (0 : Space N) R
    · rw [indicator_of_mem hx,sub_self,abs_zero]; simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
      positivity
    · rw [indicator_of_notMem hx, sub_zero, sq_abs]
      simp only [Metric.mem_ball,dist_zero_right,not_lt] at hx
      exact mul_le_mul_of_nonneg_right (rpow_le_rpow hr.le (by linarith) hg.le) (sq_nonneg _)
  have hc' := (massL2_indicator_le hf (show MeasurableSet (ball (0:Space N) R) from measurableSet_ball)).trans_eq hu
  have h := correlation_difference_bound hf hg' z
  simp only [← Real.sqrt_eq_rpow,hu,Real.sqrt_one] at h
  have h1 : √(massL2 (f-g)) ≤ ε/2 := (Real.sqrt_le_iff).mpr ⟨by positivity,htail⟩
  have h2 : √(massL2 g) ≤ 1 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by simpa using hc'⟩
  have h3 := mul_le_mul h1 (add_le_add_right h2 1) (by positivity) (by positivity)
  linarith [le_abs_self (correlation f z - correlation g z)]

theorem pairTrunc {f g : Profile N} {δ ε : ℝ} (hd : 0 < δ) (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (hb : ∀ z, correlation f z ≤ ε + correlation g z) :
    pairEnergy (cutoffNearKernel N δ) f f ≤
      (∫ z, cutoffNearKernel N δ z ∂lebesgue N) * ε + pairEnergy (cutoffNearKernel N δ) g g := by
  have hk := cutoffNearKernel_integrable (N:=N) hd
  have hp := pairIntegrable_L2_L1 hf hk
  have hq := pairIntegrable_L2_L1 hg hk
  rw [pairEnergy_eq_correlation hp,pairEnergy_eq_correlation hq,← integral_mul_const,
    ← integral_add (hk.mul_const ε) (weighted_correlation_integrable hq)]
  refine integral_mono (weighted_correlation_integrable hp)
    ((hk.mul_const ε).add (weighted_correlation_integrable hq)) ?_
  intro z
  simp only [←mul_add]
  exact mul_le_mul_of_nonneg_left (hb z) (kernelNN δ z)

theorem pairCeil {f : Profile N} {δ : ℝ} (hd : 0 < δ) (hf : MemLp f 2 volume) :
    pairEnergy (cutoffNearKernel N δ) f f ≤
      (∫ z, cutoffNearKernel N δ z ∂lebesgue N) * massL2 f := by
  have hk := cutoffNearKernel_integrable (N:=N) hd
  have hp := pairIntegrable_L2_L1 hf hk
  rw [pairEnergy_eq_correlation hp,← integral_mul_const]
  exact integral_mono (weighted_correlation_integrable hp) (hk.mul_const _) fun z =>
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (correlation_abs_le hf z)) (kernelNN δ z)

end TF45
end
end UnitConjecturesTfcTf045CompactTail

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.CompactWeak (Apache-2.0).
section UnitConjecturesTfcTf045CompactWeak
-- Adapted from Conjectures.Tfc.Tf042.Obstruction, weak extraction and cutoff pairing.

open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology Metric
open scoped ENNReal
noncomputable section
namespace TF45.Weak
abbrev pairs (N : ℕ) := (volume : Measure (Space N)).prod (volume : Measure (Space N))
variable {N : ℕ} {f : Profile N}
theorem sq_int (hf : MemLp f 2 (lebesgue N)) : Integrable (fun x => |f x|^2) (lebesgue N) := by
  simpa only [sq_abs] using hf.integrable_sq
def WeakTo (F : ℕ → Profile N) (f : Profile N) : Prop :=
  ∀ w : Profile N, MemLp w 2 volume →
    Tendsto (fun n => ∫ x, w x * F n x) atTop (𝓝 (∫ x, w x * f x))

theorem l2pair {f g : Profile N} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [Real.inner_apply, hx, hy]

theorem l2sq {f : Profile N} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖^2 = ∫ x, (f x)^2 := by
  rw [← real_inner_self_eq_norm_sq, l2pair]
  simp only [sq]

theorem weak_extract {H : ℕ → Profile N} (hH : ∀ n, MemLp (H n) 2 volume)
    (hB : ∀ n, massL2 (H n) = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : Profile N, MemLp h 2 volume ∧ WeakTo (H ∘ φ) h := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let Y := Lp ℝ 2 (volume : Measure (Space N))
  let F := fun n => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ Y ((hH n).toLp _))
  have hF (n : ℕ) : F n ∈ WeakDual.toStrongDual ⁻¹'
      closedBall (0 : StrongDual ℝ Y) 1 := by
    change (InnerProductSpace.toDual ℝ Y ((hH n).toLp _)) ∈ closedBall _ _
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    have h : ‖(hH n).toLp _‖^2 = 1 := by
      rw [l2sq]
      simpa only [massL2,lebesgue,sq_abs] using hB n
    nlinarith
  obtain ⟨L, _, φ, hφ, ht⟩ := WeakDual.isSeqCompact_closedBall ℝ Y 0 1 hF
  let v : Y := (InnerProductSpace.toDual ℝ Y).symm (WeakDual.toStrongDual L)
  have hv : MemLp v 2 volume := Lp.memLp v
  refine ⟨φ,hφ,v,hv,?_⟩
  intro w hw
  have he : L (hw.toLp w) = ∫ x, w x * v x := by
    have heq : InnerProductSpace.toDual ℝ Y v = WeakDual.toStrongDual L :=
      LinearIsometryEquiv.apply_symm_apply _ _
    change WeakDual.toStrongDual L (hw.toLp w) = _
    rw [← heq]
    change inner ℝ v (hw.toLp w) = _
    rw [real_inner_comm,←l2pair hw hv,show hv.toLp v = v from Lp.ext hv.coeFn_toLp]
  rw [←he]
  refine (((WeakDual.eval_continuous (hw.toLp w)).tendsto L).comp ht).congr'
    (.of_forall fun n => ?_)
  change inner ℝ ((hH (φ n)).toLp _) (hw.toLp w) = _
  rw [real_inner_comm, l2pair]
  rfl
variable {N : ℕ} {K f g : Profile N} {F : ℕ → Profile N}
  {S : Set (Space N)}

theorem WeakTo.cut (h : WeakTo F f) (hs : MeasurableSet S) :
    WeakTo (fun n => S.indicator (F n)) (S.indicator f) := by
  intro w hw
  have ht := h _ (hw.indicator hs.nullMeasurableSet)
  have he (v : Profile N) (x : Space N) :
      w x * S.indicator v x = S.indicator w x * v x := by
    by_cases hx : x ∈ S <;> simp [hx]
  simp_rw [he]
  exact ht

theorem square_pair_bound (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∫ x, f x * g x)^2 ≤ massL2 f * massL2 g := by
  rw [← l2pair hf hg]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (hf.toLp _) (hg.toLp _)) 2
  rw [sq_abs,mul_pow,l2sq,l2sq] at h
  simpa only [massL2,lebesgue,sq_abs] using h

def cv (K f : Profile N) (x : Space N) := ∫ y, K (x-y) * f y

theorem cv_meas (hk : Measurable K) (hf : MemLp f 2 volume) :
    AEStronglyMeasurable (cv K f) volume := by
  have h : AEMeasurable (fun z : Space N × Space N => K (z.1-z.2) * f z.2) (pairs N) :=
    ((hk.comp (measurable_fst.sub measurable_snd)).aemeasurable).mul
      (hf.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  exact h.aestronglyMeasurable.integral_prod_right'

theorem cv_bound (hk : MemLp K 2 volume) (hf : MemLp f 2 volume)
    (hm : massL2 f ≤ 1) (x : Space N) : (cv K f x)^2 ≤ massL2 K := by
  have ht := Measure.measurePreserving_sub_left (volume : Measure (Space N)) x
  have h := square_pair_bound (hk.comp_measurePreserving ht) hf
  have he : massL2 (K ∘ fun y => x-y) = massL2 K := by
    unfold massL2 lebesgue
    exact integral_sub_left_eq_self (fun y => |K y|^2) volume x
  rw [he] at h
  exact h.trans (mul_le_of_le_one_right (massL2_nonneg _) hm)

theorem weak_pair_limit (hk : Measurable K) (hi : Integrable K) (hl : MemLp K 2 volume)
    (hs : MeasurableSet S) (hfin : volume S ≠ ⊤)
    (hF : ∀ i, MemLp (F i) 2 volume) (hm : ∀ i, massL2 (F i) ≤ 1)
    (hzero : ∀ i x, x ∉ S → F i x = 0)
    (hf : MemLp f 2 volume) (hf0 : ∀ x, x ∉ S → f x = 0) (ht : WeakTo F f) :
    Tendsto (fun i => pairEnergy K (F i) (F i)) atTop (𝓝 (pairEnergy K f f)) := by
  let G := fun v : Profile N => S.indicator (cv K v)
  have hpoint x : Tendsto (fun i => G (F i) x) atTop (𝓝 (G f x)) := by
    by_cases hx : x ∈ S
    · simp only [G,indicator_of_mem hx]
      exact ht _ (hl.comp_measurePreserving (Measure.measurePreserving_sub_left volume x))
    · simp [G,hx]
  have hmeas v (hv : MemLp v 2 volume) : AEStronglyMeasurable (G v) volume :=
    (cv_meas hk hv).indicator hs
  let W : Profile N := S.indicator (fun _ => massL2 K)
  have hw : Integrable W := (integrable_indicator_iff hs).mpr (integrableOn_const hfin)
  have hdom i x : (G (F i) x)^2 ≤ W x := by
    by_cases hx : x ∈ S
    · simp only [G,W,indicator_of_mem hx]
      exact cv_bound hl (hF i) (hm i) x
    · simp [G,W,hx]
  have hfdom x : (G f x)^2 ≤ W x :=
    le_of_tendsto ((hpoint x).pow 2) (Eventually.of_forall fun i => hdom i x)
  have hL (v : Profile N) (hv : MemLp v 2 volume) (h : ∀ x, (G v x)^2 ≤ W x) :
      MemLp (G v) 2 volume := by
    apply (memLp_two_iff_integrable_sq (hmeas v hv)).mpr
    apply hw.mono' ((hmeas v hv).aemeasurable.pow_const (2:ℕ)).aestronglyMeasurable
    exact Eventually.of_forall fun x => (Real.norm_of_nonneg (sq_nonneg _)).le.trans (h x)
  have hgf := hL f hf hfdom
  have hg i := hL _ (hF i) (hdom i)
  have hdist : Tendsto (fun i => massL2 (G (F i)-G f)) atTop (𝓝 0) := by
    have hh : (∫ x : Space N, (0:ℝ)) = 0 := integral_zero _ _
    rw [←hh]
    unfold massL2 lebesgue
    refine tendsto_integral_of_dominated_convergence (fun x => 4*W x)
      (fun i => (sq_int ((hg i).sub hgf)).aestronglyMeasurable) (hw.const_mul _) ?_ ?_
    · intro i
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _),sq_abs,Pi.sub_apply]
      nlinarith only [hdom i x,hfdom x,sq_nonneg (G (F i) x + G f x)]
    · filter_upwards with x
      simpa only [Pi.sub_apply,sub_self,abs_zero,zero_pow (by decide : (2:ℕ)≠0)] using
        (((hpoint x).sub_const (G f x)).abs.pow 2)
  have hslope : Tendsto (fun i => ∫ x, (G (F i)-G f) x * F i x) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (show Tendsto
      (fun i => -√(massL2 (G (F i)-G f))) atTop (𝓝 0) by simpa using hdist.sqrt.neg)
      (show Tendsto (fun i => √(massL2 (G (F i)-G f))) atTop (𝓝 0) by simpa using hdist.sqrt)
    all_goals
      intro i
      have hh := (square_pair_bound ((hg i).sub hgf) (hF i)).trans
        (mul_le_of_le_one_right (massL2_nonneg _) (hm i))
    · exact neg_le.mp (Real.le_sqrt_of_sq_le (by rw [neg_sq]; exact hh))
    · exact Real.le_sqrt_of_sq_le hh
  have he (v : Profile N) (hv : MemLp v 2 volume) (hz : ∀ x, x ∉ S → v x = 0) :
      pairEnergy K v v = ∫ x, G v x * v x := by
    unfold pairEnergy lebesgue
    rw [integral_prod _ (show Integrable (pairIntegrand K v v) (pairs N) from pairIntegrable_L2_L1 hv hi)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ S
    · rw [show G v x = cv K v x from indicator_of_mem hx _,cv,←integral_mul_const]
      apply integral_congr_ae
      filter_upwards with y
      unfold pairIntegrand
      ring
    · simp [pairIntegrand,hz x hx]
  rw [he f hf hf0]
  have hlim := hslope.add (ht _ hgf)
  rw [zero_add] at hlim
  apply hlim.congr
  intro i
  have ha : Integrable (fun x => (G (F i)-G f) x * F i x) := ((hg i).sub hgf).integrable_mul (hF i)
  have hb : Integrable (fun x => G f x * F i x) := hgf.integrable_mul (hF i)
  rw [he _ (hF i) (hzero i),←integral_add ha hb]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.sub_apply]
  ring
variable {N : ℕ} {δ : ℝ} {f : Profile N}

theorem cutoff_meas (N : ℕ) (δ : ℝ) : Measurable (cutoffNearKernel N δ) :=
  ((measurable_norm.pow_const _).indicator measurableSet_ball).indicator
    (measurableSet_lt measurable_const measurable_norm)

theorem cutoff_nn (N : ℕ) (δ : ℝ) (x : Space N) : 0 ≤ cutoffNearKernel N δ x := TF45.kernelNN δ x
theorem cutoff_L2 (hδ : 0 < δ) : MemLp (cutoffNearKernel N δ) 2 volume := by
  apply (memLp_two_iff_integrable_sq (cutoff_meas N δ).aestronglyMeasurable).mpr
  have hi : Integrable (cutoffNearKernel N δ) := cutoffNearKernel_integrable hδ
  apply (hi.const_mul (δ^(-(N:ℝ)))).mono' ((cutoff_meas _ _).pow_const _).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _),sq]
  apply mul_le_mul_of_nonneg_right _ (cutoff_nn N δ x)
  unfold cutoffNearKernel criticalNearKernel
  by_cases h : δ < ‖x‖
  · rw [indicator_of_mem (show x ∈ {z | δ < ‖z‖} from h)]
    by_cases hx : x ∈ Metric.ball (0:Space N) 1
    · rw [indicator_of_mem hx]
      simp only [zero_sub]
      exact rpow_le_rpow_of_nonpos hδ h.le (by simp)
    · rw [indicator_of_notMem hx]
      positivity
  · rw [indicator_of_notMem (show x ∉ {z | δ < ‖z‖} from h)]
    positivity

end TF45.Weak
end
end UnitConjecturesTfcTf045CompactWeak

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.CompactMass (Apache-2.0).
section UnitConjecturesTfcTf045CompactMass
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology Metric
open scoped ENNReal
noncomputable section
namespace TF45
variable {N : ℕ}

theorem retain {γ C : ℝ} {α : ℕ → ℝ} {h : ℕ → Profile N}
    (hn : 1 ≤ N) (hg : 0 < γ) (hc : 0 < C) (ha : Tendsto α atTop (𝓝 0))
    (hm : ∀ i, MemLp (h i) 2 volume) (hu : ∀ i, massL2 (h i) = 1)
    (hi : ∀ i, Integrable (fun x => (1+‖x‖)^γ*(h i x)^2) volume)
    (hw : ∀ i, (∫ x,(1+‖x‖)^γ*(h i x)^2) ≤ C)
    (he : ∀ i, (∫⁻ z : Space N, if 0 < ‖z‖ ∧ ‖z‖ < 1 then
      ENNReal.ofReal (‖z‖^(α i-(N:ℝ)) * (∫ x, |h i (x-z) - h i x|^2)) else 0) ≤ ENNReal.ofReal C)
    {f : Profile N} (hf : MemLp f 2 volume)
    (ht : ∀ R δ : ℝ, 0 < δ →
      let E := fun v : Profile N => pairEnergy (cutoffNearKernel N δ)
        ((ball 0 R).indicator v) ((ball 0 R).indicator v)
      Tendsto (fun i => E (h i)) atTop (𝓝 (E f))) :
    1 ≤ massL2 f := by
  by_contra! hlt
  let ε := (1 - massL2 f)/2
  have hε : 0 < ε := half_pos (sub_pos.mpr hlt)
  obtain ⟨R,hR⟩ := truncateUniform (N:=N) hg hc hε
  have hs := sphereCoefficient_pos hn
  let T := C / (ε*sphereCoefficient N) + 1
  have ht0 : 0 < T := by unfold T; positivity
  let δ := exp (-T)
  have hd : 0 < δ := exp_pos _
  have hd1 : δ < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr ht0)
  let I := ∫ z, cutoffNearKernel N δ z ∂lebesgue N
  have hi' : I = sphereCoefficient N * T := by
    unfold I
    rw [cutoffNearKernel_integral hn hd hd1,one_div,log_inv,log_exp,neg_neg]
  have hI : 0 < I := hi'.symm ▸ mul_pos hs ht0
  have hC : C < ε*I := by
    have hT : C / (ε*sphereCoefficient N) < T := lt_add_one _
    rw [div_lt_iff₀ (by positivity)] at hT
    rw [hi']
    linarith only [hT]
  let S : Set (Space N) := ball 0 R
  have hs' : MeasurableSet S := measurableSet_ball
  have hm' i := (hm i).indicator hs'.nullMeasurableSet
  have hpow : Tendsto (fun i => δ^|α i|) atTop (𝓝 1) := by
    simpa only [Function.comp_def,rpow_zero] using
      ((continuousAt_const_rpow (a:=δ) (b:=(0:ℝ)) hd.ne').tendsto.comp
        (show Tendsto (fun i => |α i|) atTop (𝓝 0) by simpa using ha.abs))
  have hmin : I - C - I*ε ≤ pairEnergy (cutoffNearKernel N δ) (S.indicator f) (S.indicator f) := by
    apply ge_of_tendsto (ht R δ hd)
    filter_upwards [hpow.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with i hpow'
    have hl := pairLower hd hc hpow' (hm i) (hu i) (he i)
    have hr := pairTrunc hd (hm i) (hm' i) (hR (h i) (hm i) (hu i) (hi i) (hw i))
    unfold I
    linarith only [hl,hr]
  have hm2 := hmin.trans ((pairCeil hd (hf.indicator hs'.nullMeasurableSet)).trans
    (mul_le_mul_of_nonneg_left (massL2_indicator_le hf hs') hI.le))
  unfold ε at hm2 hC
  linarith only [hm2,hC]
end TF45
end
end UnitConjecturesTfcTf045CompactMass

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.CompactStrong (Apache-2.0).
section UnitConjecturesTfcTf045CompactStrong
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology Metric
open scoped ENNReal
noncomputable section
namespace TF45
variable {N : ℕ}

theorem normLimit {h : ℕ → Profile N} {f : Profile N} (hf : MemLp f 2 volume)
    (hm : ∀ i, MemLp (h i) 2 volume) (hu : ∀ i, (∫ x,(h i x)^2) = 1)
    (hle : 1 ≤ massL2 f)
    (hw : Tendsto (fun n => ∫ x, f x * h n x) atTop (𝓝 (∫ x, f x * f x))) :
    Tendsto (fun j => eLpNorm (h j - f) 2 volume) atTop (𝓝 0) := by
  let F := hf.toLp f
  let H := fun i => (hm i).toLp (h i)
  have hs (g : Profile N) (hg : MemLp g 2 volume) :
      ‖hg.toLp g‖^2 = ∫ x, (g x)^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [Real.inner_apply,hx,sq]
  have he (i : ℕ) : ‖F - H i‖^2 ≤ 2 * (∫ x, f x*f x) - 2 * (∫ x, f x*h i x) := by
    have hi : inner ℝ F (H i) = ∫ x, f x * h i x := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp, (hm i).coeFn_toLp] with x hx hy
      rw [Real.inner_apply,show F x = f x from hx,show H i x = h i x from hy]
    rw [norm_sub_sq_real,hi,show ‖F‖^2 = _ from hs f hf,show ‖H i‖^2 = _ from hs _ (hm i),hu]
    have hle0 : 1 ≤ ∫ x, (f x)^2 := by simpa only [massL2,sq_abs,lebesgue] using hle
    simp only [sq] at hle0 ⊢
    linarith
  have ht : Tendsto (fun n => ‖F - H n‖^2) atTop (𝓝 0) := by
    have hzero := tendsto_const_nhds (x:=2 * (∫ x, f x * f x)) |>.sub (hw.const_mul 2)
    rw [sub_self] at hzero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun i => sq_nonneg _) he
  have ht' := ENNReal.tendsto_ofReal ht.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,ENNReal.ofReal_zero] at ht'
  apply ht'.congr'
  refine Eventually.of_forall fun i => ?_
  change ENNReal.ofReal ‖F - H i‖ = eLpNorm (h i - f) 2 volume
  rw [eLpNorm_sub_comm,← Lp.eNorm_toLp (hf.sub (hm i)),MemLp.toLp_sub]
  exact ofReal_norm _
end TF45
end
end UnitConjecturesTfcTf045CompactStrong

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.Compact (Apache-2.0).
section UnitConjecturesTfcTf045Compact
-- Use the weak subsequence and compact truncated pair forms of TF042.
-- The logarithmic annular lower bound and weighted truncation retain the full norm.
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology Metric TF45.Weak
open scoped ENNReal
noncomputable section
namespace TF45

theorem strongCompact {N : ℕ} {γ C : ℝ} {α : ℕ → ℝ} {h : ℕ → Profile N}
    (hn : 1 ≤ N) (hg : 0 < γ) (hc : 0 < C) (ha : Tendsto α atTop (𝓝 0))
    (hm : ∀ i, MemLp (h i) 2 volume) (hu : ∀ i, (∫ x,(h i x)^2) = 1)
    (hi : ∀ i, Integrable (fun x => (1+‖x‖)^γ*(h i x)^2) volume)
    (hw : ∀ i, (∫ x,(1+‖x‖)^γ*(h i x)^2) ≤ C)
    (he : ∀ i, (∫⁻ z : Space N, if 0 < ‖z‖ ∧ ‖z‖ < 1 then
      ENNReal.ofReal (‖z‖^(α i-(N:ℝ)) * (∫ x, |h i (x-z) - h i x|^2)) else 0) ≤ ENNReal.ofReal C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : Profile N, MemLp f 2 volume ∧
      Tendsto (fun j => eLpNorm (h (φ j) - f) 2 volume) atTop (𝓝 0) ∧
      ∀ᵐ x ∂volume, Tendsto (fun j => h (φ j) x) atTop (𝓝 (f x)) := by
  have hm1 (i : ℕ) : massL2 (h i) = 1 := by simpa only [massL2, lebesgue, sq_abs] using hu i
  obtain ⟨φ,hφ,f,hf,hweak⟩ := weak_extract hm hm1
  have hle : 1 ≤ massL2 f := by
    refine retain (h:=h ∘ φ) hn hg hc (ha.comp hφ.tendsto_atTop)
      (fun i => hm (φ i)) (fun i => hm1 (φ i)) (fun i => hi (φ i))
      (fun i => hw (φ i)) (fun i => he (φ i)) hf ?_
    intro R δ hd
    have hs : MeasurableSet (ball (0:Space N) R) := measurableSet_ball
    have hfin : volume (ball (0:Space N) R) ≠ ⊤ := (measure_ball_lt_top ..).ne
    exact weak_pair_limit (cutoff_meas N δ) (cutoffNearKernel_integrable hd)
      (cutoff_L2 hd) hs hfin (fun i => (hm (φ i)).indicator hs.nullMeasurableSet)
      (fun i => (massL2_indicator_le (hm (φ i)) hs).trans_eq (hm1 (φ i)))
      (fun _ _ hx => indicator_of_notMem hx _) (hf.indicator hs.nullMeasurableSet)
      (fun _ hx => indicator_of_notMem hx _) (hweak.cut hs)
  have ht := normLimit (h:=h ∘ φ) hf (fun i => hm (φ i)) (fun i => hu (φ i)) hle (hweak f hf)
  have hv : TendstoInMeasure volume (h ∘ φ) atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) ht
  obtain ⟨ψ,hψ,hpt⟩ := hv.exists_seq_tendsto_ae
  exact ⟨φ ∘ ψ,hφ.comp hψ,f,hf,ht.comp hψ.tendsto_atTop,hpt⟩

theorem compactUnit {N : ℕ} {γ C : ℝ} {α : ℕ → ℝ} {h : ℕ → Profile N}
    (hn : 1 ≤ N) (hg : 0 < γ) (hc : 0 < C) (ha : Tendsto α atTop (𝓝 0))
    (hm : ∀ i, MemLp (h i) 2 volume) (hu : ∀ i, massL2 (h i) = 1)
    (hi : ∀ i, Integrable (fun x => (1+‖x‖)^γ*(h i x)^2) volume)
    (hw : ∀ i, (∫ x,(1+‖x‖)^γ*(h i x)^2) ≤ C)
    (he : ∀ i, extendedNearTranslationIntegral (α i) (h i) ≤ ENNReal.ofReal C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : Profile N, MemLp f 2 volume ∧ massL2 f = 1 ∧
      Tendsto (fun j => massL2 (h (φ j) - f)) atTop (𝓝 0) ∧
      ∀ᵐ x ∂volume, Tendsto (fun j => h (φ j) x) atTop (𝓝 (f x)) := by
  have hs := strongCompact hn hg hc ha hm
    (fun i => by simpa only [massL2,lebesgue,sq_abs] using hu i) hi hw
  have hs' := hs (fun i => by
    refine le_trans (lintegral_mono ?_) (he i)
    intro z
    by_cases hz : 0 < ‖z‖ ∧ ‖z‖ < 1
    · have ht : (∫ x, |h i (x-z) - h i x|^2) = translationError (h i) z :=
        integral_congr_ae (Eventually.of_forall fun x => congrArg (· ^ 2) (abs_sub_comm _ _))
      simp only [hz,ht,and_self,↓reduceIte,criticalNearKernel,indicator_of_mem (show z ∈ ball (0 : Space N) 1 by simpa using hz.2),le_refl]
    · simp only [hz,↓reduceIte,zero_le])
  obtain ⟨φ,hφ,f,hf,ht,hpt⟩ := hs'
  have hsq {g : Profile N} (hg' : MemLp g 2 volume) : ‖hg'.toLp g‖^2 = massL2 g := by
    rw [l2sq]
    simp only [massL2,lebesgue,sq_abs]
  have hnorm : Tendsto (fun i => ‖(hm (φ i)).toLp _ - hf.toLp _‖) atTop (𝓝 0) := by
    have hreal := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).comp ht
    rw [ENNReal.toReal_zero] at hreal
    apply hreal.congr'
    refine Eventually.of_forall fun i => ?_
    change (eLpNorm (h (φ i) - f) 2 volume).toReal = _
    rw [← Lp.norm_toLp _ ((hm (φ i)).sub hf),MemLp.toLp_sub]
  refine ⟨φ,hφ,f,hf,?_,?_,hpt⟩
  · have hlim := ((tendsto_iff_norm_sub_tendsto_zero.mpr hnorm).norm.pow 2)
    rw [hsq hf] at hlim
    simp only [hsq,hu] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  · have ht2 := hnorm.pow 2
    rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at ht2
    refine ht2.congr' (Eventually.of_forall fun i => ?_)
    rw [← MemLp.toLp_sub,hsq]
end TF45
end
end UnitConjecturesTfcTf045Compact
