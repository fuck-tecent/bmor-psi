import Conjectures.Tfc.Tf044.Prior45CompactStrong
import Mathlib

-- Adapted from Goldbach Proofs Tf045.CompactWeak (Apache-2.0).
section Prior45CompactWeak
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
end Prior45CompactWeak

-- Adapted from Goldbach Proofs Tf045.Compact (Apache-2.0).
section Prior45Compact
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
end Prior45Compact
