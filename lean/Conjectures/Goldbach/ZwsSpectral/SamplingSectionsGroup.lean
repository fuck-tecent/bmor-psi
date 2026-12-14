import Conjectures.Goldbach.ZwsSpectral.PrimeSamplingGroup
import Conjectures.Goldbach.ZwsSpectral.BoxDataGroup

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach, commit
-- 8e970333c7954715e4d7825edcc587d08663c950, chen-spectral/lean/SpectralChen.
-- Apache License 2.0. This port uses local options and explicit proof steps.

-- SamplingSections.lean
section
noncomputable section
namespace SpectralChen.Sampling
open Filter Shape ShapeBox MeasureTheory
open scoped Classical Topology

def layerMean (F : Form) (j n N : ℕ) :=
  normFactor N 1 * ∑ m ∈ pool n N 1, sample j F N m

def layerFunction (F : Form) (j n : ℕ) (r : Stream) :=
  if (n,r) ∈ compactSet j then liftShape 1 F (n,r) else 0

def LayerLaw : Prop :=
  ∀ (F : Form), Stable F → ∀ j n : ℕ, n ≤ j →
    Integrable (layerFunction F j n) (cube n) ∧
    Tendsto (layerMean F j n) atTop (𝓝 (∫ r, layerFunction F j n r ∂cube n))

def ExtraLayerLaw : Prop :=
  ∀ (F : Form), Stable F → ∀ j n : ℕ, n ≤ j →
    Integrable (layerFunction F j n) (cube (n+1)) ∧
    Tendsto (layerMean F j n) atTop (𝓝 (∫ r, layerFunction F j n r ∂cube (n+1)))

end SpectralChen.Sampling
end
end

-- SamplingValid.lean
section
noncomputable section
namespace SpectralChen.Sampling
open MeasureTheory Filter Real Shape ShapeBox
open scoped Classical Topology

def Good : ℕ → ℕ → ℕ → Stream → Prop
  | 0,N,d,r => finalPrime N d (r 0) ∈ lastPrimes N d
  | n+1,N,d,r =>
      nextPrime N d (r 0) ∈ options N d ∧ Good n N (d*nextPrime N d (r 0)) (rest r)

def marks (n N d : ℕ) (r : Stream) := (draws n N d r).map (Wave.len N)

variable {n N d : ℕ} {r : Stream}

lemma marks_nonneg (n N d : ℕ) (r : Stream) : ∀ x ∈ marks n N d r, 0 ≤ x := by
  intro x hx
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
  exact Wave.len_nonneg _ _

theorem good_of_score (h : score n N d r ≠ 0) : Good n N d r := by
  induction n generalizing d r with
  | zero =>
    rw [Good]
    rcases pick_cases (lastPrimes N d) (fun _ => 1) (r 0) with hp|hp
    · exact (h (by rw [score,finalPrime,ite_eq_left hp])).elim
    exact hp.1
  | succ n ih =>
    rw [Good]
    rcases pick_cases (options N d) bias (r 0) with hp|hp
    · exact (h (by simp only [score,draws,nextPrime,hp,List.prod_cons,zero_mul,
        Nat.cast_zero,log_zero,div_zero])).elim
    exact ⟨hp.1,ih fun h₀ => h (by rw [score,h₀,mul_zero,zero_div])⟩

theorem Good.factor (h : Good n N d r) :
    (draws n N d r).prod ∈ pool n N d ∧
    ((draws n N d r).prod).primeFactorsList.Perm (draws n N d r) := by
  induction n generalizing d r with
  | zero =>
    rw [Good] at h
    simp only [draws,List.prod_singleton,pool_zero]
    exact ⟨h,by rw [Nat.primeFactorsList_prime (Finset.mem_filter.mp h).2.1]⟩
  | succ n ih =>
    rw [Good] at h
    obtain ⟨hm,he⟩ := ih h.2
    obtain ⟨hx,hp⟩ := pool_perm h.1 hm
    simp only [draws,List.prod_cons]
    exact ⟨hp,hx.trans (he.cons _)⟩

theorem Good.log_length (h : Good n N d r) :
    (marks n N d r).sum = Wave.len N (draws n N d r).prod := by
  apply Wave.sum_len_prod
  exact fun _ hp => Nat.pos_of_mem_primeFactorsList (h.factor.2.mem_iff.mpr hp)

theorem Good.sample_eq (h : Good n N d r) {F : Form} (hf : Stable F) {j : ℕ} (hj : n ≤ j) :
    sample j F N (draws n N d r).prod =
      if ∀ x ∈ marks n N d r, 1/((j:ℝ)+2) ≤ x then F (marks n N d r) else 0 := by
  obtain ⟨hm,hp⟩ := h.factor
  obtain ⟨_,hnd,hc,_⟩ := Finset.mem_filter.mp hm
  have ht : compactRow j N (draws n N d r).prod ↔
      ∀ x ∈ marks n N d r, 1/((j:ℝ)+2) ≤ x := by
    refine ⟨fun h x hx => ?_,fun hh => ⟨hnd,by omega,fun p hh' => ?_⟩⟩
    · obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hx
      exact h.2.2 _ (hp.mem_iff.mpr hp')
    · exact hh _ (List.mem_map.mpr ⟨_,hp.mem_iff.mp hh',rfl⟩)
  simp only [sample,Matrix.restrictTo,ht,Wave.lengths,hnd.dedup]
  exact if_congr Iff.rfl (hf.perm (hp.map _)) rfl

theorem exact_mean (n : ℕ) {N d : ℕ} (hN : 1 < N) (hd : 0 < d) (F : ℕ → ℝ) :
    (∫ r, readout n N d F r ∂cube (n+1)) = normFactor N d * ∑ m ∈ pool n N d, F m := by
  induction n generalizing d F with
  | zero => rw [pool_zero,draw_terminal]
  | succ n ih =>
    rw [draw_step,← pool_rec n hN hd F]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [ih (Nat.mul_pos hd ((option_mem.mp hp).1.pos))]
    rfl

end SpectralChen.Sampling
end
end

-- SamplingTracks.lean
section
noncomputable section
namespace SpectralChen.Sampling
open Filter ShapeBox
open scoped Topology

inductive Tracks : (ℕ → List ℝ) → List ℝ → Prop
  | nil : Tracks (fun _ => []) []
  | cons {x : ℕ → ℝ} {y : ℝ} {l : ℕ → List ℝ} {k : List ℝ}
      (hx : Tendsto x atTop (𝓝 y)) (hl : Tracks l k) :
      Tracks (fun N => x N :: l N) (y::k)

namespace Tracks

variable {l : ℕ → List ℝ} {k : List ℝ}

theorem length (h : Tracks l k) (N : ℕ) : (l N).length = k.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons,ih]

theorem sum (h : Tracks l k) :
    Tendsto (fun N => (l N).sum) atTop (𝓝 k.sum) := by
  induction h with
  | nil => exact tendsto_const_nhds
  | cons hx _ ih => exact hx.add ih

theorem good (h : Tracks l k) {a : ℝ} (ha : a ∉ k) :
    ∀ᶠ N in atTop, (∀ x ∈ l N, a ≤ x) ↔ (∀ x ∈ k, a ≤ x) := by
  induction h with
  | nil => exact Eventually.of_forall fun _ => Iff.rfl
  | @cons x y l k hx _ ih =>
    simp only [List.mem_cons,not_or] at ha
    have he : ∀ᶠ N in atTop, a ≤ x N ↔ a ≤ y := by
      rcases lt_or_gt_of_ne ha.1 with ht|ht
      · filter_upwards [hx.eventually (lt_mem_nhds ht)] with N hN
        exact iff_of_true hN.le ht.le
      · filter_upwards [hx.eventually (gt_mem_nhds ht)] with N hN
        exact iff_of_false hN.not_ge ht.not_ge
    filter_upwards [he,ih ha.2] with N h₁ h₂
    simp only [List.forall_mem_cons,h₁,h₂]

private theorem test_control (h : Tracks l k) {F : Form} {C : ℝ}
    (hc : Control F k.length C) (hf : ∀ {l r : List ℝ}, l.Perm r → F l = F r)
    (hpos : ∀ N, ∀ x ∈ l N, 0 ≤ x) :
    Tendsto (fun N => F (l N)) atTop (𝓝 (F k)) := by
  induction h generalizing F with
  | nil => exact tendsto_const_nhds
  | @cons x y l k hx hl ih =>
    have hx₀ (N) := hpos N _ List.mem_cons_self
    have hy : 0 ≤ y := ge_of_tendsto hx (Eventually.of_forall hx₀)
    have hl₀ (N) : ∀ t ∈ l N, 0 ≤ t :=
      fun _ ht => hpos N _ (List.mem_cons_of_mem _ ht)
    have hs : Control (fun r => F (y::r)) k.length C := by
      refine ⟨hc.pos,fun r hr hp => ?_,fun r hr hp u v hu hv => ?_⟩
      · exact hc.size _ (Nat.succ_le_succ hr) (List.forall_mem_cons.mpr ⟨hy,hp⟩)
      rw [hf (List.Perm.swap u y r),hf (List.Perm.swap v y r)]
      exact hc.change (y::r) (Nat.succ_lt_succ hr) (List.forall_mem_cons.mpr ⟨hy,hp⟩) _ _ hu hv
    have ht := ih hs (fun he => hf (he.cons _)) hl₀
    have hd : Tendsto (fun N => C * |x N - y|) atTop (𝓝 0) := by
      simpa using ((hx.sub (tendsto_const_nhds (x:=y))).abs.const_mul C)
    have he : Tendsto (fun N => F (x N :: l N) - F (y :: l N)) atTop (𝓝 0) := by
      apply squeeze_zero_norm _ hd
      intro N
      rw [Real.norm_eq_abs]
      exact hc.change _ (by rw [hl.length,List.length_cons]; omega) (hl₀ N)
        _ _ (hx₀ N) hy
    simpa only [sub_add_cancel,zero_add] using he.add ht

theorem test (h : Tracks l k) {F : ShapeBox.Form} (hf : ShapeBox.Stable F)
    (hpos : ∀ N, ∀ x ∈ l N, 0 ≤ x) :
    Tendsto (fun N => F (l N)) atTop (𝓝 (F k)) := by
  obtain ⟨C,hc⟩ := hf.bound k.length
  exact h.test_control hc hf.perm hpos

end Tracks
end SpectralChen.Sampling
end
end

-- ShapeBoxExtra.lean
section
noncomputable section
namespace SpectralChen.Sampling
open Filter Shape ShapeBox MeasureTheory
open scoped Classical Topology ENNReal

def attach : ℕ → Stream × ℝ → Stream
  | 0, p => push (p.2,p.1)
  | n+1, p => push (p.1 0,attach n (fun i => p.1 (i+1),p.2))

theorem measurable_attach (n : ℕ) : Measurable (attach n) := by
  induction n with
  | zero => exact measurable_push.comp measurable_swap
  | succ n ih =>
    have ht : Measurable (fun p : Stream × ℝ => fun i : ℕ => p.1 (i+1)) := by fun_prop
    exact measurable_push.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk
      (ih.comp (ht.prodMk measurable_snd)))

theorem push_mp (n : ℕ) : MeasurePreserving push ((seg 1).prod (cube n)) (cube (n+1)) :=
  ⟨measurable_push,(cube.eq_2 n).symm⟩

theorem attach_mp (n : ℕ) :
    MeasurePreserving (attach n) ((cube n).prod (seg 1)) (cube (n+1)) := by
  induction n with
  | zero =>
    exact (push_mp 0).comp Measure.measurePreserving_swap
  | succ n ih =>
    have h₁ := (push_mp n).prod (MeasurePreserving.id (seg 1))
    have h₂ := (push_mp (n+1)).comp (((MeasurePreserving.id (seg 1)).prod ih).comp
      (measurePreserving_prodAssoc (seg 1) (cube n) (seg 1)))
    refine ⟨measurable_attach _,?_⟩
    rw [← h₁.map_eq,Measure.map_map (measurable_attach _) h₁.measurable]
    exact h₂.map_eq

theorem attach_lengths (n : ℕ) (r : Stream) (x z : ℝ) :
    lengths n (attach n (r,x)) z = lengths n r z ∧
    Shape.residual n (attach n (r,x)) z = Shape.residual n r z := by
  induction n generalizing r z with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    specialize ih (fun i => r (i+1)) (z-z*clip (r 0))
    simp only [attach,push,lengths,Shape.residual,ih.1,ih.2,and_self]

theorem attach_fixed (F : Form) (j n : ℕ) (r : Stream) (x : ℝ) :
    layerFunction F j n (attach n (r,x)) = layerFunction F j n r := by
  obtain ⟨hl,hr⟩ := attach_lengths n r x 1
  simp only [layerFunction,compactSet,Set.mem_ofPred,liftShape,hl,hr]

theorem drop_extra {F : Form} {j n : ℕ}
    (h : Integrable (layerFunction F j n) (cube (n+1))) :
    Integrable (layerFunction F j n) (cube n) ∧
    (∫ r, layerFunction F j n r ∂cube (n+1)) = ∫ r, layerFunction F j n r ∂cube n := by
  have hp := attach_mp n
  rw [← hp.map_eq] at h ⊢
  have hs := (integrable_map_measure h.aestronglyMeasurable hp.measurable.aemeasurable).mp h
  have hv : seg 1 Set.univ = 1 := by simp [seg]
  have hne : NeZero (seg 1) := ⟨fun e => by simp [e] at hv⟩
  obtain ⟨x,hx⟩ := hs.prod_left_ae.exists
  constructor
  · simpa only [Function.comp_apply,attach_fixed] using hx
  rw [integral_map hp.measurable.aemeasurable h.aestronglyMeasurable]
  refine (integral_prod _ hs).trans ?_
  simp only [Function.comp_apply,attach_fixed,integral_const,Measure.real,hv,
    ENNReal.toReal_one,one_smul]

theorem layers_of_extra (h : ExtraLayerLaw) : LayerLaw := by
  intro F hf j n hn
  obtain ⟨hi,ht⟩ := h F hf j n hn
  obtain ⟨hi',he⟩ := drop_extra hi
  exact ⟨hi',he ▸ ht⟩

end SpectralChen.Sampling
end
end

-- SamplingAE.lean
section
noncomputable section
namespace SpectralChen.Sampling
open Shape Filter MeasureTheory Set
open scoped Topology ENNReal

def eraseDraw : ℕ → Stream → Stream
  | 0, r => fun i => r (i+1)
  | n+1, r => push (r 0,eraseDraw n (fun i => r (i+1)))

theorem measurable_eraseDraw (n : ℕ) : Measurable (eraseDraw n) := by
  induction n with
  | zero =>
    change Measurable (fun r : Stream => fun i : ℕ => r (i+1))
    fun_prop
  | succ n ih =>
    have ht : Measurable (fun r : Stream => fun i : ℕ => r (i+1)) := by fun_prop
    exact measurable_push.comp ((measurable_pi_apply 0).prodMk (ih.comp ht))

theorem erase_attach (n : ℕ) : eraseDraw n ∘ attach n = Prod.fst := by
  funext p
  rcases p with ⟨r,x⟩
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    have h : eraseDraw n (attach n (fun i => r (i+1),x)) = fun i => r (i+1) := ih _
    simp only [Function.comp_apply,attach,eraseDraw,push,h]
    ext i
    cases i <;> rfl

theorem erase_mp (n : ℕ) : MeasurePreserving (eraseDraw n) (cube (n+1)) (cube n) := by
  refine ⟨measurable_eraseDraw n,?_⟩
  rw [← (attach_mp n).map_eq,Measure.map_map (measurable_eraseDraw _) (measurable_attach _),
    erase_attach]
  ext s hs
  rw [Measure.map_apply measurable_fst hs,
    show Prod.fst ⁻¹' s = s ×ˢ (univ : Set ℝ) from by ext; simp,Measure.prod_prod]
  simp [seg]

theorem erase_lengths (n : ℕ) (r : Stream) (z : ℝ) :
    lengths n (eraseDraw n r) z = lengths n r z := by
  induction n generalizing r z with
  | zero => rfl
  | succ n ih => simp only [eraseDraw,lengths,push,ih]

theorem ae_coordinate (n i : ℕ) (hi : i < n) :
    ∀ᵐ r ∂cube n, r i ∈ Ioo (0:ℝ) 1 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have hs : MeasurableSet {r : Stream | r i ∈ Ioo (0:ℝ) 1} :=
      measurable_pi_apply i measurableSet_Ioo
    rw [cube,ae_map_iff (p:=fun r => r i ∈ Ioo (0:ℝ) 1) measurable_push.aemeasurable hs,
      Measure.ae_prod_iff_ae_ae (p:=fun p => push p i ∈ Ioo (0:ℝ) 1) (measurable_push hs)]
    cases i with
    | zero =>
      filter_upwards [ae_interior 1] with x hx
      exact Eventually.of_forall fun _ => hx
    | succ i => exact Eventually.of_forall fun _ => ih i (by omega)

theorem ae_paths (n j : ℕ) :
    ∀ᵐ r ∂Shape.cube (n+1), (∀ i : ℕ, i ≤ n → r i ∈ Set.Ioo (0:ℝ) 1) ∧
      (Shape.lengths n r 1).Nodup ∧ (1/((j:ℝ)+2)) ∉ Shape.lengths n r 1 := by
  have hs : 1/((j:ℝ)+2) ≠ 1 := by
    apply ne_of_lt
    rw [div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  have he := erase_mp n
  have hp := he.quasiMeasurePreserving.ae (ae_good n zero_lt_one)
  have ha := he.quasiMeasurePreserving.ae
    (avoid n zero_lt_one (1/((j:ℝ)+2)) (fun _ => hs))
  have hu : ∀ᵐ r ∂cube (n+1), ∀ i : ℕ, i ≤ n → r i ∈ Ioo (0:ℝ) 1 := by
    rw [ae_all_iff]
    intro i
    by_cases h : i ≤ n
    · exact (ae_coordinate _ _ (Nat.lt_succ_of_le h)).mono fun _ hr _ => hr
    exact Eventually.of_forall fun _ hi => (h hi).elim
  filter_upwards [hu,hp,ha] with r hi ht hv
  rw [erase_lengths] at ht hv
  exact ⟨hi,ht.1,hv⟩

end SpectralChen.Sampling
end
end
