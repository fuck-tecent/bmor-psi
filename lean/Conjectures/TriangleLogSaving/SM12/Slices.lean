import Conjectures.TriangleLogSaving.SM12.Gap
import Conjectures.TriangleLogSaving.SM12.Partial

noncomputable section
namespace Mesh12
open MeasureTheory Set Filter Function Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private lemma update_cube {x : ι → ℝ} (hx : x ∈ cube ι) (p : ι) {u : ℝ}
    (hu : u ∈ unitSeg) : update x p u ∈ cube ι := by
  have h : ∀ i, update x p u i ∈ unitSeg := by
    intro i
    by_cases e : i = p
    · subst i; rwa [update_self]
    · rw [update_of_ne e]; exact ⟨hx.1 i,hx.2 i⟩
  exact ⟨fun i => (h i).1, fun i => (h i).2⟩

private lemma update_dist (x : ι → ℝ) (p : ι) (u v : ℝ) :
    dist (update x p u) (update x p v) ≤ |u-v| := by
  apply (dist_pi_le_iff (abs_nonneg _)).mpr
  intro i
  by_cases e : i = p
  · subst i; rw [update_self,update_self,Real.dist_eq]
  · rw [update_of_ne e,update_of_ne e,dist_self]; exact abs_nonneg _

private lemma transfer_cube (p : ι) {P : (ι → ℝ) → Prop}
    (hm : MeasurableSet {x | P x})
    (ha : ∀ᵐ x ∂cubeMeasure ι, ∀ᵐ u ∂unitMeasure, P (update x p u)) :
    ∀ᵐ x ∂cubeMeasure ι, P x := by
  have hp := cube_update_preserving p
  rw [←hp.map_eq,ae_map_iff hp.measurable.aemeasurable hm]
  exact (Measure.ae_prod_iff_ae_ae (hm.preimage hp.measurable)).mpr ha

omit [Fintype ι] [DecidableEq ι] in
private lemma cube_extension {X : (ι → ℝ) → ℝ} (hX : ContinuousOn X (cube ι)) :
    ∃ F : (ι → ℝ) → ℝ, Continuous F ∧ EqOn F X (cube ι) := by
  let c := fun x : ι → ℝ => fun i => max 0 (min (x i) 1)
  have hc : Continuous c := by unfold c; fun_prop
  have hr : ∀ x, c x ∈ cube ι := by
    intro x
    exact ⟨fun i => le_max_left _ _,fun i => max_le zero_le_one (min_le_right _ _)⟩
  refine ⟨X ∘ c,hX.comp_continuous hc hr,?_⟩
  intro x hx
  have e : c x = x := by
    funext i
    exact (congrArg (max (0:ℝ)) (min_eq_left (hx.2 i))).trans (max_eq_right (hx.1 i))
  exact congrArg X e

private lemma coord_control {F m : (ι → ℝ) → ℝ} (hF : Continuous F)
    (hm : MemLp m 2 (cubeMeasure ι)) (hn : ∀ x, 0 ≤ m x) (hmm : Measurable m)
    {s : Set (ι → ℝ)} (hs : ∀ᵐ x ∂cubeMeasure ι, x ∈ s)
    (hg : ∀ x ∈ s, ∀ y ∈ s, |F x - F y| ≤ dist x y * (m x + m y))
    (p : ι) :
    MemLp (fun x : ι → ℝ => deriv (fun u : ℝ => F (update x p u)) (x p)) 2 (cubeMeasure ι) ∧
    ∀ᵐ x ∂cubeMeasure ι, AbsolutelyContinuousOnInterval (fun u => F (update x p u)) 0 1 := by
  have hc : IsCompact (cube ι) := isCompact_Icc
  let _ : IsFiniteMeasure (cubeMeasure ι) := isFiniteMeasure_restrict.mpr hc.measure_lt_top.ne
  have hp := cube_update_preserving p
  have hi := hp.integrable_comp_of_integrable (hm.integrable (by norm_num))
  have ha := Measure.ae_ae_of_ae_prod (hp.quasiMeasurePreserving.ae hs)
  have hsl : ∀ᵐ x ∂cubeMeasure ι,
      AbsolutelyContinuousOnInterval (fun u => F (update x p u)) 0 1 ∧
      ∀ᵐ u ∂unitMeasure, |deriv (fun t => F (update x p t)) u| ≤ 2 * m (update x p u) := by
    filter_upwards [hi.prod_right_ae, ha] with x hmx hsx
    have hcf := hF.comp (contDiff_update (𝕜 := ℝ) 1 x p).continuous
    apply segment_control (f := F ∘ update x p) (m := m ∘ update x p)
      (s := (update x p) ⁻¹' s) hcf hmx (fun u => hn _) hsx
    intro u hu v hv
    exact (hg _ hu _ hv).trans
      (mul_le_mul_of_nonneg_right (update_dist x p u v) (add_nonneg (hn _) (hn _)))
  have hfm := partial_meas hF p
  have hdom : ∀ᵐ x ∂cubeMeasure ι,
      |deriv (fun u => F (update x p u)) (x p)| ≤ 2 * m x := by
    apply transfer_cube p (measurableSet_le hfm.abs (measurable_const.mul hmm))
    filter_upwards [hsl] with x hx
    simpa only [update_self,update_idem,Pi.mul_apply] using hx.2
  refine ⟨(hm.const_mul (2:ℝ)).mono hfm.aestronglyMeasurable ?_,hsl.mono fun x hx => hx.1⟩
  filter_upwards [hdom] with x hx
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  exact hx.trans (le_abs_self _)

lemma sliced_control {X M : (ι → ℝ) → ℝ} {S : Set (ι → ℝ)}
    (hX : ContinuousOn X (cube ι)) (hM : MemLp M 2 (cubeMeasure ι))
    (ha : ∀ᵐ x ∂cubeMeasure ι, x ∈ S)
    (h : ∀ x ∈ cube ι, x ∈ S → ∀ y ∈ cube ι, y ∈ S →
      |X x-X y| ≤ dist x y * (M x + M y)) (p : ι) :
    MemLp (fun x : ι → ℝ => deriv (fun u : ℝ => X (update x p u)) (x p)) 2 (cubeMeasure ι) ∧
    ∀ᵐ x ∂cubeMeasure ι, AbsolutelyContinuousOnInterval (fun u => X (update x p u)) 0 1 := by
  obtain ⟨F,hF,he⟩ := cube_extension hX
  let m := fun x => ‖hM.aestronglyMeasurable.mk M x‖
  let s := {x | x ∈ cube ι ∧ x ∈ S ∧ M x = hM.aestronglyMeasurable.mk M x}
  have hc : ∀ᵐ x ∂cubeMeasure ι, x ∈ cube ι := ae_restrict_mem measurableSet_Icc
  have hs : ∀ᵐ x ∂cubeMeasure ι, x ∈ s := hc.and (ha.and hM.aestronglyMeasurable.ae_eq_mk)
  have hg : ∀ x ∈ s, ∀ y ∈ s, |F x-F y| ≤ dist x y * (m x + m y) := by
    rintro x ⟨hx,hxs,ex⟩ y ⟨hy,hys,ey⟩
    rw [he hx, he hy]
    refine (h x hx hxs y hy hys).trans (mul_le_mul_of_nonneg_left ?_ dist_nonneg)
    unfold m
    rw [ex,ey,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add (le_abs_self _) (le_abs_self _)
  have hm : MemLp m 2 (cubeMeasure ι) := (hM.ae_eq hM.aestronglyMeasurable.ae_eq_mk).norm
  obtain ⟨h1,h2⟩ := coord_control hF hm (fun _ => norm_nonneg _)
    hM.aestronglyMeasurable.stronglyMeasurable_mk.measurable.norm hs hg p
  have heq : ∀ x ∈ cube ι, ∀ u ∈ unitSeg, F (update x p u) = X (update x p u) :=
    fun _ hx _ hu => he (update_cube hx p hu)
  have hint : ∀ᵐ x ∂cubeMeasure ι, x p ∈ Ioo (0:ℝ) 1 := by
    apply transfer_cube p (measurableSet_Ioo.preimage (measurable_pi_apply p))
    apply Eventually.of_forall
    intro x
    simp only [update_self]
    unfold unitMeasure unitSeg
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  constructor
  · apply h1.ae_eq
    filter_upwards [hc,hint] with x hx hi
    apply EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds hi.1 hi.2] with u hu
    exact heq x hx u (Ioo_subset_Icc_self hu)
  · filter_upwards [hc,h2] with x hx h2x
    apply h2x.congr
    rw [uIcc_of_le zero_le_one]
    exact fun u hu => heq x hx u hu

end Mesh12
