import Conjectures.TriangleLogSaving.SM12.Update

noncomputable section
namespace Mesh12
open MeasureTheory Set Function Filter Topology intervalIntegral

private lemma m_subint {m : ℝ → ℝ} (hm : IntervalIntegrable m volume 0 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    IntervalIntegrable m volume a b := by
  apply hm.mono_set
  rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
  exact Icc_subset_Icc ha hb

private lemma local_gap {f m : ℝ → ℝ} (hf : Continuous f)
    (hm : IntervalIntegrable m volume 0 1) (hn : ∀ t, 0 ≤ m t)
    {s : Set ℝ} (hs : ∀ᵐ t ∂unitMeasure, t ∈ s)
    (hg : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ |x - y| * (m x + m y))
    {a b d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hd : 0 < d) (hd' : d < b - a) :
    |∫ x in a..b-d, f (x+d) - f x| ≤ d * (2 * ∫ x in a..b, m x) := by
  have hab : a ≤ b - d := by linarith
  have hmd : IntervalIntegrable (fun x => m (x+d)) volume a (b-d) := by
    have k := (m_subint hm (show 0 ≤ a+d by linarith) hb (by linarith)).comp_add_right d
    rwa [add_sub_cancel_right] at k
  have hmb := m_subint hm ha (show b-d ≤ 1 by linarith) hab
  have hfi : IntervalIntegrable (fun x => f (x+d)-f x) volume a (b-d) :=
    ((hf.comp (continuous_id.add continuous_const)).sub hf).intervalIntegrable _ _
  have ht := (ae_restrict_iff' measurableSet_Icc).mp hs
  have hu := (measurePreserving_add_right volume d).quasiMeasurePreserving.ae ht
  have hl : (fun x => |f (x+d) - f x|) ≤ᵐ[volume.restrict (Icc a (b-d))]
      (fun x => d * (m (x+d) + m x)) := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [ht, hu] with x hx hxx h
    rcases h with ⟨h1,h2⟩
    have k := hg (x+d) (hxx ⟨by linarith,by linarith⟩) x (hx ⟨by linarith,by linarith⟩)
    rwa [add_sub_cancel_left,abs_of_pos hd] at k
  refine (abs_integral_le_integral_abs hab).trans
    ((integral_mono_ae_restrict hab hfi.abs ((hmd.add hmb).const_mul d) hl).trans ?_)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hmd hmb,integral_comp_add_right,sub_add_cancel,two_mul]
  have hi := m_subint hm ha hb (a := a) (b := b) (by linarith)
  have hp : 0 ≤ᵐ[volume.restrict (Ioc a b)] m := Eventually.of_forall hn
  exact mul_le_mul_of_nonneg_left (add_le_add
    (integral_mono_interval (by linarith) (by linarith) le_rfl hp hi)
    (integral_mono_interval le_rfl hab (by linarith) hp hi)) hd.le

private lemma seg_gap {f m : ℝ → ℝ} (hf : Continuous f)
    (hm : IntervalIntegrable m volume 0 1) (hn : ∀ t, 0 ≤ m t)
    {s : Set ℝ} (hs : ∀ᵐ t ∂unitMeasure, t ∈ s)
    (hg : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ |x - y| * (m x + m y))
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    dist (f a) (f b) ≤ 2 * ∫ x in a..b, m x := by
  let F := fun u => ∫ x in (0:ℝ)..u, f x
  have hF : ∀ u, HasDerivAt F (f u) u := fun u =>
    integral_hasDerivAt_right (hf.intervalIntegrable _ _) (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hadd : HasDerivAt (fun t : ℝ => a + t) 1 0 := (hasDerivAt_id' _).const_add a
  have hsub : HasDerivAt (fun t : ℝ => b - t) (-1) 0 := (hasDerivAt_id' _).const_sub b
  have h := ((hF a).comp_of_eq 0 hadd (add_zero _).symm).add
    ((hF b).comp_of_eq 0 hsub (sub_zero _).symm)
  simp only [mul_one, mul_neg, ←sub_eq_add_neg] at h
  rw [Real.dist_eq]
  apply le_of_tendsto h.tendsto_slope_zero_right.abs
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hab))]
    with d hd hd'
  change 0 < d at hd
  change d < b-a at hd'
  have g := local_gap hf hm hn hs hg ha hb hd hd'
  have hfd : IntervalIntegrable (fun x => f (x+d)) volume a (b-d) :=
    (hf.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hfd (hf.intervalIntegrable _ _), integral_comp_add_right,sub_add_cancel] at g
  have i1 := integral_add_adjacent_intervals (hf.intervalIntegrable (μ := volume) 0 (a+d))
    (hf.intervalIntegrable (a+d) b)
  have i2 := integral_add_adjacent_intervals (hf.intervalIntegrable (μ := volume) 0 a)
    (hf.intervalIntegrable a (b-d))
  have hh : (F (a+d)+F (b-d)) - (F a+F b) =
      -((∫ x in a+d..b, f x) - (∫ x in a..b-d, f x)) := by
    unfold F
    linarith
  simp only [Pi.add_apply, comp_apply, zero_add, add_zero, sub_zero, smul_eq_mul,hh,
    abs_mul,abs_inv,abs_of_pos hd,abs_neg]
  exact (inv_mul_le_iff₀ hd).mpr g

theorem segment_control {f m : ℝ → ℝ} (hf : Continuous f)
    (hmi : Integrable m unitMeasure) (hn : ∀ t, 0 ≤ m t)
    {s : Set ℝ} (hs : ∀ᵐ t ∂unitMeasure, t ∈ s)
    (hg : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ |x - y| * (m x + m y)) :
    AbsolutelyContinuousOnInterval f 0 1 ∧
    ∀ᵐ x ∂unitMeasure, |deriv f x| ≤ 2 * m x := by
  have hm : IntervalIntegrable m volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hmi
  let A := fun u => 2 * ∫ t in (0:ℝ)..u, m t
  have hab : ∀ a ∈ unitSeg, ∀ b ∈ unitSeg, a < b → dist (f a) (f b) ≤ dist (A a) (A b) := by
    intro a ha b hb h
    refine (seg_gap hf hm hn hs hg ha.1 hb.2 h).trans ?_
    have hma := m_subint hm le_rfl ha.2 ha.1
    have hmb := m_subint hm ha.1 hb.2 h.le
    rw [dist_comm,Real.dist_eq]
    unfold A
    rw [←integral_add_adjacent_intervals hma hmb,mul_add,add_sub_cancel_left]
    exact le_abs_self _
  have hxy : ∀ a ∈ unitSeg, ∀ b ∈ unitSeg, dist (f a) (f b) ≤ dist (A a) (A b) := by
    intro a ha b hb
    rcases lt_trichotomy a b with h|h|h
    · exact hab a ha b hb h
    · subst b; simp
    · rw [dist_comm,dist_comm (A a)]; exact hab b hb a ha h
  have hz : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := left_mem_uIcc
  have hA : AbsolutelyContinuousOnInterval A 0 1 :=
    (hm.absolutelyContinuousOnInterval_intervalIntegral hz).const_mul 2
  have ac : AbsolutelyContinuousOnInterval f 0 1 := by
    rw [absolutelyContinuousOnInterval_iff] at hA ⊢
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := hA ε hε
    refine ⟨δ,hδ,fun E hE hsum => lt_of_le_of_lt ?_ (h E hE hsum)⟩
    apply Finset.sum_le_sum
    intro i hi
    have u := hE.1 i hi
    rw [uIcc_of_le zero_le_one] at u
    exact hxy _ u.1 _ u.2
  refine ⟨ac,?_⟩
  unfold unitMeasure unitSeg
  rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ac.ae_differentiableAt, hm.ae_hasDerivAt_integral] with x hdx hmx hx
  have hu : x ∈ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]
    exact Ioo_subset_Icc_self hx
  have hD : HasDerivAt A (2 * m x) x := (hmx hu 0 hz).const_mul 2
  have hn' := hD.tendsto_slope_zero_right.abs
  rw [abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hn x))] at hn'
  apply le_of_tendsto_of_tendsto (hdx hu).hasDerivAt.tendsto_slope_zero_right.abs hn'
  have hv : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1-x :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hx.2))
  filter_upwards [self_mem_nhdsWithin, hv] with t ht ht'
  change 0 < t at ht
  have hxt := hxy (x+t) ⟨add_nonneg hx.1.le ht.le,by linarith⟩ x (Ioo_subset_Icc_self hx)
  simp only [smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using hxt) (abs_nonneg _)

end Mesh12
