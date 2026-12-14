import Conjectures.Tfc.Tf005.P2MassCapModelCalculus

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Finite domination for the genuine moving-cap calculation

The moving tail is put on the fixed scalar interval (0,1). Its model
integrand and derivative are continuous on an actual compact parameter
rectangle, and that compactness proves the finite domination. The result
is a genuine derivative of a finite integral, not a presumed Leibniz
formula or physical Hessian. The next consumer restores the interval
length and cancels the moving-endpoint contribution by FTC.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

def capTailUnitIntegrand (N : ℕ) (R r a : ℝ) : ℝ :=
  let s := R + (r + 1 - R) * a
  s ^ N * capFormula N r s

def capTailUnitGradient (N : ℕ) (R r a : ℝ) : ℝ :=
  let s := R + (r + 1 - R) * a
  (N : ℝ) * s ^ (N - 1) * a * capFormula N r s + s ^ N *
    (capModelRadiusGradient N r s + capModelDistanceGradient N r s * a)

private theorem capFormula_joint_continuousOn (N : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => capFormula N z.1 z.2)
      {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} := by
  let U : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ 0 < z.2}
  have hp : ContinuousOn (fun z : ℝ × ℝ => capPlane z.1 z.2) U :=
    (((continuousOn_snd.pow 2).add (continuousOn_fst.pow 2)).sub continuousOn_const).div
      (continuousOn_const.mul continuousOn_snd)
      (fun z hz => mul_ne_zero two_ne_zero hz.2.ne')
  have hJ0 := (capPrimitive_continuous N).comp_continuousOn (continuousOn_snd.sub hp)
  have hJ1 := (capPrimitive_continuous N).comp_continuousOn
    (hp.div continuousOn_fst (fun z hz => hz.1.ne'))
  exact continuousOn_const.mul (hJ0.add ((continuousOn_fst.pow (N + 1)).mul hJ1))

private theorem capTailUnit_joint_continuousOn (N : ℕ) {R a b : ℝ}
    (hR : 0 < R) (ha : 0 < a) (haR : R < a + 1) :
    ContinuousOn (fun z : ℝ × ℝ => capTailUnitIntegrand N R z.1 z.2)
      (Icc a b ×ˢ Icc (0 : ℝ) 1) ∧
    ContinuousOn (fun z : ℝ × ℝ => capTailUnitGradient N R z.1 z.2)
      (Icc a b ×ˢ Icc (0 : ℝ) 1) := by
  let K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (0 : ℝ) 1
  let s : ℝ × ℝ → ℝ := fun z => R + (z.1 + 1 - R) * z.2
  have hs : ContinuousOn s K := by fun_prop
  have htheta : ContinuousOn (fun z : ℝ × ℝ => (z.1, s z)) K := continuousOn_fst.prodMk hs
  have hmap : MapsTo (fun z : ℝ × ℝ => (z.1, s z)) K
      {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} := by
    intro z hz
    have hr : 0 < z.1 := ha.trans_le hz.1.1
    have hL : 0 ≤ z.1 + 1 - R := by linarith [hz.1.1]
    have hs0 : 0 < s z := hR.trans_le (le_add_of_nonneg_right (mul_nonneg hL hz.2.1))
    exact ⟨hr, hs0⟩
  have hC := (capFormula_joint_continuousOn N).comp htheta hmap
  have hgr := (capModelGradients_continuousOn N).1.comp htheta hmap
  have hgd := (capModelGradients_continuousOn N).2.comp htheta hmap
  constructor
  · exact (hs.pow N).mul hC
  · exact (((continuousOn_const.mul (hs.pow (N - 1))).mul continuousOn_snd).mul hC).add
      ((hs.pow N).mul (hgr.add (hgd.mul continuousOn_snd)))

theorem capTailUnitIntegrand_hasDerivAt (N : ℕ) {R r a : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hupp : R < r + 1) (ha : a ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t => capTailUnitIntegrand N R t a) (capTailUnitGradient N R r a) r := by
  have hs0 : 0 < R + (r + 1 - R) * a :=
    hR.trans_le (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hupp.le) ha.1))
  have hs := (((hasDerivAt_id r).add_const 1).sub_const R).mul_const a |>.const_add R
  have hC := capFormula_hasDerivAt N (hasDerivAt_id r) hs hr.ne' hs0.ne'
  have h := (hs.pow N).mul hC
  apply h.congr_deriv
  dsimp only [capTailUnitGradient]
  simp only [id_eq, Pi.pow_apply, mul_one, one_mul]

private theorem fixedInterval_hasDerivAt {F G : ℝ × ℝ → ℝ} {a b x : ℝ}
    (hx : x ∈ Ioo a b)
    (hF : ContinuousOn F (Icc a b ×ˢ Icc (0 : ℝ) 1))
    (hG : ContinuousOn G (Icc a b ×ˢ Icc (0 : ℝ) 1))
    (hD : ∀ y ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo a b,
      HasDerivAt (fun u => F (u, y)) (G (t, y)) t) :
    HasDerivAt (fun t => ∫ y in Ioo (0 : ℝ) 1, F (t, y))
      (∫ y in Ioo (0 : ℝ) 1, G (x, y)) x := by
  let K := Icc a b ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn hG).isBounded.exists_norm_le
  have hFrow (t : ℝ) (ht : t ∈ Icc a b) :
      ContinuousOn (fun y => F (t, y)) (Icc (0 : ℝ) 1) :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨ht, hy⟩)
  have hGrow : ContinuousOn (fun y => G (x, y)) (Icc (0 : ℝ) 1) :=
    hG.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => ⟨⟨hx.1.le, hx.2.le⟩, hy⟩)
  have hBI : Integrable (fun _ : ℝ => C) (volume.restrict (Icc (0 : ℝ) 1)) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hFmeas : ∀ᶠ t in 𝓝 x,
      AEStronglyMeasurable (fun y => F (t, y)) (volume.restrict (Icc (0 : ℝ) 1)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    exact (hFrow t ⟨ht.1.le, ht.2.le⟩).aestronglyMeasurable measurableSet_Icc
  have hbound : ∀ᵐ y ∂volume.restrict (Icc (0 : ℝ) 1),
      ∀ t ∈ Ioo a b, ‖G (t, y)‖ ≤ C := by
    filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Icc] with y hy
    intro t ht
    exact hC _ ⟨(t, y), ⟨⟨ht.1.le, ht.2.le⟩, hy⟩, rfl⟩
  have hdiff : ∀ᵐ y ∂volume.restrict (Icc (0 : ℝ) 1),
      ∀ t ∈ Ioo a b, HasDerivAt (fun u => F (u, y)) (G (t, y)) t := by
    filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Icc] with y hy
    exact hD y hy
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds hx.1 hx.2)
    hFmeas (hFrow x ⟨hx.1.le, hx.2.le⟩).integrableOn_Icc
    (hGrow.aestronglyMeasurable measurableSet_Icc) hbound hBI hdiff).2
  simpa only [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo] using h

/-- Actual positive parameters pay every measurability, finiteness,
pointwise derivative and uniform domination required by differentiation. -/
theorem capTailUnitIntegral_hasDerivAt (N : ℕ) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hupp : R < r + 1) :
    HasDerivAt (fun t => ∫ a in Ioo (0 : ℝ) 1, capTailUnitIntegrand N R t a)
      (∫ a in Ioo (0 : ℝ) 1, capTailUnitGradient N R r a) r := by
  let e := min r (r + 1 - R) / 2
  let a := r - e
  let b := r + 1
  have he : 0 < e := div_pos (lt_min hr (sub_pos.mpr hupp)) two_pos
  have her : e ≤ r / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have heR : e ≤ (r + 1 - R) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have ha : 0 < a := by dsimp [a]; linarith
  have haR : R < a + 1 := by dsimp [a]; linarith
  have hx : r ∈ Ioo a b := by constructor <;> dsimp [a, b] <;> linarith
  have hc := capTailUnit_joint_continuousOn N (b := b) hR ha haR
  apply fixedInterval_hasDerivAt hx hc.1 hc.2
  intro y hy t ht
  exact capTailUnitIntegrand_hasDerivAt N hR (ha.trans ht.1) (by linarith [ht.1]) hy

end TfcTf000.P2Mass
