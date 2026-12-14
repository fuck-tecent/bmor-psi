import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.LandauBoundary

/-! Reduction of the one-sided bound on D to a nonnegative Mellin integrand. -/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology
namespace CesOsc
namespace Landau

private def model (C t : ℝ) := C * t ^ (-(1 : ℝ) / 2)

private theorem model_cont (C : ℝ) : ContinuousOn (model C) (Ioi 0) := by
  exact continuousOn_const.mul
    (continuousOn_id.rpow_const (fun t ht ↦ Or.inl (show 0 < t from ht).ne'))

private theorem model_good (C : ℝ) (z : ℂ) (hz : 1 / 2 < z.re) : good01 (model C) z := by
  have hi : IntegrableOn (fun t : ℝ ↦ t ^ ((z.re - 1) + -(1 : ℝ) / 2)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  change Integrable (ker (model C) z) (volume.restrict (Ioc 0 1))
  refine (Integrable.const_mul hi |C|).mono' (ker_meas (model_cont C) z) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [norm_ker _ _ ht.1, model, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht.1 _),
    Real.rpow_add ht.1]
  exact le_of_eq (by ring)

private theorem exists_model {s : ℝ} (hl : lowerD s) (hD : ContinuousOn D (Ioi 0)) :
    ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, s * D t ≤ model C t := by
  obtain ⟨C,hC,hnear⟩ := hl
  obtain ⟨u,hu,hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnear
  have hc : ContinuousOn (fun t ↦ s * D t) (Icc u 1) :=
    continuousOn_const.mul (hD.mono fun _ ht ↦ lt_of_lt_of_le (show 0 < u from hu) ht.1)
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨max C B, fun t ht ↦ ?_⟩
  rcases lt_or_ge t u with htu | htu
  · exact (show s * D t ≤ model C t from hsmall ⟨ht.1,htu⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left C B) (Real.rpow_nonneg ht.1.le _))
  have h1 : 1 ≤ t ^ (-(1 : ℝ) / 2) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2 (by norm_num)
  have hm : s * D t ≤ B := hB ⟨t,⟨htu,ht.2⟩,rfl⟩
  exact (hm.trans (le_max_right C B)).trans
    (le_mul_of_one_le_right (hC.le.trans (le_max_left C B)) h1)

private theorem ker_scale (s : ℝ) (g : ℝ → ℝ) (z : ℂ) :
    ker (fun t ↦ s * g t) z = fun t ↦ (s : ℂ) * ker g z t := by
  funext t
  simp only [ker, Complex.ofReal_mul]
  ring

private theorem ker_sub (f g : ℝ → ℝ) (z : ℂ) :
    ker (fun t ↦ f t - g t) z = fun t ↦ ker f z t - ker g z t := by
  funext t
  simp only [ker, Complex.ofReal_sub, mul_sub]

private theorem good_scale {g : ℝ → ℝ} {z : ℂ} (s : ℝ) (h : good01 g z) :
    good01 (fun t ↦ s * g t) z := by
  change Integrable (ker _ _) _
  rw [ker_scale]
  exact Integrable.const_mul h _

private theorem good_sub {f g : ℝ → ℝ} {z : ℂ} (hf : good01 f z) (hg : good01 g z) :
    good01 (fun t ↦ f t - g t) z := by
  change Integrable (ker _ _) _
  rw [ker_sub]
  exact Integrable.sub hf hg

private theorem mell_sub_scale {f g : ℝ → ℝ} {z : ℂ} (s : ℝ) (hf : good01 f z)
    (hg : good01 g z) :
    mell01 (fun t ↦ f t - s * g t) z = mell01 f z - (s : ℂ) * mell01 g z := by
  change (∫ t in Ioc (0 : ℝ) 1, ker (fun t ↦ f t - s * g t) z t) = _
  rw [ker_sub, integral_sub (show Integrable (ker f z) _ from hf)
    (show Integrable (ker (fun t ↦ s * g t) z) _ from good_scale s hg), ker_scale,
    integral_const_mul]
  rfl

end Landau

open Landau in
theorem good01_D_of_landau {s : ℝ} (hs : s = 1 ∨ s = -1) (hl : lowerD s)
    (hD : ContinuousOn D (Ioi 0)) (F : ℂ → ℂ)
    (hF : ∀ x : ℝ, 1 / 2 < x → AnalyticAt ℂ F (x : ℂ))
    (hgood : ∀ z : ℂ, 1 < z.re → good01 D z)
    (heq : ∀ z : ℂ, 1 < z.re → F z = mell01 D z)
    {z : ℂ} (hz : 1 / 2 < z.re) : good01 D z := by
  obtain ⟨C,hC⟩ := exists_model hl hD
  let g (t : ℝ) := model C t - s * D t
  let G (w : ℂ) := mell01 (model C) w - (s : ℂ) * F w
  have hc : ContinuousOn g (Ioi 0) :=
    (model_cont C).sub (continuousOn_const.mul hD)
  have hp : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ g t := fun t ht ↦ sub_nonneg.mpr (hC t ht)
  have hG : ∀ x : ℝ, 1 / 2 < x → AnalyticAt ℂ G (x : ℂ) :=
    fun x hx ↦ (analyticAt_mell01 (model_cont C) (model_good C) (z := (x : ℂ)) hx).sub
      (analyticAt_const.mul (hF x hx))
  have hg : ∀ w : ℂ, 1 < w.re → good01 g w := fun w hw ↦
    good_sub (model_good C w (by linarith)) (good_scale s (hgood w hw))
  have hGeq : ∀ w : ℂ, 1 < w.re → G w = mell01 g w := by
    intro w hw
    unfold G g
    rw [heq w hw, mell_sub_scale s (model_good C w (by linarith)) (hgood w hw)]
  have hg' := good_nonneg hc hp hG hg hGeq hz
  have hrec : (fun t ↦ s * (model C t - g t)) = D := by
    funext t
    rcases hs with rfl | rfl <;> unfold g <;> ring
  rw [← hrec]
  exact good_scale s (good_sub (model_good C z hz) hg')

end CesOsc
