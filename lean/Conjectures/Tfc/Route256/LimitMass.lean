import Conjectures.Tfc.Route256.Coercivity
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace GroundTilt
open RedRadius TfcRoute251
private lemma fatou_ofReal_liminf {f : ℕ → X → ℝ} {g : X → ℝ}
    (hf_m : ∀ k, Measurable (f k)) (hf_nn : ∀ k x, 0 ≤ f k x)
    (hg_m : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : ∀ k, Integrable (f k) μ)
    (hconv : ∀ᵐ x ∂μ, Tendsto (fun k => f k x) atTop (nhds (g x)))
    {B : ℝ} (_hB : 0 ≤ B) (hbdd : ∀ k, ∫ x : X, f k x ≤ B) :
    Integrable g μ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, (∫ x : X, g x) - ε ≤ ∫ x : X, f k x := by
  have hfatou : ∫⁻ x : X, ENNReal.ofReal (g x) ∂μ ≤
      liminf (fun k => ∫⁻ x : X, ENNReal.ofReal (f k x) ∂μ) atTop := by
    have hpt : ∀ᵐ x ∂μ, ENNReal.ofReal (g x) = liminf (fun k => ENNReal.ofReal (f k x)) atTop := by
      filter_upwards [hconv] with x hx
      have ht : Tendsto (fun k => ENNReal.ofReal (f k x)) atTop (nhds (ENNReal.ofReal (g x))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx
      exact ht.liminf_eq.symm
    calc ∫⁻ x : X, ENNReal.ofReal (g x) ∂μ
        = ∫⁻ x : X, liminf (fun k => ENNReal.ofReal (f k x)) atTop ∂μ := lintegral_congr_ae hpt
      _ ≤ liminf (fun k => ∫⁻ x : X, ENNReal.ofReal (f k x) ∂μ) atTop :=
          lintegral_liminf_le fun k => ENNReal.continuous_ofReal.measurable.comp (hf_m k)
  have hlint_eq : ∀ k, ∫⁻ x : X, ENNReal.ofReal (f k x) ∂μ = ENNReal.ofReal (∫ x : X, f k x) :=
    fun k => (ofReal_integral_eq_lintegral_ofReal (hf_int k) (Eventually.of_forall (hf_nn k))).symm
  simp_rw [hlint_eq] at hfatou
  have hliminf_le : liminf (fun k => ENNReal.ofReal (∫ x : X, f k x)) atTop ≤ ENNReal.ofReal B := by
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun k => ENNReal.ofReal_le_ofReal (hbdd k))
  have hg_lt : ∫⁻ x : X, ENNReal.ofReal (g x) ∂μ < ⊤ :=
    (hfatou.trans hliminf_le).trans_lt ENNReal.ofReal_lt_top
  have hg_int : Integrable g μ := by
    refine ⟨hg_m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg_nn)]
    exact hg_lt
  refine ⟨hg_int, fun ε hε => ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nn)] at hfatou
  by_cases hneg : (∫ x : X, g x) - ε ≤ 0
  · exact Eventually.of_forall fun k => hneg.trans (integral_nonneg (hf_nn k))
  · push Not at hneg
    have hlt : ENNReal.ofReal ((∫ x : X, g x) - ε) < ENNReal.ofReal (∫ x : X, g x) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    have hev : ∀ᶠ k in atTop, ENNReal.ofReal ((∫ x : X, g x) - ε) < ENNReal.ofReal (∫ x : X, f k x) :=
      eventually_lt_of_lt_liminf (hlt.trans_le hfatou)
    filter_upwards [hev] with k hk
    have hfk_pos : 0 < ∫ x : X, f k x := by
      by_contra h0; push Not at h0
      have hzero : ENNReal.ofReal (∫ x : X, f k x) = 0 := ENNReal.ofReal_eq_zero.mpr h0
      rw [hzero] at hk; exact not_lt_bot hk
    exact ((ENNReal.ofReal_lt_ofReal_iff hfk_pos).mp hk).le

theorem limit_mass {w : ℕ → X3 → ℝ} {u : X3 → ℝ} (hm : ∀ j, Measurable (w j)) (mu : Measurable u)
    (hw : ∀ j, TfcTf000.AdmissibleFunction params (w j))
    (hae : ∀ᵐ x ∂volume, Tendsto (fun j => w j x) atTop (𝓝 (u x)))
    {B : ℝ} (hB : 0 < B) (b2 : ∀ j, mass2 (w j) ≤ B) (b4 : ∀ j, massQ 4 (w j) ≤ B)
    {L : ℝ} (hl : Tendsto (fun j => TfcRoute251.CFun (w j)) atTop (𝓝 L)) :
    TfcTf000.AdmissibleFunction params u ∧ TfcRoute251.CFun u ≤ L := by
  have hF2 := fatou_ofReal_liminf (fun j => (continuous_abs.measurable.comp (hm j)).pow_const (2:ℕ))
    (fun j x => sq_nonneg _) ((continuous_abs.measurable.comp mu).pow_const (2:ℕ)) (fun x => sq_nonneg _)
    (fun j => integrable_sq_of_memLp (hw j).1)
    (hae.mono (fun x hx => (continuous_abs.continuousAt.tendsto.comp hx).pow 2)) hB.le b2
  have hF4 := fatou_ofReal_liminf (fun j => (continuous_abs.measurable.comp (hm j)).pow_const (4:ℝ))
    (fun j x => Real.rpow_nonneg (abs_nonneg _) _) ((continuous_abs.measurable.comp mu).pow_const (4:ℝ))
    (fun x => Real.rpow_nonneg (abs_nonneg _) _) (fun j => integrable_rpow_of_memLp (by norm_num : (0:ℝ)<4) (hw j).2)
    (hae.mono (fun x hx => ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 4)).comp continuous_abs).continuousAt.tendsto.comp hx)) hB.le b4
  have hu2 : MemLp u 2 volume := (memLp_two_iff_integrable_sq mu.aestronglyMeasurable).mpr (by simpa only [Function.comp_apply,sq_abs] using hF2.1)
  refine ⟨⟨hu2,memLp_of_integrable_rpow (by norm_num : (0:ℝ)<4) mu.aestronglyMeasurable hF4.1⟩,?_⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  have hev : ∀ᶠ j in atTop, TfcRoute251.CFun u - ε ≤ TfcRoute251.CFun (w j) := by
    filter_upwards [hF2.2 ε hε,hF4.2 ε hε] with j hj hk
    unfold TfcRoute251.CFun
    simp only [Function.comp_apply] at hj hk
    linarith
  linarith [ge_of_tendsto hl hev]
end GroundTilt
