import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.StratumScale

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline

def markIntegral (R : ℝ) (F : ℝ → ℝ≥0∞) := ∫⁻ v in Ioo 0 R, ENNReal.ofReal v⁻¹*F v

theorem markIntegral_scale {e : ℝ} (he : 0 < e) (R : ℝ) (F : ℝ → ℝ≥0∞) :
    markIntegral (e*R) F = markIntegral R (fun x ↦ F (e*x)) := by
  let J := (Ioo 0 (e*R)).indicator (fun v ↦ ENNReal.ofReal v⁻¹*F v)
  have hm := lintegral_map_equiv (μ := (volume : Measure ℝ)) J (MeasurableEquiv.mulLeft₀ e he.ne')
  change (∫⁻ x, J x ∂Measure.map (fun x : ℝ ↦ e • x) volume) = ∫⁻ x, J (e*x) at hm
  rw [Measure.map_addHaar_smul _ he.ne',Module.finrank_self,pow_one,abs_of_pos (inv_pos.mpr he),
    lintegral_smul_measure] at hm
  have ht : (∫⁻ x, J x) = markIntegral (e*R) F := lintegral_indicator measurableSet_Ioo _
  have hJ (x : ℝ) : J (e*x) = ENNReal.ofReal e⁻¹*
      (Ioo 0 R).indicator (fun y ↦ ENNReal.ofReal y⁻¹*F (e*y)) x := by
    have eqv : e*x ∈ Ioo 0 (e*R) ↔ x ∈ Ioo 0 R := by simp [Set.mem_Ioo,he]
    by_cases hx : x ∈ Ioo 0 R
    · simp only [J,Set.indicator_of_mem (eqv.mpr hx),Set.indicator_of_mem hx,mul_inv_rev]
      rw [mul_comm x⁻¹ e⁻¹,ENNReal.ofReal_mul (inv_nonneg.mpr he.le),mul_assoc]
    · simp [J,Set.indicator_of_notMem hx,Set.indicator_of_notMem (fun h ↦ hx (eqv.mp h))]
  simp_rw [hJ] at hm
  rw [ht,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_indicator measurableSet_Ioo] at hm
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr he)) ENNReal.ofReal_ne_top).mp hm

theorem markIntegral_mono {R : ℝ} {F G : ℝ → ℝ≥0∞} (h : ∀ x ∈ Ioo 0 R, F x ≤ G x) :
    markIntegral R F ≤ markIntegral R G := by
  apply setLIntegral_mono' measurableSet_Ioo
  intro x hx
  exact mul_le_mul_right (h x hx) _

theorem markIntegral_real {R : ℝ} (F : ℝ → ℝ) (hn : ∀ x ∈ Ioo 0 R, 0 ≤ F x)
    (hi : IntegrableOn (fun x ↦ F x/x) (Ioo 0 R)) :
    markIntegral R (fun x ↦ ENNReal.ofReal (F x)) = ENNReal.ofReal (∫ x in Ioo 0 R, F x/x) := by
  have hh : ∀ᵐ x ∂volume.restrict (Ioo 0 R), 0 ≤ F x/x :=
    (ae_restrict_mem measurableSet_Ioo).mono (fun x hx ↦ div_nonneg (hn x hx) hx.1.le)
  rw [ofReal_integral_eq_lintegral_ofReal hi hh]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro x hx
  change ENNReal.ofReal x⁻¹*ENNReal.ofReal (F x) = ENNReal.ofReal (F x/x)
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hx.1.le),div_eq_inv_mul]

namespace Fit

def floorEstimate : Prop :=
  ∀ (m : ℕ) (R s : ℝ) (F : ℝ → ℝ), 499/500 ≤ R → R ≤ 1 → 0 < s → s ≤ 5 →
    intervalTest (physical F) (R/2-width R) (R/2+width R) → reflects m R (physical F) →
      floorTotal (eps*s) R (physical F) ≤ ENNReal.ofReal (weightBound s F)

theorem ordered_floor (h : floorEstimate) :
    floorTotal 0 1 profile ≤ ENNReal.ofReal (weightBound 5 B) +
      markIntegral 5 (fun x ↦ ENNReal.ofReal (weightBound 5 (stepDiff x B))) +
      markIntegral 5 (fun s ↦ markIntegral s (fun x ↦ ENNReal.ofReal (weightBound s (stepDiff x (stepDiff s B))))) := by
  let W := eps*5
  have hW : W = 1/1000 := by norm_num [W,eps]
  have h₀ := floorTotal_two_small (W := W) (by rw [hW]; norm_num) (by rw [hW]; norm_num)
    profile_contDiff.continuous.measurable
  have htest : intervalTest (physical B) ((1:ℝ)/2-width 1) ((1:ℝ)/2+width 1) := profile_test
  have hprof : reflects 0 1 (physical B) := profile_reflects
  have none := h 0 1 5 B (by norm_num) le_rfl (by norm_num) le_rfl htest hprof
  let L := fun v ↦ floorTotal W (1-v) (stepDiff v profile)
  let M := fun w v ↦ floorTotal w (1-v-w) (stepDiff w (stepDiff v profile))
  have he : (∫⁻ w in Ioo 0 W, ∫⁻ v in Ioo 0 w, ENNReal.ofReal v⁻¹*ENNReal.ofReal w⁻¹*M w v) =
    markIntegral W (fun w ↦ markIntegral w (M w)) := by
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro w _
    change (∫⁻ v in Ioo 0 w, ENNReal.ofReal v⁻¹ * ENNReal.ofReal w⁻¹ * M w v) =
      ENNReal.ofReal w⁻¹ * ∫⁻ v in Ioo 0 w, ENNReal.ofReal v⁻¹ * M w v
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro v
    ring
  apply h₀.trans
  change floorTotal W 1 profile+markIntegral W L+_ ≤ _
  rw [he]
  apply add_le_add (add_le_add none ?_) ?_
  · rw [show W = eps*5 from rfl,markIntegral_scale eps_pos]
    apply markIntegral_mono
    intro x hx
    have hv₀ := mul_nonneg eps_pos.le hx.1.le
    have hv₁ := mul_le_mul_of_nonneg_left hx.2.le eps_pos.le
    have hs := test_step htest hprof hv₀
    rw [physical_step] at hs
    change floorTotal (eps*5) (1-eps*x) (stepDiff (eps*x) (physical B)) ≤ _
    rw [physical_step]
    exact h 1 _ 5 _ (by norm_num [eps] at hv₁ ⊢; linarith) (by linarith) (by norm_num) le_rfl hs.1 hs.2
  · rw [show W = eps*5 from rfl,markIntegral_scale eps_pos]
    apply markIntegral_mono
    intro s hs
    rw [markIntegral_scale eps_pos]
    apply markIntegral_mono
    intro x hx
    have hxp := mul_nonneg eps_pos.le hx.1.le
    have hsp := mul_nonneg eps_pos.le hs.1.le
    have hvx := mul_le_mul_of_nonneg_left (hx.2.le.trans hs.2.le) eps_pos.le
    have hvs := mul_le_mul_of_nonneg_left hs.2.le eps_pos.le
    have h₁ := test_step htest hprof hxp
    have h₂ := test_step h₁.1 h₁.2 hsp
    rw [physical_step,physical_step,step_comm B s x] at h₂
    change floorTotal (eps*s) (1-eps*x-eps*s) (stepDiff (eps*s) (stepDiff (eps*x) (physical B))) ≤ _
    rw [physical_step,physical_step,step_comm B s x]
    exact h 2 _ s _ (by norm_num [eps] at hvx hvs ⊢; linarith) (by linarith)
      hs.1 hs.2.le h₂.1 h₂.2

end Fit
end AquilaSpline
