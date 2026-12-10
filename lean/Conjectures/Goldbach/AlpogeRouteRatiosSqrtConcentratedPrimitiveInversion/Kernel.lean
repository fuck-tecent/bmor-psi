import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.KernelEnvelope
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedSelectorMoments
/- Adapted from the public SqrtPrimitiveMellinInversion/KernelEnvelope in checkout 5d1da9ea.
   The comparison with the original weight applies on the positive integration axis. -/
namespace ConcentratedKernel
open Complex Real Set Filter MeasureTheory Metric
open scoped Topology Classical
noncomputable def selSinc (x : ℝ) : ℝ :=
  if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))

noncomputable def selW (x : ℝ) : ℂ :=
  ((x^64 * Real.exp (84 * (1 - x)) * (selSinc x) ^ 2 : ℝ) : ℂ)

noncomputable def Wfn (s t : ℂ) : ℂ :=
  Complex.Gamma (s + 1 / 2) * Complex.Gamma (t + 1 / 2) /
    Complex.Gamma (s + t + 1) * mellin selW (s + t + 1)

lemma selSinc_eq_sinc (x : ℝ) : selSinc x = Real.sinc (Real.pi * (x - 1)) := by
  by_cases hx : x = 1
  · subst hx
    simp [selSinc]
  · have harg : Real.pi * (x - 1) ≠ 0 := mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hx)
    simp [selSinc, hx, Real.sinc_of_ne_zero harg]

lemma ofReal_selW_re (x : ℝ) : ((selW x).re : ℂ) = selW x := by
  unfold selW
  rw [Complex.ofReal_re]

set_option maxRecDepth 6500 in
lemma selW_continuous : Continuous selW := by
  have heq : selW = fun x : ℝ =>
      ((x^64 * Real.exp (84 * (1 - x)) * Real.sinc (Real.pi * (x - 1)) ^ 2 : ℝ) : ℂ) := by
    funext x
    simp [selW, selSinc_eq_sinc]
  rw [heq]
  fun_prop

lemma selW_norm_le (x : ℝ) (hx : 0≤x) : ‖selW x‖ ≤ Real.exp (20*(1-x)) := by
  obtain ⟨h,_,_,_,_,_,_,_,_⟩ := Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedSelectorMoments
  have ht := h x hx
  have ho := Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.KernelEnvelope.selW_norm_le x
  change ‖((Real.exp (20*(1-x))*(selSinc x)^2:ℝ):ℂ)‖ ≤ _ at ho
  rw [Complex.norm_of_nonneg (by positivity)] at ho
  rw [selW,Complex.norm_of_nonneg (by positivity)]
  exact ht.2.trans ho

private lemma selW_top : selW =O[atTop] (fun x : ℝ => Real.exp (-20 * x)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.exp 20, ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  rw [Real.norm_eq_abs, Real.abs_exp]
  calc
    ‖selW x‖ ≤ Real.exp (20 * (1 - x)) := selW_norm_le x hx
    _ = Real.exp 20 * Real.exp (-20 * x) := by rw [← Real.exp_add]; congr 1; ring

private lemma selW_bot : selW =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ (-(0 : ℝ))) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.exp 20, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : 0 < x := hx
  simp only [neg_zero, Real.rpow_zero, Real.norm_eq_abs, abs_one, mul_one]
  exact (selW_norm_le x hx0.le).trans (Real.exp_le_exp.mpr (by linarith))

lemma selW_mellin_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (mellin selW) s :=
  mellin_differentiableAt_of_isBigO_rpow_exp (by norm_num : (0 : ℝ) < 20)
    (selW_continuous.locallyIntegrable.locallyIntegrableOn _) selW_top selW_bot hs

lemma selW_mellin_convergent {s : ℂ} (hs : 0 < s.re) : MellinConvergent selW s :=
  mellinConvergent_of_isBigO_rpow_exp (by norm_num : (0 : ℝ) < 20)
    (selW_continuous.locallyIntegrable.locallyIntegrableOn _) selW_top selW_bot hs

private lemma not_neg_nat_of_re_pos {z : ℂ} (hz : 0 < z.re) : ∀ m : ℕ, z ≠ -(m : ℂ) := by
  intro m hm
  have hre := congrArg Complex.re hm
  simp only [Complex.neg_re, Complex.natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

lemma Wfn_differentiableAt_left {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    DifferentiableAt ℂ (fun z : ℂ => Wfn z t) s := by
  unfold Wfn
  have hGs : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z + 1 / 2)) s :=
    (Complex.differentiableAt_Gamma _ (not_neg_nat_of_re_pos (by simp; linarith))).comp s
      (differentiableAt_id.add_const _)
  have hGst : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z + t + 1)) s :=
    (Complex.differentiableAt_Gamma _ (not_neg_nat_of_re_pos (by simp; linarith))).comp s
      ((differentiableAt_id.add_const _).add_const _)
  have hGne : Complex.Gamma (s + t + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hM : DifferentiableAt ℂ (fun z : ℂ => mellin selW (z + t + 1)) s :=
    (selW_mellin_diff (by simp; linarith)).comp s
      ((differentiableAt_id.add_const _).add_const _)
  exact ((hGs.mul_const _).div hGst hGne).mul hM

lemma Wfn_differentiableAt_right {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    DifferentiableAt ℂ (fun z : ℂ => Wfn s z) t := by
  unfold Wfn
  have hGt : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z + 1 / 2)) t :=
    (Complex.differentiableAt_Gamma _ (not_neg_nat_of_re_pos (by simp; linarith))).comp t
      (differentiableAt_id.add_const _)
  have hGst : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (s + z + 1)) t :=
    (Complex.differentiableAt_Gamma _ (not_neg_nat_of_re_pos (by simp; linarith))).comp t
      ((differentiableAt_id.const_add _).add_const _)
  have hGne : Complex.Gamma (s + t + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hM : DifferentiableAt ℂ (fun z : ℂ => mellin selW (s + z + 1)) t :=
    (selW_mellin_diff (by simp; linarith)).comp t
      ((differentiableAt_id.const_add _).add_const _)
  exact ((hGt.const_mul _).div hGst hGne).mul hM

lemma Wfn_continuous_on_lines {σ₁ σ₂ : ℝ} (h1 : 0 < σ₁) (h2 : 0 < σ₂) :
    Continuous (fun p : ℝ × ℝ =>
      Wfn ((σ₁ : ℂ) + (p.1 : ℂ) * I) ((σ₂ : ℂ) + (p.2 : ℂ) * I)) := by
  let s : ℝ × ℝ → ℂ := fun p => (σ₁ : ℂ) + (p.1 : ℂ) * I
  let t : ℝ × ℝ → ℂ := fun p => (σ₂ : ℂ) + (p.2 : ℂ) * I
  have hs_cont : Continuous s := by dsimp [s]; fun_prop
  have ht_cont : Continuous t := by dsimp [t]; fun_prop
  have hsum_cont : Continuous (fun p : ℝ × ℝ => s p + t p + 1) :=
    (hs_cont.add ht_cont).add continuous_const
  have hGs : Continuous (fun p : ℝ × ℝ => Complex.Gamma (s p + 1 / 2)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (Complex.differentiableAt_Gamma _ (not_neg_nat_of_re_pos (by simp [s]; linarith))).continuousAt.comp
        (hs_cont.add continuous_const).continuousAt
  have hGt : Continuous (fun p : ℝ × ℝ => Complex.Gamma (t p + 1 / 2)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (Complex.differentiableAt_Gamma _ (not_neg_nat_of_re_pos (by simp [t]; linarith))).continuousAt.comp
        (ht_cont.add continuous_const).continuousAt
  have hGst : Continuous (fun p : ℝ × ℝ => Complex.Gamma (s p + t p + 1)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (Complex.differentiableAt_Gamma _ (not_neg_nat_of_re_pos (by simp [s, t]; linarith))).continuousAt.comp
        hsum_cont.continuousAt
  have hM : Continuous (fun p : ℝ × ℝ => mellin selW (s p + t p + 1)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (selW_mellin_diff (by simp [s, t]; linarith)).continuousAt.comp hsum_cont.continuousAt
  have hne : ∀ p : ℝ × ℝ, Complex.Gamma (s p + t p + 1) ≠ 0 := fun p =>
    Complex.Gamma_ne_zero_of_re_pos (by simp [s, t]; linarith)
  exact ((hGs.mul hGt).div hGst hne).mul hM

lemma poly_factor_exp_le (y : ℝ) :
    Real.sqrt (1 + |y| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |y|) * Real.exp (-(1 / 4) * |y|) ≤ 96 := by
  set r : ℝ := |y|
  have hr : 0 ≤ r := abs_nonneg y
  have hsq1 : Real.sqrt (1 + r ^ 2) ≤ 1 + r := by
    calc
      Real.sqrt (1 + r ^ 2) ≤ Real.sqrt ((1 + r) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 + r := Real.sqrt_sq (by linarith)
  have hsq2 : Real.sqrt (1 + 2 * Real.pi * r) ≤ 3 * (1 + r) := by
    calc
      Real.sqrt (1 + 2 * Real.pi * r) ≤ Real.sqrt ((3 * (1 + r)) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [Real.pi_lt_four])
      _ = 3 * (1 + r) := Real.sqrt_sq (by linarith)
  have hexp_ge : 1 + r / 4 + (r / 4) ^ 2 / 2 ≤ Real.exp (r / 4) := by
    have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ r / 4) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  have hquad : (1 + r) ^ 2 * Real.exp (-(1 / 4) * r) ≤ 32 := by
    have hpos : 0 < Real.exp (r / 4) := Real.exp_pos _
    rw [show -(1 / 4) * r = -(r / 4) by ring, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
    nlinarith
  calc
    Real.sqrt (1 + r ^ 2) * Real.sqrt (1 + 2 * Real.pi * r) * Real.exp (-(1 / 4) * r)
        ≤ ((1 + r) * (3 * (1 + r))) * Real.exp (-(1 / 4) * r) := by gcongr
    _ = 3 * ((1 + r) ^ 2 * Real.exp (-(1 / 4) * r)) := by ring
    _ ≤ 3 * 32 := by gcongr
    _ = 96 := by norm_num

noncomputable def WConst : ℝ := Real.exp 84*96^2*(256:ℝ)^64
lemma WConst_pos : 0<WConst := by unfold WConst; positivity
class Decay : Prop where
  bound {s t : ℂ} (hs0 : 1/2 ≤ s.re) (hs1 : s.re≤3/2) (ht0 : 1/2 ≤ t.re) (ht1 : t.re≤3/2) :
    ‖Wfn s t‖ ≤ WConst*Real.exp (-(1/2)*|s.im|)*Real.exp (-(1/2)*|t.im|)

end ConcentratedKernel
