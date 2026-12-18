import Mathlib
import Conjectures.Cuts.Refutea4e3b8f343263e40317313c5.Setup
import Conjectures.Cuts.Refutea4e3b8f343263e40317313c5.Fresnel
import Conjectures.Cuts.Refutea4e3b8f343263e40317313c5.Counterexample
import Conjectures.Cuts.Refutea4e3b8f343263e40317313c5.StationaryPhase

namespace Conjectures.Cuts.RefuteSI13V2

lemma integral_w0_pos : 0 < ∫ t : ℝ, w0 t := by
  have hsupp : Function.support w0 ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    by_contra hnot
    have hnotoo : x ∉ Set.Ioo (0 : ℝ) 1 := fun h => hnot ⟨le_of_lt h.1, le_of_lt h.2⟩
    exact hx (w0_zero_outside hnotoo)
  have hint : MeasureTheory.Integrable w0 :=
    (w0_smooth 0).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp)
  exact (MeasureTheory.integral_pos_iff_support_of_nonneg w0_nonneg hint).mpr
    (by
      have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Function.support w0 :=
        fun x hx => ne_of_gt (w0_pos_Ioo hx)
      have hpos : (0 : ENNReal) < MeasureTheory.volume (Set.Ioo (0 : ℝ) 1) := by
        rw [Real.volume_Ioo]; norm_num
      exact lt_of_lt_of_le hpos (MeasureTheory.measure_mono hsub))

lemma integral_w0_le_one : ∫ t : ℝ, w0 t ≤ 1 := by
  have hsupp : Function.support w0 ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    by_contra hnot
    have hnotoo : x ∉ Set.Ioo (0 : ℝ) 1 := fun h => hnot ⟨le_of_lt h.1, le_of_lt h.2⟩
    exact hx (w0_zero_outside hnotoo)
  have heq : ∫ t : ℝ, w0 t = ∫ t in (0 : ℝ)..1, w0 t := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    symm
    apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    apply w0_zero_outside
    intro hoo
    exact hx ⟨hoo.1, le_of_lt hoo.2⟩
  rw [heq]
  have hle : ∫ t in (0 : ℝ)..1, w0 t ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((w0_smooth 0).continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
      intervalIntegrable_const
    intro x _; exact w0_le_one x
  simpa using hle

lemma A_ctr_eq (X : ℝ) (hX : 0 < X) :
    (∫ y : ℝ, w0 ((y - u_ctr X) / T_ctr X)) = T_ctr X * ∫ t : ℝ, w0 t := by
  have hT : 0 < T_ctr X := T_ctr_pos hX
  have h1 := MeasureTheory.integral_sub_right_eq_self (μ := MeasureTheory.volume)
    (fun y => w0 (y / T_ctr X)) (u_ctr X)
  have h2 := MeasureTheory.Measure.integral_comp_div w0 (T_ctr X)
  rw [h1, h2, abs_of_pos hT, smul_eq_mul]

lemma I_ctr_eq_intervalIntegral (X K0 : ℝ) (hX : 0 < X) (k : ℕ) :
    (∫ y : ℝ, (w0 ((y - u_ctr X) / T_ctr X) : ℂ) * e (B_ctr X K0 y + y * Real.log k)) =
    ∫ y in (u_ctr X)..(u_ctr X + T_ctr X),
      (w0 ((y - u_ctr X) / T_ctr X) : ℂ) * e (B_ctr X K0 y + y * Real.log k) := by
  have hT : 0 < T_ctr X := T_ctr_pos hX
  rw [intervalIntegral.integral_of_le (by linarith)]
  symm
  apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hnot : (y - u_ctr X) / T_ctr X ∉ Set.Ioo (0 : ℝ) 1 := by
    intro hmem
    apply hy
    rw [Set.mem_Ioc]
    constructor
    · have := (lt_div_iff₀ hT).mp hmem.1; linarith
    · have := (div_lt_iff₀ hT).mp hmem.2; linarith
  rw [w0_zero_outside hnot]; simp

lemma deriv_W_ctr_nonneg_left {X y : ℝ} (hX : 0 < X)
    (hy : y ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X / 2)) :
    0 ≤ deriv (fun t => w0 ((t - u_ctr X) / T_ctr X)) y := by
  have hT : 0 < T_ctr X := T_ctr_pos hX
  have hcomp : HasDerivAt (fun t => w0 ((t - u_ctr X) / T_ctr X))
      (deriv w0 ((y - u_ctr X) / T_ctr X) * (1 / T_ctr X)) y := by
    have h1 := ((w0_smooth 1).differentiable (by simp) ((y - u_ctr X) / T_ctr X)).hasDerivAt
    have h2 : HasDerivAt (fun t => (t - u_ctr X) / T_ctr X) (1 / T_ctr X) y := by
      simpa using ((hasDerivAt_id y).sub_const (u_ctr X)).div_const (T_ctr X)
    exact h1.comp y h2
  rw [hcomp.deriv]
  apply mul_nonneg _ (by positivity)
  let s := (y - u_ctr X) / T_ctr X
  have hs : s ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hy.1) (le_of_lt hT)
    · rw [div_le_iff₀ hT]; linarith [hy.2]
  have hd : HasDerivWithinAt w0 (deriv w0 s) (Set.Icc (0 : ℝ) (1 / 2)) s :=
    ((w0_smooth 1).differentiable (by simp) s).hasDerivAt.hasDerivWithinAt
  have hud : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) (1 / 2)) s :=
    uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1 / 2) s hs
  exact w0_mono.derivWithin_nonneg (s := Set.Icc 0 (1 / 2)) (x := s) |> fun h => by
    rw [← hd.derivWithin hud]; exact h

lemma deriv_W_ctr_nonpos_right {X y : ℝ} (hX : 0 < X)
    (hy : y ∈ Set.Icc (u_ctr X + T_ctr X / 2) (u_ctr X + T_ctr X)) :
    deriv (fun t => w0 ((t - u_ctr X) / T_ctr X)) y ≤ 0 := by
  have hT : 0 < T_ctr X := T_ctr_pos hX
  have hcomp : HasDerivAt (fun t => w0 ((t - u_ctr X) / T_ctr X))
      (deriv w0 ((y - u_ctr X) / T_ctr X) * (1 / T_ctr X)) y := by
    have h1 := ((w0_smooth 1).differentiable (by simp) ((y - u_ctr X) / T_ctr X)).hasDerivAt
    have h2 : HasDerivAt (fun t => (t - u_ctr X) / T_ctr X) (1 / T_ctr X) y := by
      simpa using ((hasDerivAt_id y).sub_const (u_ctr X)).div_const (T_ctr X)
    exact h1.comp y h2
  rw [hcomp.deriv]
  apply mul_nonpos_of_nonpos_of_nonneg _ (by positivity)
  let s := (y - u_ctr X) / T_ctr X
  have hs : s ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    constructor
    · rw [le_div_iff₀ hT]; linarith [hy.1]
    · rw [div_le_one hT]; linarith [hy.2]
  have hd : HasDerivWithinAt w0 (deriv w0 s) (Set.Icc (1 / 2 : ℝ) 1) s :=
    ((w0_smooth 1).differentiable (by simp) s).hasDerivAt.hasDerivWithinAt
  have hud : UniqueDiffWithinAt ℝ (Set.Icc (1 / 2 : ℝ) 1) s :=
    uniqueDiffOn_Icc (by norm_num : (1 / 2 : ℝ) < 1) s hs
  have hneg : MonotoneOn (fun t => -w0 t) (Set.Icc (1 / 2 : ℝ) 1) := w0_anti.neg
  have hnn : 0 ≤ derivWithin (fun t => -w0 t) (Set.Icc (1 / 2 : ℝ) 1) s :=
    hneg.derivWithin_nonneg
  have hd_neg : HasDerivWithinAt (fun t => -w0 t) (-deriv w0 s) (Set.Icc (1 / 2 : ℝ) 1) s :=
    hd.neg
  rw [hd_neg.derivWithin hud] at hnn
  linarith

lemma deriv2_B_ctr_bounds {X K0 y : ℝ} (hX : 0 < X)
    (hy : y ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X))
    (hs : ∀ z ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X),
      5 / 7 ≤ 2 * Real.pi * deriv (fun t => Real.exp (-deriv (B_ctr X K0) t)) z ∧
      2 * Real.pi * deriv (fun t => Real.exp (-deriv (B_ctr X K0) t)) z ≤ 5 / 3)
    (hY_end : X / 2 ≤ Real.exp (-deriv (B_ctr X K0) (u_ctr X)) ∧
      Real.exp (-deriv (B_ctr X K0) (u_ctr X + T_ctr X)) ≤ 2 * X) :
    -(5 / (3 * Real.pi * X)) ≤ iteratedDeriv 2 (B_ctr X K0) y ∧
    iteratedDeriv 2 (B_ctr X K0) y ≤ -(5 / (28 * Real.pi * X)) := by
  let Y : ℝ → ℝ := fun t => Real.exp (-deriv (B_ctr X K0) t)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hY_sm : ContDiff ℝ 1 Y :=
    ((contDiff_deriv_nat (n := 1) (B_ctr_smooth hX 2)).neg).exp
  have hY_mono : MonotoneOn Y (Set.Icc (u_ctr X) (u_ctr X + T_ctr X)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hY_sm.continuous.continuousOn
      (hY_sm.differentiable (by simp)).differentiableOn
    intro z hz
    rw [interior_Icc] at hz
    have h1 := (hs z ⟨le_of_lt hz.1, le_of_lt hz.2⟩).1
    nlinarith
  have hY_lo : X / 2 ≤ Y y :=
    le_trans hY_end.1 (hY_mono ⟨le_rfl, by linarith [T_ctr_pos hX]⟩ hy hy.1)
  have hY_hi : Y y ≤ 2 * X :=
    le_trans (hY_mono hy ⟨by linarith [T_ctr_pos hX], le_rfl⟩ hy.2) hY_end.2
  have hY_pos : 0 < Y y := by linarith
  have hdY : deriv Y y = -(iteratedDeriv 2 (B_ctr X K0) y) * Y y := by
    have h1 : HasDerivAt (deriv (B_ctr X K0)) (iteratedDeriv 2 (B_ctr X K0) y) y := by
      have h2_eq : deriv (deriv (B_ctr X K0)) y = iteratedDeriv 2 (B_ctr X K0) y := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [← h2_eq]
      exact ((contDiff_deriv_nat (n := 1) (B_ctr_smooth hX 2)).differentiable (by norm_num) y).hasDerivAt
    have h2 := h1.neg.exp
    have h2_fun : (fun x => Real.exp ((-deriv (B_ctr X K0)) x)) = Y := rfl
    rw [h2_fun] at h2
    rw [h2.deriv]
    dsimp only [Y, Pi.neg_apply]
    ring
  have hB2_eq : iteratedDeriv 2 (B_ctr X K0) y = -(deriv Y y / Y y) := by
    field_simp [ne_of_gt hY_pos]
    linarith [hdY]
  rw [hB2_eq]
  have hsy := hs y hy
  constructor
  · have h1 : deriv Y y ≤ 5 / (6 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [hsy.2]
    have h2 : deriv Y y / Y y ≤ (5 / (6 * Real.pi)) / (X / 2) :=
      div_le_div₀ (by positivity) h1 (by positivity) hY_lo
    have h3 : (5 / (6 * Real.pi)) / (X / 2) = 5 / (3 * Real.pi * X) := by field_simp; ring
    linarith
  · have h1 : 5 / (14 * Real.pi) ≤ deriv Y y := by
      rw [div_le_iff₀ (by positivity)]
      linarith [hsy.1]
    have h2 : (5 / (14 * Real.pi)) / (2 * X) ≤ deriv Y y / Y y :=
      div_le_div₀ (le_of_lt (lt_of_lt_of_le (by positivity) h1)) h1 hY_pos hY_hi
    have h3 : (5 / (14 * Real.pi)) / (2 * X) = 5 / (28 * Real.pi * X) := by field_simp; ring
    linarith

lemma I_ctr_vdc_bound {X K0 : ℝ} (hX : 0 < X)
    (hs : ∀ z ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X),
      5 / 7 ≤ 2 * Real.pi * deriv (fun t => Real.exp (-deriv (B_ctr X K0) t)) z ∧
      2 * Real.pi * deriv (fun t => Real.exp (-deriv (B_ctr X K0) t)) z ≤ 5 / 3)
    (hY_end : X / 2 ≤ Real.exp (-deriv (B_ctr X K0) (u_ctr X)) ∧
      Real.exp (-deriv (B_ctr X K0) (u_ctr X + T_ctr X)) ≤ 2 * X)
    (k : ℕ) :
    ‖∫ y : ℝ, (w0 ((y - u_ctr X) / T_ctr X) : ℂ) * e (B_ctr X K0 y + y * Real.log k)‖ ≤
      28 * Real.sqrt (6 * Real.pi * X) := by
  rw [I_ctr_eq_intervalIntegral X K0 hX k]
  let W : ℝ → ℝ := fun y => w0 ((y - u_ctr X) / T_ctr X)
  let φ : ℝ → ℝ := fun y => B_ctr X K0 y + y * Real.log k
  let mid := u_ctr X + T_ctr X / 2
  have hT := T_ctr_pos hX
  have hW_sm : ContDiff ℝ 2 W :=
    (w0_smooth 2).comp ((contDiff_id.sub contDiff_const).div_const (T_ctr X))
  have hφ_sm : ContDiff ℝ 3 φ :=
    (B_ctr_smooth hX 3).add (contDiff_id.mul contDiff_const)
  have hφ_deriv : ∀ y, HasDerivAt φ (deriv (B_ctr X K0) y + Real.log k) y := fun y =>
    ((B_ctr_smooth hX 1).differentiable (by simp) y).hasDerivAt.add
      (by simpa using (hasDerivAt_id y).mul_const (Real.log k))
  have hφ'_eq : deriv φ = fun y => deriv (B_ctr X K0) y + Real.log k :=
    funext fun y => (hφ_deriv y).deriv
  have hφ''_eq : deriv (deriv φ) = iteratedDeriv 2 (B_ctr X K0) := by
    rw [hφ'_eq]; funext y
    rw [deriv_add_const, iteratedDeriv_succ, iteratedDeriv_one]
  have hcont : Continuous (fun y : ℝ => (W y : ℂ) * e (φ y)) := by
    unfold e
    exact (Complex.continuous_ofReal.comp hW_sm.continuous).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hφ_sm.continuous)))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) (u_ctr X) mid)
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) mid (u_ctr X + T_ctr X))
  rw [← hsplit]
  have hμ_pos : 0 < 1 / (6 * Real.pi * X) := by positivity
  have hφ''_le : ∀ y ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X),
      deriv (deriv φ) y ≤ -(1 / (6 * Real.pi * X)) := by
    intro y hy
    rw [hφ''_eq]
    have h1 := (deriv2_B_ctr_bounds hX hy hs hY_end).2
    have h2 : 1 / (6 * Real.pi * X) ≤ 5 / (28 * Real.pi * X) := by
      have hpi : 0 < Real.pi := Real.pi_pos
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hleft := vdc_signed_subinterval (a := u_ctr X) (b := mid) (M0 := 1) (μ := 1 / (6 * Real.pi * X))
    (by dsimp only [mid]; linarith) (by norm_num) hμ_pos
    (fun y _ => (hW_sm.differentiable (by simp) y))
    (contDiff_deriv_nat (n := 1) hW_sm).continuous.continuousOn
    (fun y _ => (hφ_sm.differentiable (by simp) y))
    (fun y _ => ((contDiff_deriv_nat (n := 2) hφ_sm).differentiable (by simp) y))
    (contDiff_deriv_nat (n := 1) (contDiff_deriv_nat (n := 2) hφ_sm)).continuous.continuousOn
    (fun y hy => hφ''_le y ⟨hy.1, le_trans hy.2 (by dsimp only [mid]; linarith)⟩)
    (fun y _ => by rw [abs_of_nonneg (w0_nonneg _)]; exact w0_le_one _)
    (Or.inl fun y hy => deriv_W_ctr_nonneg_left hX hy)
  have hright := vdc_signed_subinterval (a := mid) (b := u_ctr X + T_ctr X) (M0 := 1) (μ := 1 / (6 * Real.pi * X))
    (by dsimp only [mid]; linarith) (by norm_num) hμ_pos
    (fun y _ => (hW_sm.differentiable (by simp) y))
    (contDiff_deriv_nat (n := 1) hW_sm).continuous.continuousOn
    (fun y _ => (hφ_sm.differentiable (by simp) y))
    (fun y _ => ((contDiff_deriv_nat (n := 2) hφ_sm).differentiable (by simp) y))
    (contDiff_deriv_nat (n := 1) (contDiff_deriv_nat (n := 2) hφ_sm)).continuous.continuousOn
    (fun y hy => hφ''_le y ⟨le_trans (by dsimp only [mid]; linarith) hy.1, hy.2⟩)
    (fun y _ => by rw [abs_of_nonneg (w0_nonneg _)]; exact w0_le_one _)
    (Or.inr fun y hy => deriv_W_ctr_nonpos_right hX hy)
  have hsqrt_inv : 14 * (1 : ℝ) / Real.sqrt (1 / (6 * Real.pi * X)) = 14 * Real.sqrt (6 * Real.pi * X) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (by positivity : 0 < 6 * Real.pi * X))]
  have htri := norm_add_le
    (∫ y in (u_ctr X)..mid, (W y : ℂ) * e (φ y))
    (∫ y in mid..(u_ctr X + T_ctr X), (W y : ℂ) * e (φ y))
  linarith

-- Stationary phase approximation on [u, u+T] for B_ctr X K0 with explicit M, η
lemma exists_w0_deriv_bound : ∃ Mw1 : ℝ, 0 < Mw1 ∧ ∀ t : ℝ, |deriv w0 t| ≤ Mw1 := by
  have hcont : Continuous (fun t => |deriv w0 t|) :=
    (contDiff_deriv_nat (n := 0) (w0_smooth 1)).continuous.abs
  rcases (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hcont.continuousOn with ⟨M0, hM0⟩
  refine ⟨max M0 1 + 1, by positivity, ?_⟩
  intro t
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · have h1 := hM0 t ht
    rw [Real.norm_eq_abs, abs_abs] at h1
    exact le_trans h1 (by linarith [le_max_left M0 1])
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    have hzero : deriv w0 t = 0 := by
      rcases ht with hlt | hgt
      · have hev : w0 =ᶠ[nhds t] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds hlt] with s hs
          rw [Set.mem_Iio] at hs
          exact w0_zero_outside (by simp; intro h; linarith)
        rw [hev.deriv_eq, deriv_const]
      · have hev : w0 =ᶠ[nhds t] fun _ => (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hgt] with s hs
          rw [Set.mem_Ioi] at hs
          exact w0_zero_outside (by simp; intro _; linarith)
        rw [hev.deriv_eq, deriv_const]
    rw [hzero, abs_zero]; positivity

noncomputable def Mw1_w0 : ℝ := Classical.choose exists_w0_deriv_bound

lemma Mw1_w0_pos : 0 < Mw1_w0 := (Classical.choose_spec exists_w0_deriv_bound).1
lemma abs_deriv_w0_le (t : ℝ) : |deriv w0 t| ≤ Mw1_w0 := (Classical.choose_spec exists_w0_deriv_bound).2 t

lemma stationary_phase_core_diff {X M α y0 a1 a2 : ℝ} {W φ : ℝ → ℝ}
    (hX_pos : 0 < X) (hM : 0 < M) (hα_lo : 5 / (56 * Real.pi * X) ≤ α)
    (ha1 : a1 = y0 - M / Real.sqrt α) (ha2 : a2 = y0 + M / Real.sqrt α)
    (hW_sm : ContDiff ℝ 2 W) (hφ_sm : ContDiff ℝ 3 φ)
    (hW_le1 : ∀ y, |W y| ≤ 1)
    (hW'_bd : ∀ y, |deriv W y| ≤ (6 / (5 * Real.pi) * Mw1_w0) / X)
    (hφ0 : φ y0 = 0) (hφ'0 : deriv φ y0 = 0)
    (hφ''0 : deriv (deriv φ) y0 = -(2 * α))
    (hφ3_bd : ∀ c ∈ Set.Icc a1 a2, |iteratedDeriv 3 φ c| ≤ D0 3 * X ^ (-(2 : ℤ))) :
    ‖(∫ y in a1..a2, (W y : ℂ) * e (φ y)) -
      ((W y0 / Real.sqrt α : ℝ) : ℂ) * (∫ t in (-M)..M, e (-(t ^ 2)))‖ ≤
      ((2 * M ^ 2 * (6 / (5 * Real.pi) * Mw1_w0 * Real.sqrt (56 * Real.pi / 5)) +
        (D0 3 / 3) * M ^ 4 * (Real.sqrt (56 * Real.pi / 5)) ^ 3) / Real.sqrt X) *
      (1 / Real.sqrt α) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hMw1 : 0 < Mw1_w0 := Mw1_w0_pos
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_lo
  have hsα_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
  have ha1_le_a2 : a1 ≤ a2 := by rw [ha1, ha2]; linarith [div_pos hM hsα_pos]
  have hcont_int : Continuous (fun y : ℝ => (W y : ℂ) * e (φ y)) :=
    (Complex.continuous_ofReal.comp hW_sm.continuous).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hφ_sm.continuous)))
  have hcore_eq : ((W y0 / Real.sqrt α : ℝ) : ℂ) * (∫ t in (-M)..M, e (-(t ^ 2))) =
      ∫ y in a1..a2, (W y0 : ℂ) * e (-(α * (y - y0) ^ 2)) := by
    have hsub := intervalIntegral.integral_comp_mul_sub (a := a1) (b := a2)
      (f := fun t : ℝ => (W y0 : ℂ) * e (-(t ^ 2))) (c := Real.sqrt α) (d := Real.sqrt α * y0)
    have hne : Real.sqrt α ≠ 0 := ne_of_gt hsα_pos
    have ha1_t : Real.sqrt α * a1 - Real.sqrt α * y0 = -M := by rw [ha1]; field_simp; ring
    have ha2_t : Real.sqrt α * a2 - Real.sqrt α * y0 = M := by rw [ha2]; field_simp; ring
    rw [ha1_t, ha2_t] at hsub
    have hcongr : ∫ y in a1..a2, (W y0 : ℂ) * e (-((Real.sqrt α * y - Real.sqrt α * y0) ^ 2)) =
        ∫ y in a1..a2, (W y0 : ℂ) * e (-(α * (y - y0) ^ 2)) := by
      apply intervalIntegral.integral_congr
      intro y _
      have heq : (Real.sqrt α * y - Real.sqrt α * y0) ^ 2 = α * (y - y0) ^ 2 := by
        have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt (le_of_lt hα_pos)
        calc (Real.sqrt α * y - Real.sqrt α * y0) ^ 2 = Real.sqrt α ^ 2 * (y - y0) ^ 2 := by ring
          _ = α * (y - y0) ^ 2 := by rw [hsq]
      dsimp only; rw [heq]
    rw [← hcongr, hsub hne, intervalIntegral.integral_const_mul, Complex.real_smul]
    simp only [Complex.ofReal_div, Complex.ofReal_inv]
    ring
  have hinv_sα_le : 1 / Real.sqrt α ≤ Real.sqrt (56 * Real.pi / 5) * Real.sqrt X := by
    have h1 := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity : 0 < 5 / (56 * Real.pi * X)))
      (Real.sqrt_le_sqrt hα_lo)
    have h2 : 1 / Real.sqrt (5 / (56 * Real.pi * X)) = Real.sqrt (56 * Real.pi / 5) * Real.sqrt X := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_div (by positivity),
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 56 * Real.pi)]
      have h5 : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have h56 : Real.sqrt (56 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      have hX' : Real.sqrt X ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hX_pos)
      field_simp
    linarith
  rw [hcore_eq]
  have hcont_quad : Continuous (fun y : ℝ => (W y0 : ℂ) * e (-(α * (y - y0) ^ 2))) := by
    unfold e
    exact continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).neg))))
  rw [← intervalIntegral.integral_sub
    (hcont_int.intervalIntegrable (μ := MeasureTheory.volume) a1 a2)
    (hcont_quad.intervalIntegrable (μ := MeasureTheory.volume) a1 a2)]
  have hphi_taylor : ∀ y ∈ Set.Icc a1 a2,
      |φ y - (-(α * (y - y0) ^ 2))| ≤ (D0 3 / 6) * X ^ (-(2 : ℤ)) * |y - y0| ^ 3 := by
    let r : ℝ → ℝ := fun t => φ t + α * (t - y0) ^ 2
    have hr_sm : ContDiff ℝ 3 r :=
      hφ_sm.add (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2))
    have hr0 : r y0 = 0 := by dsimp only [r]; rw [hφ0]; ring
    have hr_deriv : ∀ t, HasDerivAt r (deriv φ t + 2 * α * (t - y0)) t := fun t => by
      have h1 := (hφ_sm.differentiable (by simp) t).hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ => α * (x - y0) ^ 2) (2 * α * (t - y0)) t := by
        have h := (((hasDerivAt_id t).sub_const y0).pow 2).const_mul α
        convert h using 1
        · funext x; rfl
        · dsimp only [id]; ring
      exact h1.add h2
    have hr'0 : deriv r y0 = 0 := by rw [(hr_deriv y0).deriv, hφ'0]; ring
    have hr'_deriv : ∀ t, HasDerivAt (deriv r) (deriv (deriv φ) t + 2 * α) t := by
      intro t
      have heq : deriv r = fun x => deriv φ x + 2 * α * (x - y0) := funext fun x => (hr_deriv x).deriv
      rw [heq]
      have h1 : HasDerivAt (deriv φ) (deriv (deriv φ) t) t :=
        ((contDiff_deriv_nat (n := 2) hφ_sm).differentiable (by simp) t).hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ => 2 * α * (x - y0)) (2 * α) t := by
        simpa using ((hasDerivAt_id t).sub_const y0).const_mul (2 * α)
      exact h1.add h2
    have hr''0 : deriv (deriv r) y0 = 0 := by rw [(hr'_deriv y0).deriv, hφ''0]; ring
    have hr3_eq : ∀ c, iteratedDeriv 3 r c = iteratedDeriv 3 φ c := by
      intro c
      have heq2 : deriv (deriv r) = fun z => deriv (deriv φ) z + 2 * α :=
        funext fun z => (hr'_deriv z).deriv
      have h3r : iteratedDeriv 3 r c = deriv (deriv (deriv r)) c := by
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
      have h3φ : iteratedDeriv 3 φ c = deriv (deriv (deriv φ)) c := by
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
      rw [h3r, h3φ, heq2, deriv_add_const]
    have hy0_mem : y0 ∈ Set.Icc a1 a2 := ⟨by rw [ha1]; linarith [div_pos hM hsα_pos],
      by rw [ha2]; linarith [div_pos hM hsα_pos]⟩
    have hbd3 : ∀ c ∈ Set.Icc a1 a2, |iteratedDeriv 3 r c| ≤ D0 3 * X ^ (-(2 : ℤ)) := by
      intro c hc; rw [hr3_eq c]; exact hφ3_bd c hc
    intro y hy
    have h1 := taylor3_bound hy0_mem (by have := D0_pos 3; positivity) hr_sm hr0 hr'0 hr''0 hbd3 y hy
    have hr_eq : φ y - (-(α * (y - y0) ^ 2)) = r y := by dsimp only [r]; ring
    rw [hr_eq]
    linarith only [h1, show (D0 3 * X ^ (-(2 : ℤ))) / 6 * |y - y0| ^ 3 =
      (D0 3 / 6) * X ^ (-(2 : ℤ)) * |y - y0| ^ 3 by ring]
  let r_sc := Real.sqrt (56 * Real.pi / 5)
  have hpt : ∀ y ∈ Set.uIoc a1 a2,
      ‖(W y : ℂ) * e (φ y) - (W y0 : ℂ) * e (-(α * (y - y0) ^ 2))‖ ≤
        ((6 / (5 * Real.pi) * Mw1_w0) * M * r_sc + (D0 3 / 6) * (M * r_sc) ^ 3) / Real.sqrt X := by
    intro y hy
    rw [Set.uIoc_of_le ha1_le_a2] at hy
    have hy_cc : y ∈ Set.Icc a1 a2 := ⟨le_of_lt hy.1, hy.2⟩
    have hdist : |y - y0| ≤ M * r_sc * Real.sqrt X := by
      have h1 : |y - y0| ≤ M / Real.sqrt α :=
        abs_le.mpr ⟨by rw [ha1] at hy_cc; linarith [hy_cc.1],
          by rw [ha2] at hy_cc; linarith [hy_cc.2]⟩
      calc |y - y0| ≤ M * (1 / Real.sqrt α) := by linarith only [h1, show M / Real.sqrt α = M * (1 / Real.sqrt α) by ring]
        _ ≤ M * (r_sc * Real.sqrt X) := mul_le_mul_of_nonneg_left hinv_sα_le (le_of_lt hM)
        _ = M * r_sc * Real.sqrt X := by ring
    have hW_diff : |W y - W y0| ≤ (6 / (5 * Real.pi) * Mw1_w0) * M * r_sc / Real.sqrt X := by
      have hmvt_W : |W y - W y0| ≤ ((6 / (5 * Real.pi) * Mw1_w0) / X) * |y - y0| := by
        rcases lt_trichotomy y y0 with hlt | rfl | hgt
        · have hmvt := exists_hasDerivAt_eq_slope W (deriv W) hlt hW_sm.continuous.continuousOn
            (fun z _ => (hW_sm.differentiable (by simp) z).hasDerivAt)
          rcases hmvt with ⟨c, _, hsl⟩
          have hbd := hW'_bd c
          rw [hsl, abs_div, abs_of_pos (sub_pos.mpr hlt), div_le_iff₀ (sub_pos.mpr hlt)] at hbd
          rw [abs_sub_comm, abs_sub_comm y y0, abs_of_pos (sub_pos.mpr hlt)]; exact hbd
        · simp
        · have hmvt := exists_hasDerivAt_eq_slope W (deriv W) hgt hW_sm.continuous.continuousOn
            (fun z _ => (hW_sm.differentiable (by simp) z).hasDerivAt)
          rcases hmvt with ⟨c, _, hsl⟩
          have hbd := hW'_bd c
          rw [hsl, abs_div, abs_of_pos (sub_pos.mpr hgt), div_le_iff₀ (sub_pos.mpr hgt)] at hbd
          rw [abs_of_pos (sub_pos.mpr hgt)]; exact hbd
      calc |W y - W y0| ≤ ((6 / (5 * Real.pi) * Mw1_w0) / X) * (M * r_sc * Real.sqrt X) :=
            le_trans hmvt_W (mul_le_mul_of_nonneg_left hdist (by positivity))
        _ = (6 / (5 * Real.pi) * Mw1_w0) * M * r_sc / Real.sqrt X := by
            have hsne : Real.sqrt X ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hX_pos)
            calc ((6 / (5 * Real.pi) * Mw1_w0) / X) * (M * r_sc * Real.sqrt X)
                = ((6 / (5 * Real.pi) * Mw1_w0) / (Real.sqrt X * Real.sqrt X)) *
                    (M * r_sc * Real.sqrt X) := by rw [Real.mul_self_sqrt (le_of_lt hX_pos)]
              _ = (6 / (5 * Real.pi) * Mw1_w0) * M * r_sc / Real.sqrt X := by field_simp
    have hphi_bd : |φ y - (-(α * (y - y0) ^ 2))| ≤ (D0 3 / 6) * (M * r_sc) ^ 3 / Real.sqrt X := by
      have h1 := hphi_taylor y hy_cc
      have h3 : |y - y0| ^ 3 ≤ (M * r_sc * Real.sqrt X) ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) hdist 3
      calc |φ y - (-(α * (y - y0) ^ 2))|
          ≤ (D0 3 / 6) * X ^ (-(2 : ℤ)) * (M * r_sc * Real.sqrt X) ^ 3 :=
            le_trans h1 (mul_le_mul_of_nonneg_left h3 (by have := D0_pos 3; positivity))
        _ = (D0 3 / 6) * (M * r_sc) ^ 3 / Real.sqrt X := by
            have hsne : Real.sqrt X ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hX_pos)
            have hpow : X ^ (-(2 : ℤ)) = (X ^ 2)⁻¹ := by rw [zpow_neg, zpow_ofNat]
            rw [hpow]
            calc (D0 3 / 6) * (X ^ 2)⁻¹ * (M * r_sc * Real.sqrt X) ^ 3
                = (D0 3 / 6) * ((Real.sqrt X * Real.sqrt X) ^ 2)⁻¹ *
                    (M * r_sc * Real.sqrt X) ^ 3 := by rw [Real.mul_self_sqrt (le_of_lt hX_pos)]
              _ = (D0 3 / 6) * (M * r_sc) ^ 3 / Real.sqrt X := by field_simp
    have hsplit_c : (W y : ℂ) * e (φ y) - (W y0 : ℂ) * e (-(α * (y - y0) ^ 2)) =
        ((W y - W y0 : ℝ) : ℂ) * e (φ y) +
        (W y0 : ℂ) * (e (φ y) - e (-(α * (y - y0) ^ 2))) := by push_cast; ring
    rw [hsplit_c]
    have hn1 := norm_add_le
      (((W y - W y0 : ℝ) : ℂ) * e (φ y))
      ((W y0 : ℂ) * (e (φ y) - e (-(α * (y - y0) ^ 2))))
    rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
      norm_mul, Complex.norm_real, Real.norm_eq_abs] at hn1
    have hW0_le : |W y0| ≤ 1 := hW_le1 y0
    have he_diff := norm_e_sub_e_le (φ y) (-(α * (y - y0) ^ 2))
    have hterm2 : |W y0| * ‖e (φ y) - e (-(α * (y - y0) ^ 2))‖ ≤
        (D0 3 / 6) * (M * r_sc) ^ 3 / Real.sqrt X := by
      calc |W y0| * ‖e (φ y) - e (-(α * (y - y0) ^ 2))‖
          ≤ 1 * |φ y - (-(α * (y - y0) ^ 2))| :=
            mul_le_mul hW0_le he_diff (norm_nonneg _) (by norm_num)
        _ ≤ (D0 3 / 6) * (M * r_sc) ^ 3 / Real.sqrt X := by rw [one_mul]; exact hphi_bd
    have hsum : ((6 / (5 * Real.pi) * Mw1_w0) * M * r_sc + (D0 3 / 6) * (M * r_sc) ^ 3) / Real.sqrt X =
        (6 / (5 * Real.pi) * Mw1_w0) * M * r_sc / Real.sqrt X +
        (D0 3 / 6) * (M * r_sc) ^ 3 / Real.sqrt X := by ring
    linarith only [hn1, hW_diff, hterm2, hsum]
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hlen : |a2 - a1| = 2 * M * (1 / Real.sqrt α) := by
    rw [abs_of_nonneg (sub_nonneg.mpr ha1_le_a2), ha1, ha2]; ring
  rw [hlen] at hint_le
  have hsimp : ((6 / (5 * Real.pi) * Mw1_w0) * M * r_sc + (D0 3 / 6) * (M * r_sc) ^ 3) / Real.sqrt X *
      (2 * M * (1 / Real.sqrt α)) =
      ((2 * M ^ 2 * (6 / (5 * Real.pi) * Mw1_w0 * r_sc) +
        (D0 3 / 3) * M ^ 4 * r_sc ^ 3) / Real.sqrt X) * (1 / Real.sqrt α) := by ring
  rwa [hsimp] at hint_le

lemma stationary_phase_ctr {X K0 M η y0 : ℝ} {k : ℕ}
    (hX : 10 ≤ X) (hM : 0 < M) (hη_pos : 0 < η) (hη_lt : η < 1 / 2)
    (hs : ∀ z ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X),
      5 / 7 ≤ 2 * Real.pi * deriv (fun t => Real.exp (-deriv (B_ctr X K0) t)) z ∧
      2 * Real.pi * deriv (fun t => Real.exp (-deriv (B_ctr X K0) t)) z ≤ 5 / 3)
    (hY_end : X / 2 ≤ Real.exp (-deriv (B_ctr X K0) (u_ctr X)) ∧
      Real.exp (-deriv (B_ctr X K0) (u_ctr X + T_ctr X)) ≤ 2 * X)
    (hB3 : ∀ z ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X),
      |iteratedDeriv 3 (B_ctr X K0) z| ≤ D0 3 * X ^ (-(2 : ℤ)))
    (hy0_margin : u_ctr X + η * T_ctr X ≤ y0 ∧ y0 ≤ u_ctr X + (1 - η) * T_ctr X)
    (hY_y0 : Real.exp (-deriv (B_ctr X K0) y0) = (k : ℝ))
    (hstep_margin : M / Real.sqrt (-(iteratedDeriv 2 (B_ctr X K0) y0) / 2) ≤ η * T_ctr X) :
    let α := -(iteratedDeriv 2 (B_ctr X K0) y0) / 2
    let Θk := B_ctr X K0 y0 + y0 * Real.log k
    let W : ℝ → ℝ := fun y => w0 ((y - u_ctr X) / T_ctr X)
    let I_k := ∫ y : ℝ, (W y : ℂ) * e (B_ctr X K0 y + y * Real.log k)
    0 < α ∧
    ‖e (-Θk) * I_k - ((W y0 / Real.sqrt α : ℝ) : ℂ) * (∫ t in (-M)..M, e (-(t ^ 2)))‖ ≤
      ((120 + 20 * Mw1_w0) / M +
       (2 * M ^ 2 * (6 / (5 * Real.pi) * Mw1_w0 * Real.sqrt (56 * Real.pi / 5)) +
        (D0 3 / 3) * M ^ 4 * (Real.sqrt (56 * Real.pi / 5)) ^ 3) / Real.sqrt X) *
      (1 / Real.sqrt α) := by
  have hX_pos : 0 < X := by linarith
  have hT_pos : 0 < T_ctr X := T_ctr_pos hX_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hMw1 : 0 < Mw1_w0 := Mw1_w0_pos
  have hy0_J : y0 ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X) :=
    ⟨by nlinarith [hy0_margin.1], by nlinarith [hy0_margin.2]⟩
  have hB2 := deriv2_B_ctr_bounds hX_pos hy0_J hs hY_end
  let α := -(iteratedDeriv 2 (B_ctr X K0) y0) / 2
  have hα_lo : 5 / (56 * Real.pi * X) ≤ α := by
    dsimp only [α]
    have heq : 5 / (56 * Real.pi * X) = (5 / (28 * Real.pi * X)) / 2 := by ring
    linarith only [hB2.2, heq]
  have hα_hi : α ≤ 5 / (6 * Real.pi * X) := by
    dsimp only [α]
    have heq : 5 / (6 * Real.pi * X) = (5 / (3 * Real.pi * X)) / 2 := by ring
    linarith only [hB2.1, heq]
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_lo
  have hsα_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
  refine ⟨hα_pos, ?_⟩
  let Θk := B_ctr X K0 y0 + y0 * Real.log k
  let W : ℝ → ℝ := fun y => w0 ((y - u_ctr X) / T_ctr X)
  let φ : ℝ → ℝ := fun y => B_ctr X K0 y + y * Real.log k - Θk
  let a1 := y0 - M / Real.sqrt α
  let a2 := y0 + M / Real.sqrt α
  have hu_le_a1 : u_ctr X ≤ a1 := by dsimp only [a1]; linarith [hy0_margin.1, hstep_margin]
  have ha1_le_a2 : a1 ≤ a2 := by dsimp only [a1, a2]; linarith [div_pos hM hsα_pos]
  have ha2_le_uT : a2 ≤ u_ctr X + T_ctr X := by dsimp only [a2]; linarith [hy0_margin.2, hstep_margin]
  have hI_shift : e (-Θk) * (∫ y : ℝ, (W y : ℂ) * e (B_ctr X K0 y + y * Real.log k)) =
      ∫ y in (u_ctr X)..(u_ctr X + T_ctr X), (W y : ℂ) * e (φ y) := by
    rw [I_ctr_eq_intervalIntegral X K0 hX_pos k, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only [φ]
    rw [← mul_assoc, mul_comm (e (-Θk)) (W y : ℂ), mul_assoc, ← e_add]
    congr 2; ring
  rw [hI_shift]
  have hW_sm : ContDiff ℝ 2 W :=
    (w0_smooth 2).comp ((contDiff_id.sub contDiff_const).div_const (T_ctr X))
  have hφ_sm : ContDiff ℝ 3 φ :=
    ((B_ctr_smooth hX_pos 3).add (contDiff_id.mul contDiff_const)).sub contDiff_const
  have hcont_int : Continuous (fun y : ℝ => (W y : ℂ) * e (φ y)) := by
    unfold e
    exact (Complex.continuous_ofReal.comp hW_sm.continuous).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hφ_sm.continuous)))
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont_int.intervalIntegrable (μ := MeasureTheory.volume) (u_ctr X) a1)
    (hcont_int.intervalIntegrable (μ := MeasureTheory.volume) a1 a2)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont_int.intervalIntegrable (μ := MeasureTheory.volume) (u_ctr X) a2)
    (hcont_int.intervalIntegrable (μ := MeasureTheory.volume) a2 (u_ctr X + T_ctr X))
  rw [← hsplit2, ← hsplit1]
  have hφ_deriv : ∀ y, HasDerivAt φ (deriv (B_ctr X K0) y + Real.log k) y := fun y =>
    (((B_ctr_smooth hX_pos 1).differentiable (by simp) y).hasDerivAt.add
      (by simpa using (hasDerivAt_id y).mul_const (Real.log k))).sub_const Θk
  have hφ'_eq : deriv φ = fun y => deriv (B_ctr X K0) y + Real.log k :=
    funext fun y => (hφ_deriv y).deriv
  have hφ0 : φ y0 = 0 := by dsimp only [φ, Θk]; ring
  have hφ'0 : deriv φ y0 = 0 := by
    rw [hφ'_eq]; dsimp only
    have hk_pos : 0 < (k : ℝ) := by rw [← hY_y0]; exact Real.exp_pos _
    have hlog : Real.log (k : ℝ) = -deriv (B_ctr X K0) y0 := by
      rw [← hY_y0, Real.log_exp]
    linarith
  have hφ''_eq : deriv (deriv φ) = iteratedDeriv 2 (B_ctr X K0) := by
    rw [hφ'_eq]; funext y
    rw [deriv_add_const, iteratedDeriv_succ, iteratedDeriv_one]
  have hφ'_mvt : ∀ y ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X),
      (3 / 14) * α * |y - y0| ≤ |deriv φ y| := by
    intro y hy
    have hslope : 5 / (28 * Real.pi * X) * |y - y0| ≤ |deriv φ y| := by
      rcases lt_trichotomy y y0 with hlt | rfl | hgt
      · have hmvt := exists_hasDerivAt_eq_slope (deriv φ) (deriv (deriv φ)) hlt
          (contDiff_deriv_nat (n := 2) hφ_sm).continuous.continuousOn
          (fun t _ => ((contDiff_deriv_nat (n := 2) hφ_sm).differentiable (by simp) t).hasDerivAt)
        rcases hmvt with ⟨c, hc, hsl⟩
        have hcJ : c ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X) :=
          ⟨le_trans hy.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hy0_J.2⟩
        have hbd := (deriv2_B_ctr_bounds hX_pos hcJ hs hY_end).2
        rw [← hφ''_eq, hsl, hφ'0, zero_sub] at hbd
        have hpos : 0 < y0 - y := sub_pos.mpr hlt
        have hmul := mul_le_mul_of_nonneg_right hbd (le_of_lt hpos)
        rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at hmul
        rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hlt)), neg_sub]
        have hle : 5 / (28 * Real.pi * X) * (y0 - y) ≤ deriv φ y := by linarith
        exact le_trans hle (le_abs_self _)
      · simp
      · have hmvt := exists_hasDerivAt_eq_slope (deriv φ) (deriv (deriv φ)) hgt
          (contDiff_deriv_nat (n := 2) hφ_sm).continuous.continuousOn
          (fun t _ => ((contDiff_deriv_nat (n := 2) hφ_sm).differentiable (by simp) t).hasDerivAt)
        rcases hmvt with ⟨c, hc, hsl⟩
        have hcJ : c ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X) :=
          ⟨le_trans hy0_J.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hy.2⟩
        have hbd := (deriv2_B_ctr_bounds hX_pos hcJ hs hY_end).2
        rw [← hφ''_eq, hsl, hφ'0, sub_zero] at hbd
        have hpos : 0 < y - y0 := sub_pos.mpr hgt
        have hmul := mul_le_mul_of_nonneg_right hbd (le_of_lt hpos)
        rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at hmul
        rw [abs_of_pos hpos]
        have hle : 5 / (28 * Real.pi * X) * (y - y0) ≤ -deriv φ y := by linarith
        exact le_trans hle (neg_le_abs _)
    have hαc : (3 / 14) * α ≤ 5 / (28 * Real.pi * X) := by
      calc (3 / 14) * α ≤ (3 / 14) * (5 / (6 * Real.pi * X)) := by linarith [hα_hi]
        _ = 5 / (28 * Real.pi * X) := by ring
    exact le_trans (mul_le_mul_of_nonneg_right hαc (abs_nonneg _)) hslope
  have hW'_bd : ∀ y : ℝ, |deriv W y| ≤ (6 / (5 * Real.pi) * Mw1_w0) / X := by
    intro y
    have hcomp : HasDerivAt W (deriv w0 ((y - u_ctr X) / T_ctr X) * (1 / T_ctr X)) y := by
      have h1 := ((w0_smooth 1).differentiable (by simp) ((y - u_ctr X) / T_ctr X)).hasDerivAt
      have h2 : HasDerivAt (fun t => (t - u_ctr X) / T_ctr X) (1 / T_ctr X) y := by
        simpa using ((hasDerivAt_id y).sub_const (u_ctr X)).div_const (T_ctr X)
      exact h1.comp y h2
    rw [hcomp.deriv, abs_mul, abs_of_pos (div_pos one_pos hT_pos)]
    have hTlo := (T_ctr_bounds hX_pos).1
    have h1 : 1 / T_ctr X ≤ 1 / ((5 / 6) * Real.pi * X) :=
      one_div_le_one_div_of_le (by positivity) (le_of_lt hTlo)
    calc |deriv w0 ((y - u_ctr X) / T_ctr X)| * (1 / T_ctr X)
        ≤ Mw1_w0 * (1 / ((5 / 6) * Real.pi * X)) :=
          mul_le_mul (abs_deriv_w0_le _) h1 (by positivity) (le_of_lt Mw1_w0_pos)
      _ = (6 / (5 * Real.pi) * Mw1_w0) / X := by field_simp
  have hm_tail_eq : (3 / 14) * α * (M / Real.sqrt α) = (3 / 14) * M * Real.sqrt α := by
    calc (3 / 14) * α * (M / Real.sqrt α)
        = (3 / 14) * (Real.sqrt α * Real.sqrt α) * (M / Real.sqrt α) := by
            rw [Real.mul_self_sqrt (le_of_lt hα_pos)]
      _ = (3 / 14) * M * Real.sqrt α := by field_simp [ne_of_gt hsα_pos]
  -- Left and right tail bounds via ibp_oscillatory_bound_monotone
  have htail_rhs : 4 * (1 : ℝ) / ((3 / 14) * M * Real.sqrt α) +
      ((6 / (5 * Real.pi) * Mw1_w0) / X) * (Real.pi * X) / ((3 / 14) * M * Real.sqrt α) ≤
      ((60 + 10 * Mw1_w0) / M) * (1 / Real.sqrt α) := by
    have hXne : X ≠ 0 := ne_of_gt hX_pos
    have hpine : Real.pi ≠ 0 := ne_of_gt hpi
    have hMne : M ≠ 0 := ne_of_gt hM
    have hsne : Real.sqrt α ≠ 0 := ne_of_gt hsα_pos
    have heq : 4 * (1 : ℝ) / ((3 / 14) * M * Real.sqrt α) +
        ((6 / (5 * Real.pi) * Mw1_w0) / X) * (Real.pi * X) / ((3 / 14) * M * Real.sqrt α) =
        ((56 / 3 + 28 / 5 * Mw1_w0) / M) * (1 / Real.sqrt α) := by
      field_simp; ring
    rw [heq]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply div_le_div_of_nonneg_right _ (le_of_lt hM)
    linarith [Mw1_w0_pos]
  have hleft : ‖∫ y in (u_ctr X)..a1, (W y : ℂ) * e (φ y)‖ ≤
      ((60 + 10 * Mw1_w0) / M) * (1 / Real.sqrt α) := by
    have hsub : Set.Icc (u_ctr X) a1 ⊆ Set.Icc (u_ctr X) (u_ctr X + T_ctr X) :=
      fun y hy => ⟨hy.1, le_trans hy.2 (le_trans ha1_le_a2 ha2_le_uT)⟩
    have hbd := ibp_oscillatory_bound_monotone hu_le_a1
      (m := (3 / 14) * M * Real.sqrt α) (M0 := 1) (M1 := (6 / (5 * Real.pi) * Mw1_w0) / X)
      (by positivity) (by norm_num) (by positivity)
      (fun y _ => hW_sm.differentiable (by simp) y)
      (contDiff_deriv_nat (n := 1) hW_sm).continuous.continuousOn
      (fun y _ => hφ_sm.differentiable (by simp) y)
      (fun y _ => (contDiff_deriv_nat (n := 2) hφ_sm).differentiable (by simp) y)
      (contDiff_deriv_nat (n := 1) (contDiff_deriv_nat (n := 2) hφ_sm)).continuous.continuousOn
      (fun y hy => by
        rw [hφ''_eq]
        have h1 := (deriv2_B_ctr_bounds hX_pos (hsub hy) hs hY_end).2
        linarith [show (0 : ℝ) < 5 / (28 * Real.pi * X) by positivity])
      (fun y hy => by
        have h1 := hφ'_mvt y (hsub hy)
        have h2 : M / Real.sqrt α ≤ |y - y0| := by
          rw [abs_of_nonpos (by dsimp only [a1] at hy; linarith [hy.2, div_pos hM hsα_pos])]
          dsimp only [a1] at hy; linarith [hy.2]
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (3 / 14) * α)
        rw [hm_tail_eq] at h3
        exact le_trans h3 h1)
      (fun y _ => by rw [abs_of_nonneg (w0_nonneg _)]; exact w0_le_one _)
      (fun y _ => hW'_bd y)
    have hlen : a1 - u_ctr X ≤ Real.pi * X := by
      linarith [(T_ctr_bounds hX_pos).2, ha1_le_a2, ha2_le_uT]
    have hdiv : ((6 / (5 * Real.pi) * Mw1_w0) / X) * (a1 - u_ctr X) / ((3 / 14) * M * Real.sqrt α) ≤
        ((6 / (5 * Real.pi) * Mw1_w0) / X) * (Real.pi * X) / ((3 / 14) * M * Real.sqrt α) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlen (by positivity)) (by positivity)
    linarith only [hbd, hdiv, htail_rhs]
  have hright : ‖∫ y in a2..(u_ctr X + T_ctr X), (W y : ℂ) * e (φ y)‖ ≤
      ((60 + 10 * Mw1_w0) / M) * (1 / Real.sqrt α) := by
    have hsub : Set.Icc a2 (u_ctr X + T_ctr X) ⊆ Set.Icc (u_ctr X) (u_ctr X + T_ctr X) :=
      fun y hy => ⟨le_trans hu_le_a1 (le_trans ha1_le_a2 hy.1), hy.2⟩
    have hbd := ibp_oscillatory_bound_monotone ha2_le_uT
      (m := (3 / 14) * M * Real.sqrt α) (M0 := 1) (M1 := (6 / (5 * Real.pi) * Mw1_w0) / X)
      (by positivity) (by norm_num) (by positivity)
      (fun y _ => hW_sm.differentiable (by simp) y)
      (contDiff_deriv_nat (n := 1) hW_sm).continuous.continuousOn
      (fun y _ => hφ_sm.differentiable (by simp) y)
      (fun y _ => (contDiff_deriv_nat (n := 2) hφ_sm).differentiable (by simp) y)
      (contDiff_deriv_nat (n := 1) (contDiff_deriv_nat (n := 2) hφ_sm)).continuous.continuousOn
      (fun y hy => by
        rw [hφ''_eq]
        have h1 := (deriv2_B_ctr_bounds hX_pos (hsub hy) hs hY_end).2
        linarith [show (0 : ℝ) < 5 / (28 * Real.pi * X) by positivity])
      (fun y hy => by
        have h1 := hφ'_mvt y (hsub hy)
        have h2 : M / Real.sqrt α ≤ |y - y0| := by
          rw [abs_of_nonneg (by dsimp only [a2] at hy; linarith [hy.1, div_pos hM hsα_pos])]
          dsimp only [a2] at hy; linarith [hy.1]
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (3 / 14) * α)
        rw [hm_tail_eq] at h3
        exact le_trans h3 h1)
      (fun y _ => by rw [abs_of_nonneg (w0_nonneg _)]; exact w0_le_one _)
      (fun y _ => hW'_bd y)
    have hlen : u_ctr X + T_ctr X - a2 ≤ Real.pi * X := by
      linarith [(T_ctr_bounds hX_pos).2, hu_le_a1, ha1_le_a2]
    have hdiv : ((6 / (5 * Real.pi) * Mw1_w0) / X) * (u_ctr X + T_ctr X - a2) / ((3 / 14) * M * Real.sqrt α) ≤
        ((6 / (5 * Real.pi) * Mw1_w0) / X) * (Real.pi * X) / ((3 / 14) * M * Real.sqrt α) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlen (by positivity)) (by positivity)
    linarith only [hbd, hdiv, htail_rhs]
  -- Core integral comparison via helper lemma
  have hcore_diff : ‖(∫ y in a1..a2, (W y : ℂ) * e (φ y)) -
      ((W y0 / Real.sqrt α : ℝ) : ℂ) * (∫ t in (-M)..M, e (-(t ^ 2)))‖ ≤
      ((2 * M ^ 2 * (6 / (5 * Real.pi) * Mw1_w0 * Real.sqrt (56 * Real.pi / 5)) +
        (D0 3 / 3) * M ^ 4 * (Real.sqrt (56 * Real.pi / 5)) ^ 3) / Real.sqrt X) *
      (1 / Real.sqrt α) := by
    apply stationary_phase_core_diff hX_pos hM hα_lo rfl rfl hW_sm hφ_sm
      (fun y => by rw [abs_of_nonneg (w0_nonneg _)]; exact w0_le_one _)
      hW'_bd hφ0 hφ'0
      (by rw [hφ''_eq]; dsimp only [α]; ring)
    intro c hc
    have hsub : Set.Icc a1 a2 ⊆ Set.Icc (u_ctr X) (u_ctr X + T_ctr X) :=
      fun t ht => ⟨le_trans hu_le_a1 ht.1, le_trans ht.2 ha2_le_uT⟩
    have h3φ : iteratedDeriv 3 φ c = iteratedDeriv 3 (B_ctr X K0) c := by
      have h1 : iteratedDeriv 3 φ c = deriv (deriv (deriv φ)) c := by
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
      have h2 : iteratedDeriv 3 (B_ctr X K0) c = deriv (iteratedDeriv 2 (B_ctr X K0)) c := by
        rw [iteratedDeriv_succ]
      rw [h1, h2, hφ''_eq]
    rw [h3φ]
    exact hB3 c (hsub hc)
  have hrearr : (∫ y in (u_ctr X)..a1, (W y : ℂ) * e (φ y)) +
      (∫ y in a1..a2, (W y : ℂ) * e (φ y)) +
      (∫ y in a2..(u_ctr X + T_ctr X), (W y : ℂ) * e (φ y)) -
      ((W y0 / Real.sqrt α : ℝ) : ℂ) * (∫ t in (-M)..M, e (-(t ^ 2))) =
      ((∫ y in (u_ctr X)..a1, (W y : ℂ) * e (φ y)) +
       (∫ y in a2..(u_ctr X + T_ctr X), (W y : ℂ) * e (φ y))) +
      ((∫ y in a1..a2, (W y : ℂ) * e (φ y)) -
       ((W y0 / Real.sqrt α : ℝ) : ℂ) * (∫ t in (-M)..M, e (-(t ^ 2)))) := by ring
  rw [hrearr]
  have hn1 := norm_add_le
    ((∫ y in (u_ctr X)..a1, (W y : ℂ) * e (φ y)) + (∫ y in a2..(u_ctr X + T_ctr X), (W y : ℂ) * e (φ y)))
    ((∫ y in a1..a2, (W y : ℂ) * e (φ y)) -
     ((W y0 / Real.sqrt α : ℝ) : ℂ) * (∫ t in (-M)..M, e (-(t ^ 2))))
  have hn2 := norm_add_le
    (∫ y in (u_ctr X)..a1, (W y : ℂ) * e (φ y))
    (∫ y in a2..(u_ctr X + T_ctr X), (W y : ℂ) * e (φ y))
  have hadd_tail : ((60 + 10 * Mw1_w0) / M) * (1 / Real.sqrt α) +
      ((60 + 10 * Mw1_w0) / M) * (1 / Real.sqrt α) =
      ((120 + 20 * Mw1_w0) / M) * (1 / Real.sqrt α) := by ring
  have hdist_rhs : ((120 + 20 * Mw1_w0) / M +
       (2 * M ^ 2 * (6 / (5 * Real.pi) * Mw1_w0 * Real.sqrt (56 * Real.pi / 5)) +
        (D0 3 / 3) * M ^ 4 * (Real.sqrt (56 * Real.pi / 5)) ^ 3) / Real.sqrt X) *
      (1 / Real.sqrt α) =
      ((120 + 20 * Mw1_w0) / M) * (1 / Real.sqrt α) +
      ((2 * M ^ 2 * (6 / (5 * Real.pi) * Mw1_w0 * Real.sqrt (56 * Real.pi / 5)) +
        (D0 3 / 3) * M ^ 4 * (Real.sqrt (56 * Real.pi / 5)) ^ 3) / Real.sqrt X) *
      (1 / Real.sqrt α) := by ring
  linarith only [hn1, hn2, hleft, hright, hcore_diff, hadd_tail, hdist_rhs]

end Conjectures.Cuts.RefuteSI13V2
