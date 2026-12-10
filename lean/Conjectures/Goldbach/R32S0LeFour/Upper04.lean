import Conjectures.Goldbach.R32S0LeFour.Batch14
import Mathlib
import Conjectures.Goldbach.R32S0LeFour.Upper01
import Conjectures.Goldbach.R32S0LeFour.Upper03
import Conjectures.Goldbach.R32S0LeFour.TotientBound

/- Adapted for version 4.36 and regrouped from elliotglazer/ternary-goldbach
   commit 3ca2fcf7e3dd1897ff242d8e482aa7f82abe263b, Apache License 2.0.
   Elliot Glazer and contributors, building on Charlie Reams,
   Copyright 2026 Charlie Reams, and the proof by Harald Helfgott. -/

-- TernaryGoldbach.Explicit.Datum
noncomputable section
open Complex MeasureTheory Set Filter Asymptotics Metric
open scoped Real Topology ArithmeticFunction.vonMangoldt Interval

namespace TernaryGoldbach.Explicit

structure LDatum (f : ℂ → ℂ) (B : ℝ → ℝ) (D CR : ℝ) : Prop where
  diff : Differentiable ℂ f
  center_ge : ∀ T : ℝ, 0.355 ≤ ‖f (2 + T * I)‖
  center_lt : ∀ T : ℝ, ‖f (2 + T * I)‖ < B T
  bound : ∀ T : ℝ, ∀ w ∈ closedBall (2 + T * I) 10, ‖f w‖ ≤ B T
  B_ge : ∀ T : ℝ, 1 ≤ B T
  B_mono : ∀ T T' : ℝ, |T| ≤ |T'| → B T ≤ B T'
  logB_lin : ∀ T : ℝ, Real.log (B T / 0.355) ≤ D + 37 + 2.6 * |T|
  D_nonneg : 0 ≤ D
  nz_strip : ∀ s : ℂ, -1 < s.re → s.re < 0 → f s ≠ 0
  nz_right : ∀ s : ℂ, 1 < s.re → f s ≠ 0
  right_bound : ∀ y : ℝ, ‖logDeriv f (((3 / 2 : ℝ) : ℂ) + y * I)‖ ≤ CR

theorem LB_monoD {f : ℂ → ℂ} {B : ℝ → ℝ} {D CR : ℝ} (hd : LDatum f B D CR) {T T' : ℝ}
    (h : |T| ≤ |T'|) : Real.log (B T / 0.355) ≤ Real.log (B T' / 0.355) := by
  have hB := hd.B_ge T
  exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (hd.B_mono T T' h) (by norm_num))

theorem logDeriv_nearD {f : ℂ → ℂ} {B : ℝ → ℝ} {D CR : ℝ} (hd : LDatum f B D CR) {T : ℝ} {z : ℂ} (hz : z ∈ closedBall (2 + T * I) (10 / 4))
    (hLz : f z ≠ 0) :
    ‖logDeriv f z - ∑ u ∈ zerosIn f (2 + T * I) 10 (10 / 2),
        ((divB f (2 + T * I) 10 u).toNat : ℂ) / (z - u)‖ ≤
      4.8 * Real.log (B T / 0.355) := by
  have hc := hd.center_ge T
  have hc0 : f (2 + T * I) ≠ 0 := by
    intro h; rw [h, norm_zero] at hc; norm_num at hc
  have hB := hd.B_ge T
  have hcB : ‖f (2 + T * I)‖ < B T := hd.center_lt T
  have h := landau (hd.diff) hc0 (by norm_num : (0:ℝ) < 10)
    (fun w hw => hd.bound _ _ hw) hcB hz hLz
  refine h.trans ?_
  have hpos : 0 < B T / ‖f (2 + T * I)‖ := div_pos (by linarith) (by linarith)
  have hle : Real.log (B T / ‖f (2 + T * I)‖) ≤ Real.log (B T / 0.355) :=
    Real.log_le_log hpos (div_le_div_of_nonneg_left (by linarith) (by norm_num) hc)
  calc 48 * Real.log (B T / ‖f (2 + T * I)‖) / 10
      = 4.8 * Real.log (B T / ‖f (2 + T * I)‖) := by ring
    _ ≤ 4.8 * Real.log (B T / 0.355) := by gcongr

theorem zero_count_5D {f : ℂ → ℂ} {B : ℝ → ℝ} {D CR : ℝ} (hd : LDatum f B D CR) (T : ℝ) :
    ((∑ᶠ u, MeromorphicOn.divisor f (closedBall (2 + T * I) |(5 : ℝ)|) u : ℤ) : ℝ) ≤
      Real.log (B T / 0.355) / Real.log 2 := by
  have hc := hd.center_ge T
  have hc0 : f (2 + T * I) ≠ 0 := by
    intro h; rw [h, norm_zero] at hc; norm_num at hc
  have hB := hd.B_ge T
  have hf : AnalyticOnNhd ℂ f (closedBall (2 + T * I) |(10 : ℝ)|) := fun z _ =>
    (hd.diff).analyticAt z
  have h := hf.sum_divisor_le (r := 5) (R := 10) (by norm_num) (by norm_num) (by linarith) hc0
    (fun w hw => hd.bound _ _ (sphere_subset_closedBall (by
      rwa [abs_of_pos (by norm_num : (0:ℝ) < 10)] at hw)))
  refine h.trans ?_
  have hpos : 0 < B T / ‖f (2 + T * I)‖ := div_pos (by linarith) (by linarith)
  have hle : Real.log (B T / ‖f (2 + T * I)‖) ≤ Real.log (B T / 0.355) :=
    Real.log_le_log hpos (div_le_div_of_nonneg_left (by linarith) (by norm_num) hc)
  rw [show (10:ℝ) / 5 = 2 by norm_num]
  exact div_le_div_of_nonneg_right hle (Real.log_nonneg (by norm_num))

noncomputable def zerosRectD (f : ℂ → ℂ) (T : ℝ) : Finset ℂ :=
  (zerosIn f 2 (RT T) (RT T / 2)).filter
    (fun u => (zT T).re < u.re ∧ u.re < (wT T).re ∧ (zT T).im < u.im ∧ u.im < (wT T).im)

noncomputable def multRectD (f : ℂ → ℂ) (T : ℝ) (u : ℂ) : ℕ :=
  (divB f 2 (RT T) u).toNat

theorem rect_identityD {f : ℂ → ℂ} {B : ℝ → ℝ} {D CR : ℝ} (hd : LDatum f B D CR) {φ : ℝ → ℂ} {K c : ℝ} (hφ : GoodSmoothing φ K c) {x : ℝ} (hx : 0 < x) {T : ℝ}
    (hT : 0 < T)
    (hbot : ∀ σ ∈ [[(-1 / 2 : ℝ), 3 / 2]], f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) ≠ 0)
    (htop : ∀ σ ∈ [[(-1 / 2 : ℝ), 3 / 2]], f ((σ : ℂ) + ((T : ℝ) : ℂ) * I) ≠ 0) :
    rectInt (fun s => logDeriv f s * (mellin φ s * (x : ℂ) ^ s)) (zT T) (wT T) =
      2 * π * I * ∑ u ∈ zerosRectD f T, (multRectD f T u : ℂ) * (mellin φ u * (x : ℂ) ^ u) := by
  have hf : Differentiable ℂ f := hd.diff
  have hf2 : f 2 ≠ 0 :=
    hd.nz_right _ (by norm_num)
  have hR : 0 < RT T := by unfold RT; linarith
  have hrect : [[(zT T).re, (wT T).re]] ×ℂ [[(zT T).im, (wT T).im]] ⊆ Metric.ball 2 (RT T / 2) := by
    intro s hs
    rw [mem_reProdIm, zT_re, wT_re, zT_im, wT_im, Set.uIcc_of_le (by norm_num),
      Set.uIcc_of_le (by linarith)] at hs
    rw [Metric.mem_ball, dist_eq_norm, RT]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat, sub_zero]
    have h1 : |s.re - 2| ≤ 5 / 2 := by rw [abs_le]; constructor <;> linarith [hs.1.1, hs.1.2]
    have h2 : |s.im| ≤ T := by rw [abs_le]; constructor <;> linarith [hs.2.1, hs.2.2]
    linarith
  have hbd : NoZerosOnSides f (zT T) (wT T) := by
    refine ⟨fun σ hσ => ?_, fun σ hσ => ?_, fun y _ => ?_, fun y _ => ?_⟩
    · rw [zT_re, wT_re] at hσ; simpa using hbot σ hσ
    · rw [zT_re, wT_re] at hσ; simpa using htop σ hσ
    · exact hd.nz_right _ (by simp; norm_num)
    · exact hd.nz_strip _ (by simp; norm_num) (by simp; norm_num)
  set U : Set ℂ := {s | -1 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hsubU : [[(zT T).re, (wT T).re]] ×ℂ [[(zT T).im, (wT T).im]] ⊆ U := by
    intro s hs
    rw [mem_reProdIm, zT_re, wT_re, Set.uIcc_of_le (by norm_num)] at hs
    show -1 < s.re; linarith [hs.1.1]
  have hh : DifferentiableOn ℂ (fun s => mellin φ s * (x : ℂ) ^ s) U := by
    intro s hs
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    exact ((hφ.diff s hs).mul
      (differentiableAt_id.const_cpow (Or.inl hx0))).differentiableWithinAt
  exact rectInt_logDeriv_mul hf hR hf2 (by simp; norm_num) (by simp; linarith) hrect hbd hUo hsubU hh

theorem norm_logDeriv_leD {f : ℂ → ℂ} {B : ℝ → ℝ} {D CR : ℝ} (hd : LDatum f B D CR) {T : ℝ} {z : ℂ} (hz : z ∈ Metric.closedBall (2 + T * I) (10 / 4)) {δ : ℝ}
    (hδ : 0 < δ) (hfar : ∀ u ∈ zerosIn f (2 + T * I) 10 (10 / 2), δ ≤ ‖z - u‖)
    (hLz : f z ≠ 0) :
    ‖logDeriv f z‖ ≤
      Real.log (B T / 0.355) / Real.log 2 / δ + 4.8 * Real.log (B T / 0.355) := by
  have hf := hd.diff
  have h1 := logDeriv_nearD hd hz hLz
  set Z := zerosIn f (2 + T * I) 10 (10 / 2)
  have hsum : ‖∑ u ∈ Z, ((divB f (2 + T * I) 10 u).toNat : ℂ) / (z - u)‖ ≤
      (∑ u ∈ Z, (divB f (2 + T * I) 10 u).toNat : ℕ) / δ := by
    refine (norm_sum_le _ _).trans ?_
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_left (by positivity) hδ (hfar u hu)
  have hcnt := sum_zerosIn_le hf (c := 2 + T * I) (R := 10) (r := 10 / 2) (by norm_num) (by norm_num)
  have h5 := zero_count_5D hd T
  rw [show (10 : ℝ) / 2 = 5 by norm_num] at hcnt
  have hcnt' : ((∑ u ∈ Z, (divB f (2 + T * I) 10 u).toNat : ℕ) : ℝ) ≤
      Real.log (B T / 0.355) / Real.log 2 := by
    have : Z = zerosIn f (2 + T * I) 10 5 := by
      simp only [Z]; norm_num
    rw [this]; exact hcnt.trans h5
  calc ‖logDeriv f z‖
      ≤ ‖∑ u ∈ Z, ((divB f (2 + T * I) 10 u).toNat : ℂ) / (z - u)‖ +
          ‖logDeriv f z - ∑ u ∈ Z, ((divB f (2 + T * I) 10 u).toNat : ℂ) / (z - u)‖ := by
        have := norm_add_le (∑ u ∈ Z, ((divB f (2 + T * I) 10 u).toNat : ℂ) / (z - u))
          (logDeriv f z - ∑ u ∈ Z, ((divB f (2 + T * I) 10 u).toNat : ℂ) / (z - u))
        rwa [add_sub_cancel] at this
    _ ≤ Real.log (B T / 0.355) / Real.log 2 / δ + 4.8 * Real.log (B T / 0.355) := by
        refine add_le_add (hsum.trans ?_) h1
        exact div_le_div_of_nonneg_right hcnt' hδ.le

theorem mem_zerosIn_of_zeroD {f : ℂ → ℂ} {B : ℝ → ℝ} {D CR : ℝ} (hd : LDatum f B D CR) {c u : ℂ}
    {R r : ℝ} (hrR : r ≤ R) (hu : ‖u - c‖ < r) (hLu : f u = 0) :
    u ∈ zerosIn f c R r := by
  have hf := hd.diff
  have huR : u ∈ Metric.closedBall c R := by
    rw [Metric.mem_closedBall, dist_eq_norm]; linarith
  rw [zerosIn, Finset.mem_filter, Set.Finite.mem_toFinset, Function.mem_support]
  refine ⟨?_, hu⟩
  rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
    (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (Metric.closedBall c R)) huR]
  intro h
  have hord : analyticOrderAt f u ≠ 0 := by
    rw [Ne, (hf.analyticAt u).analyticOrderAt_eq_zero]; exact not_not.2 hLu
  have hfin : analyticOrderAt f u ≠ ⊤ := by
    have h2 : f 2 ≠ 0 :=
      hd.nz_right _ (by norm_num)
    have hc0 : analyticOrderAt f 2 ≠ ⊤ := by
      rw [(hf.analyticAt 2).analyticOrderAt_eq_zero.2 h2]; simp
    exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected
      (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f Set.univ)
      isPreconnected_univ (Set.mem_univ 2) (Set.mem_univ u) hc0
  apply hord
  revert h
  cases hk : analyticOrderAt f u with
  | top => exact absurd hk hfin
  | coe n => simp

theorem norm_logDeriv_leftD {f : ℂ → ℂ} {B : ℝ → ℝ} {D CR : ℝ} (hd : LDatum f B D CR) (y : ℝ) :
    ‖logDeriv f (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤
      Real.log (B y / 0.355) / Real.log 2 / (1 / 2) + 4.8 * Real.log (B y / 0.355) := by
  set z : ℂ := ((-1 / 2 : ℝ) : ℂ) + y * I with hz
  have hzc : z ∈ Metric.closedBall (2 + y * I) (10 / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm, hz]
    have : ((-1 / 2 : ℝ) : ℂ) + y * I - (2 + y * I) = ((-5 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hLz : f z ≠ 0 := hd.nz_strip _ (by simp [hz]; norm_num)
    (by simp [hz]; norm_num)
  refine norm_logDeriv_leD hd hzc (by norm_num) (fun u hu => ?_) hLz
  have hLu : f u = 0 := by
    have hf := hd.diff
    obtain ⟨hur, hu0⟩ := mem_zerosIn hu
    have huR : u ∈ Metric.closedBall (2 + y * I) 10 := by
      rw [Metric.mem_closedBall, dist_eq_norm]; linarith
    rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (Metric.closedBall _ 10)) huR] at hu0
    by_contra hne
    exact hu0 (by rw [(hf.analyticAt u).analyticOrderAt_eq_zero.2 hne]; simp)
  have hre : u.re ≤ -1 ∨ 0 ≤ u.re := by
    by_contra hcon
    push Not at hcon
    exact hd.nz_strip _ hcon.1 hcon.2 hLu
  have := Complex.abs_re_le_norm (z - u)
  have hzre : z.re = -1 / 2 := by simp [hz]
  rw [Complex.sub_re, hzre] at this
  rcases hre with h | h
  · rw [abs_of_nonneg (by linarith)] at this; linarith
  · rw [abs_of_nonpos (by linarith)] at this; linarith

theorem zero_count_rD {f : ℂ → ℂ} {B : ℝ → ℝ} {D CR : ℝ} (hd : LDatum f B D CR) (T : ℝ) {r : ℝ} (hr : 0 < r) (hr10 : r < 10) :
    ((∑ᶠ u, MeromorphicOn.divisor f (Metric.closedBall (2 + T * I) |r|) u : ℤ) : ℝ) ≤
      Real.log (B T / 0.355) / Real.log (10 / r) := by
  have hc := hd.center_ge T
  have hc0 : f (2 + T * I) ≠ 0 := by
    intro h; rw [h, norm_zero] at hc; norm_num at hc
  have hB := hd.B_ge T
  have hf : AnalyticOnNhd ℂ f (Metric.closedBall (2 + T * I) |(10 : ℝ)|) := fun z _ =>
    (hd.diff).analyticAt z
  have h := hf.sum_divisor_le (r := r) (R := 10) (by rw [abs_of_pos hr]; exact hr)
    (by rw [abs_of_pos hr, abs_of_pos (by norm_num : (0:ℝ) < 10)]; exact hr10) (by linarith) hc0
    (fun w hw => hd.bound _ _ (Metric.sphere_subset_closedBall (by
      rwa [abs_of_pos (by norm_num : (0:ℝ) < 10)] at hw)))
  refine h.trans ?_
  have hpos : 0 < B T / ‖f (2 + T * I)‖ := div_pos (by linarith) (by linarith)
  have hle : Real.log (B T / ‖f (2 + T * I)‖) ≤ Real.log (B T / 0.355) :=
    Real.log_le_log hpos (div_le_div_of_nonneg_left (by linarith) (by norm_num) hc)
  exact div_le_div_of_nonneg_right hle (Real.log_nonneg (by rw [le_div_iff₀ hr]; linarith))

noncomputable def HkD (B : ℝ → ℝ) (k : ℕ) : ℝ :=
  Real.log (B (k + 1) / 0.355) *
    ((2 * (2 * Real.log (B (k + 1) / 0.355) / Real.log (10 / 6)) + 2) / Real.log 2 + 4.8)

theorem good_heightD {f : ℂ → ℂ} {B : ℝ → ℝ} {D CR : ℝ} (hd : LDatum f B D CR) (k : ℕ) :
    ∃ T ∈ Icc (k : ℝ) (k + 1), ∀ σ ∈ [[(-1 / 2 : ℝ), 3 / 2]],
      (f ((σ : ℂ) + ((T : ℝ) : ℂ) * I) ≠ 0 ∧
        f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) ≠ 0) ∧
      (‖logDeriv f ((σ : ℂ) + ((T : ℝ) : ℂ) * I)‖ ≤ HkD B k ∧
        ‖logDeriv f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ HkD B k) := by
  have hf := hd.diff
  set k' : ℝ := k + 1 / 2 with hk'
  set Wp := zerosIn f (2 + (k' : ℂ) * I) 12 6 with hWp
  set Wm := zerosIn f (2 + ((-k' : ℝ) : ℂ) * I) 12 6 with hWm
  set A : Finset ℝ := Wp.image Complex.im ∪ Wm.image (fun u => -u.im) with hA
  set LBk := Real.log (B (k + 1) / 0.355) with hLBk
  have hLB0 : 0 < LBk := by
    have := hd.B_ge ((k : ℝ) + 1)
    exact Real.log_pos (by rw [lt_div_iff₀ (by norm_num)]; linarith)
  have hlog106 : 0 < Real.log (10 / 6) := Real.log_pos (by norm_num)

  have hcardW : ∀ (T0 : ℝ), |T0| ≤ (k : ℝ) + 1 →
      ((zerosIn f (2 + (T0 : ℂ) * I) 12 6).card : ℝ) ≤ LBk / Real.log (10 / 6) := by
    intro T0 hT0
    refine (card_zerosIn_le hf).trans ?_
    refine (sum_zerosIn_le hf (by norm_num) (by norm_num)).trans ?_
    refine (zero_count_rD hd T0 (by norm_num) (by norm_num)).trans ?_
    exact div_le_div_of_nonneg_right (LB_monoD hd (by rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ k + 1)]; exact hT0))
      hlog106.le
  have hk'abs : |k'| ≤ (k : ℝ) + 1 := by rw [hk', abs_of_nonneg (by positivity)]; linarith
  have hAcard : (A.card : ℝ) ≤ 2 * LBk / Real.log (10 / 6) := by
    have h1 : (A.card : ℝ) ≤ Wp.card + Wm.card := by
      have := Finset.card_union_le (Wp.image Complex.im) (Wm.image (fun u => -u.im))
      have h2 := Finset.card_image_le (s := Wp) (f := Complex.im)
      have h3 := Finset.card_image_le (s := Wm) (f := fun u : ℂ => -u.im)
      exact_mod_cast this.trans (add_le_add h2 h3)
    have hp : (Wp.card : ℝ) ≤ LBk / Real.log (10 / 6) := hcardW k' hk'abs
    have hm : (Wm.card : ℝ) ≤ LBk / Real.log (10 / 6) := hcardW (-k') (by rw [abs_neg]; exact hk'abs)
    have : (2 * LBk / Real.log (10 / 6)) = LBk / Real.log (10 / 6) + LBk / Real.log (10 / 6) := by ring
    linarith
  obtain ⟨T, hT, hfar⟩ := exists_far_point A k
  set δ := 1 / (2 * (A.card : ℝ) + 2) with hδ
  have hδ0 : 0 < δ := by positivity
  set δk := 1 / (2 * (2 * LBk / Real.log (10 / 6)) + 2) with hδk
  have hδkδ : δk ≤ δ := by
    rw [hδk, hδ]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hδk0 : 0 < δk := by positivity
  have hTabs : |T| ≤ (k : ℝ) + 1 := by rw [abs_of_nonneg (by linarith [hT.1])]; exact hT.2
  refine ⟨T, hT, fun σ hσ => ?_⟩
  rw [Set.uIcc_of_le (by norm_num)] at hσ

  have key : ∀ (S : ℝ), (S = T ∨ S = -T) →
      (∀ u ∈ zerosIn f (2 + (S : ℂ) * I) 10 (10 / 2), δ ≤ ‖((σ : ℂ) + (S : ℂ) * I) - u‖) := by
    intro S hS u hu
    have hLu : f u = 0 := by
      obtain ⟨hur, hu0⟩ := mem_zerosIn hu
      have huR : u ∈ Metric.closedBall (2 + (S : ℂ) * I) 10 := by
        rw [Metric.mem_closedBall, dist_eq_norm]; linarith
      rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
        (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (Metric.closedBall _ 10)) huR] at hu0
      by_contra hne
      exact hu0 (by rw [(hf.analyticAt u).analyticOrderAt_eq_zero.2 hne]; simp)
    have hur := (mem_zerosIn hu).1
    have him := Complex.abs_im_le_norm (((σ : ℂ) + (S : ℂ) * I) - u)
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_add, add_zero] at him
    rcases hS with hS | hS <;> subst S
    ·
      have huW : u ∈ Wp := by
        refine mem_zerosIn_of_zeroD hd (by norm_num) ?_ hLu
        have : ‖u - (2 + (k' : ℂ) * I)‖ ≤ ‖u - (2 + (T : ℂ) * I)‖ + ‖((T - k' : ℝ) : ℂ) * I‖ := by
          calc ‖u - (2 + (k' : ℂ) * I)‖ = ‖(u - (2 + (T : ℂ) * I)) + ((T - k' : ℝ) : ℂ) * I‖ := by
                congr 1; push_cast; ring
            _ ≤ _ := norm_add_le _ _
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at this
        have hTk : |T - k'| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hT.1, hT.2]
        rw [show (10:ℝ) / 2 = 5 by norm_num] at hur
        linarith
      have := hfar u.im (Finset.mem_union_left _ (Finset.mem_image_of_mem _ huW))
      linarith
    · have huW : u ∈ Wm := by
        refine mem_zerosIn_of_zeroD hd (by norm_num) ?_ hLu
        have : ‖u - (2 + ((-k' : ℝ) : ℂ) * I)‖ ≤ ‖u - (2 + ((-T : ℝ) : ℂ) * I)‖ +
            ‖((k' - T : ℝ) : ℂ) * I‖ := by
          calc ‖u - (2 + ((-k' : ℝ) : ℂ) * I)‖ =
              ‖(u - (2 + ((-T : ℝ) : ℂ) * I)) + ((k' - T : ℝ) : ℂ) * I‖ := by
                congr 1; push_cast; ring
            _ ≤ _ := norm_add_le _ _
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at this
        have hTk : |k' - T| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hT.1, hT.2]
        rw [show (10:ℝ) / 2 = 5 by norm_num] at hur
        linarith
      have := hfar (-u.im) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ huW))
      rw [show T - -u.im = -(-T - u.im) by ring, abs_neg] at this
      linarith
  have hz : ∀ (S : ℝ), (S = T ∨ S = -T) →
      ((σ : ℂ) + (S : ℂ) * I) ∈ Metric.closedBall (2 + (S : ℂ) * I) (10 / 4) := by
    intro S _
    rw [Metric.mem_closedBall, dist_eq_norm]
    have : (σ : ℂ) + (S : ℂ) * I - (2 + (S : ℂ) * I) = ((σ - 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hσ.1, hσ.2]
  have hne : ∀ (S : ℝ), (S = T ∨ S = -T) → f ((σ : ℂ) + (S : ℂ) * I) ≠ 0 := by
    intro S hS h0
    have hmem : ((σ : ℂ) + (S : ℂ) * I) ∈ zerosIn f (2 + (S : ℂ) * I) 10 (10 / 2) := by
      refine mem_zerosIn_of_zeroD hd (by norm_num) ?_ h0
      have := hz S hS
      rw [Metric.mem_closedBall, dist_eq_norm] at this
      linarith
    have := key S hS _ hmem
    rw [sub_self, norm_zero] at this
    linarith
  have hbound : ∀ (S : ℝ), (S = T ∨ S = -T) →
      ‖logDeriv f ((σ : ℂ) + (S : ℂ) * I)‖ ≤ HkD B k := by
    intro S hS
    have habs : |S| ≤ (k : ℝ) + 1 := by rcases hS with hS | hS <;> subst S <;> simp [hTabs]
    refine (norm_logDeriv_leD hd (hz S hS) hδ0 (key S hS) (hne S hS)).trans ?_
    have hLB := LB_monoD hd (T := S) (T' := (k : ℝ) + 1)
      (by rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ k + 1)]; exact habs)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hLBS0 : 0 ≤ Real.log (B S / 0.355) := by
      have := hd.B_ge S
      exact Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
    unfold HkD
    rw [← hLBk] at hLB ⊢
    have h1 : Real.log (B S / 0.355) / Real.log 2 / δ ≤ LBk / Real.log 2 / δk := by
      gcongr
    have h2 : LBk / Real.log 2 / δk = LBk * ((2 * (2 * LBk / Real.log (10 / 6)) + 2) / Real.log 2) := by
      rw [hδk]; field_simp
    nlinarith
  exact ⟨⟨hne T (Or.inl rfl), hne (-T) (Or.inr rfl)⟩, hbound T (Or.inl rfl), hbound (-T) (Or.inr rfl)⟩

noncomputable def hIntD (f : ℂ → ℂ) (φ : ℝ → ℂ) (x : ℝ) (s : ℂ) : ℂ :=
  logDeriv f s * (mellin φ s * (x : ℂ) ^ s)

theorem continuous_logDeriv_lineD {f : ℂ → ℂ} {B : ℝ → ℝ} {D CR : ℝ} (hd : LDatum f B D CR)
    (σ : ℝ) (hne : ∀ y : ℝ, f ((σ : ℂ) + y * I) ≠ 0) :
    Continuous fun y : ℝ => logDeriv f ((σ : ℂ) + y * I) := by
  have hf := hd.diff
  have hd : Continuous (deriv f) :=
    continuous_iff_continuousAt.2 fun z => (hf.analyticAt z).deriv.continuousAt
  have e : (fun y : ℝ => logDeriv f ((σ : ℂ) + y * I)) =
      fun y : ℝ => deriv f ((σ : ℂ) + y * I) / f ((σ : ℂ) + y * I) := by
    ext y; rw [logDeriv_apply]
  rw [e]
  exact (hd.comp (by fun_prop)).div (hf.continuous.comp (by fun_prop)) hne

theorem integrable_hIntD_right {f : ℂ → ℂ} {B : ℝ → ℝ} {D CR : ℝ} (hd : LDatum f B D CR)
    {φ : ℝ → ℂ} {K c : ℝ} (hφ : GoodSmoothing φ K c) {x : ℝ} (hx : 0 < x) :
    Integrable fun y : ℝ => hIntD f φ x (((3 / 2 : ℝ) : ℂ) + y * I) := by
  have hGi := hφ.integrable_line (σ := 3 / 2) (by norm_num) le_rfl
  have hc : Continuous fun y : ℝ => hIntD f φ x (((3 / 2 : ℝ) : ℂ) + y * I) := by
    unfold hIntD
    refine (continuous_logDeriv_lineD hd (3 / 2) fun y =>
      hd.nz_right _ (by simp; norm_num)).mul
      ((hφ.continuous_line (σ := 3 / 2) (by norm_num)).mul ?_)
    exact continuous_iff_continuousAt.2 fun y =>
      (continuousAt_const_cpow (Complex.ofReal_ne_zero.2 hx.ne')).comp (by fun_prop)
  refine (hGi.norm.const_mul (CR * x ^ (3 / 2 : ℝ))).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [hIntD, norm_mul, norm_mul, norm_cpow_x hx]
  have h1 := hd.right_bound y
  have hre : (((3 / 2 : ℝ) : ℂ) + y * I).re = 3 / 2 := by simp
  rw [hre]
  have hx0 : 0 ≤ x ^ (3 / 2 : ℝ) := by positivity
  calc ‖logDeriv f (((3 / 2 : ℝ) : ℂ) + y * I)‖ *
        (‖mellin φ (((3 / 2 : ℝ) : ℂ) + y * I)‖ * x ^ (3 / 2 : ℝ))
      ≤ CR * (‖mellin φ (((3 / 2 : ℝ) : ℂ) + y * I)‖ * x ^ (3 / 2 : ℝ)) := by gcongr
    _ = CR * x ^ (3 / 2 : ℝ) * ‖mellin φ (((3 / 2 : ℝ) : ℂ) + y * I)‖ := by ring

theorem integrable_hIntD_left {f : ℂ → ℂ} {B : ℝ → ℝ} {D CR : ℝ} (hd : LDatum f B D CR) {φ : ℝ → ℂ} {K c : ℝ} (hφ : GoodSmoothing φ K c) {x : ℝ} (hx : 0 < x) :
    Integrable fun y : ℝ => hIntD f φ x (((-1 / 2 : ℝ) : ℂ) + y * I) := by
  have hc : Continuous fun y : ℝ => hIntD f φ x (((-1 / 2 : ℝ) : ℂ) + y * I) := by
    unfold hIntD
    refine (continuous_logDeriv_lineD hd (-1 / 2) fun y =>
      hd.nz_strip _ (by simp; norm_num) (by simp; norm_num)).mul
      ((hφ.continuous_line (σ := -1 / 2) (by norm_num)).mul ?_)
    exact continuous_iff_continuousAt.2 fun y =>
      (continuousAt_const_cpow (Complex.ofReal_ne_zero.2 hx.ne')).comp (by fun_prop)
  set c1 : ℝ := 2 / Real.log 2 + 4.8 with hc1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc0 := hφ.c_pos
  set A : ℝ := c1 * (|D| + 37) * K * x ^ (-1 / 2 : ℝ) with hA
  set Bc : ℝ := c1 * 2.6 / (c / 2) * K * x ^ (-1 / 2 : ℝ) with hBc
  have hK : 0 ≤ K := hφ.K_nonneg
  have hint : Integrable fun y : ℝ => A * Real.exp (-(c * |y|)) + Bc * Real.exp (-(c / 2 * |y|)) :=
    ((integrable_exp_neg_abs hc0).const_mul A).add
      ((integrable_exp_neg_abs (by linarith)).const_mul Bc)
  refine hint.mono' hc.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [hIntD, norm_mul, norm_mul, norm_cpow_x hx]
  have hre : (((-1 / 2 : ℝ) : ℂ) + y * I).re = -1 / 2 := by simp
  have him : (((-1 / 2 : ℝ) : ℂ) + y * I).im = y := by simp
  rw [hre]
  have h1 := norm_logDeriv_leftD hd y
  have hLB := hd.logB_lin y
  have hG := hφ.strip (((-1 / 2 : ℝ) : ℂ) + y * I) (by rw [hre]) (by rw [hre]; norm_num)
  rw [him] at hG
  have hLB0 : 0 ≤ Real.log (B y / 0.355) := by
    have := hd.B_ge y
    exact Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hlogd : ‖logDeriv f (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ c1 * (|D| + 37 + 2.6 * |y|) := by
    refine h1.trans ?_
    have e : Real.log (B y / 0.355) / Real.log 2 / (1 / 2) + 4.8 * Real.log (B y / 0.355) =
        c1 * Real.log (B y / 0.355) := by rw [hc1]; field_simp
    rw [e]
    have hc10 : 0 ≤ c1 := by rw [hc1]; have := div_nonneg (by norm_num : (0:ℝ) ≤ 2) hlog2.le; linarith
    exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (D)]) hc10
  have hxp : 0 ≤ x ^ (-1 / 2 : ℝ) := by positivity
  have hy : |y| ≤ Real.exp (c / 2 * |y|) / (c / 2) := by
    rw [le_div_iff₀ (by linarith)]
    have := Real.add_one_le_exp (c / 2 * |y|); nlinarith [abs_nonneg y]
  have hexp : Real.exp (c / 2 * |y|) * Real.exp (-(c * |y|)) = Real.exp (-(c / 2 * |y|)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hc10 : 0 ≤ c1 := by rw [hc1]; have := div_nonneg (by norm_num : (0:ℝ) ≤ 2) hlog2.le; linarith
  calc ‖logDeriv f (((-1 / 2 : ℝ) : ℂ) + y * I)‖ *
        (‖mellin φ (((-1 / 2 : ℝ) : ℂ) + y * I)‖ * x ^ (-1 / 2 : ℝ))
      ≤ c1 * (|D| + 37 + 2.6 * |y|) * (K * Real.exp (-(c * |y|)) * x ^ (-1 / 2 : ℝ)) := by
        gcongr
    _ = A * Real.exp (-(c * |y|)) + c1 * 2.6 * K * x ^ (-1 / 2 : ℝ) *
          (|y| * Real.exp (-(c * |y|))) := by rw [hA]; ring
    _ ≤ A * Real.exp (-(c * |y|)) + c1 * 2.6 * K * x ^ (-1 / 2 : ℝ) *
          (Real.exp (c / 2 * |y|) / (c / 2) * Real.exp (-(c * |y|))) := by
        gcongr
    _ = A * Real.exp (-(c * |y|)) + Bc * Real.exp (-(c / 2 * |y|)) := by
        rw [hBc, ← hexp]; ring

theorem HkD_le {f : ℂ → ℂ} {B : ℝ → ℝ} {D CR : ℝ} (hd : LDatum f B D CR) (k : ℕ) :
    HkD B k ≤ (D + 40 + 2.6 * k) * ((4 * (D + 40 + 2.6 * k) / 0.51 + 2) / 0.69 + 4.8) := by
  have hL := hd.logB_lin ((k : ℝ) + 1)
  rw [abs_of_nonneg (by positivity)] at hL
  set P := Real.log (B ((k : ℝ) + 1) / 0.355) with hP
  have hP0 : 0 ≤ P := by
    have := hd.B_ge ((k : ℝ) + 1)
    exact Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hPle : P ≤ D + 40 + 2.6 * k := by linarith
  have hl106 : 0.51 ≤ Real.log (10 / 6) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_bound' (x := 0.51) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith
  have hl2 : 0.69 ≤ Real.log 2 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_bound' (x := 0.69) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith
  unfold HkD
  rw [← hP]
  have hD := hd.D_nonneg
  have h1 : 2 * (2 * P / Real.log (10 / 6)) + 2 ≤ 4 * (D + 40 + 2.6 * k) / 0.51 + 2 := by
    have hl0 : 0 < Real.log (10 / 6) := by linarith
    have : 2 * P / Real.log (10 / 6) ≤ 2 * (D + 40 + 2.6 * k) / 0.51 :=
      calc 2 * P / Real.log (10 / 6) ≤ 2 * P / 0.51 :=
            div_le_div_of_nonneg_left (by linarith) (by norm_num) hl106
        _ ≤ 2 * (D + 40 + 2.6 * k) / 0.51 := div_le_div_of_nonneg_right (by linarith) (by norm_num)
    have e4 : 4 * (D + 40 + 2.6 * k) / 0.51 = 2 * (2 * (D + 40 + 2.6 * k) / 0.51) := by ring
    linarith
  have h2 : (2 * (2 * P / Real.log (10 / 6)) + 2) / Real.log 2 ≤
      (4 * (D + 40 + 2.6 * k) / 0.51 + 2) / 0.69 := by
    have h0 : 0 ≤ 2 * (2 * P / Real.log (10 / 6)) + 2 := by
      have : 0 ≤ 2 * P / Real.log (10 / 6) := div_nonneg (by linarith) (by linarith)
      linarith
    calc (2 * (2 * P / Real.log (10 / 6)) + 2) / Real.log 2
        ≤ (2 * (2 * P / Real.log (10 / 6)) + 2) / 0.69 := div_le_div_of_nonneg_left h0 (by norm_num) hl2
      _ ≤ _ := by gcongr
  have h3 : 0 ≤ (2 * (2 * P / Real.log (10 / 6)) + 2) / Real.log 2 + 4.8 := by
    have : 0 ≤ (2 * (2 * P / Real.log (10 / 6)) + 2) / Real.log 2 := by
      have : 0 ≤ 2 * P / Real.log (10 / 6) := div_nonneg (by linarith) (by linarith)
      exact div_nonneg (by linarith) (by linarith)
    linarith
  calc P * ((2 * (2 * P / Real.log (10 / 6)) + 2) / Real.log 2 + 4.8)
      ≤ (D + 40 + 2.6 * k) * ((2 * (2 * P / Real.log (10 / 6)) + 2) / Real.log 2 + 4.8) :=
        mul_le_mul_of_nonneg_right hPle h3
    _ ≤ _ := by gcongr

theorem tendsto_HkD_exp {f : ℂ → ℂ} {B : ℝ → ℝ} {D CR : ℝ} (hd : LDatum f B D CR) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ => HkD B k * Real.exp (-(c * k))) atTop (𝓝 0) := by
  set a := D + 40 with ha
  have hpoly : ∀ k : ℕ, HkD B k * Real.exp (-(c * k)) ≤
      ((a + 2.6 * k) * ((4 * (a + 2.6 * k) / 0.51 + 2) / 0.69 + 4.8)) * Real.exp (-(c * k)) :=
    fun k => mul_le_mul_of_nonneg_right (HkD_le hd k) (Real.exp_pos _).le
  have hnn : ∀ k : ℕ, 0 ≤ HkD B k * Real.exp (-(c * k)) := by
    intro k
    refine mul_nonneg ?_ (Real.exp_pos _).le
    unfold HkD
    have hP0 : 0 ≤ Real.log (B ((k : ℝ) + 1) / 0.355) := by
      have := hd.B_ge ((k : ℝ) + 1)
      exact Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
    have hl : 0 < Real.log (10 / 6) := Real.log_pos (by norm_num)
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  refine squeeze_zero hnn hpoly ?_

  have hlim : ∀ n : ℕ, Tendsto (fun k : ℕ => (k : ℝ) ^ n * Real.exp (-(c * k))) atTop (𝓝 0) := by
    intro n
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
      ((tendsto_natCast_atTop_atTop).const_mul_atTop hc)
    have h' := h.const_mul ((1 / c) ^ n)
    rw [mul_zero] at h'
    refine h'.congr fun k => ?_
    simp only [Function.comp]
    rw [← mul_assoc, ← mul_pow, show (1 / c : ℝ) * (c * (k : ℝ)) = k by field_simp]
  have e : ∀ k : ℕ, ((a + 2.6 * k) * ((4 * (a + 2.6 * k) / 0.51 + 2) / 0.69 + 4.8)) * Real.exp (-(c * k)) =
      (a * ((4 * a / 0.51 + 2) / 0.69 + 4.8)) * ((k : ℝ) ^ 0 * Real.exp (-(c * k))) +
      (2.6 * ((4 * a / 0.51 + 2) / 0.69 + 4.8) + a * (4 * 2.6 / 0.51 / 0.69)) *
        ((k : ℝ) ^ 1 * Real.exp (-(c * k))) +
      (2.6 * (4 * 2.6 / 0.51 / 0.69)) * ((k : ℝ) ^ 2 * Real.exp (-(c * k))) := by
    intro k; ring
  simp_rw [e]
  have := (((hlim 0).const_mul (a * ((4 * a / 0.51 + 2) / 0.69 + 4.8))).add
    ((hlim 1).const_mul (2.6 * ((4 * a / 0.51 + 2) / 0.69 + 4.8) + a * (4 * 2.6 / 0.51 / 0.69)))).add
    ((hlim 2).const_mul (2.6 * (4 * 2.6 / 0.51 / 0.69)))
  simpa using this

noncomputable def goodSeqD {f : ℂ → ℂ} {B : ℝ → ℝ} {D CR : ℝ} (hd : LDatum f B D CR) (k : ℕ) : ℝ :=
  Classical.choose (good_heightD hd (k + 1))

theorem goodSeqD_mem {f : ℂ → ℂ} {B : ℝ → ℝ} {D CR : ℝ} (hd : LDatum f B D CR) (k : ℕ) :
    goodSeqD hd k ∈ Icc ((k : ℝ) + 1) ((k : ℝ) + 2) := by
  have h := (Classical.choose_spec (good_heightD hd (k + 1))).1
  have e : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  show Classical.choose (good_heightD hd (k + 1)) ∈ _
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

set_option maxHeartbeats 1000000 in

theorem explicit_formulaD_seq {f : ℂ → ℂ} {B : ℝ → ℝ} {D CR : ℝ} (hd : LDatum f B D CR) {φ : ℝ → ℂ} {K c : ℝ} (hφ : GoodSmoothing φ K c) {x : ℝ} (hx : 0 < x) :
      Tendsto (fun k => ∑ u ∈ zerosRectD f (goodSeqD hd k), (multRectD f (goodSeqD hd k) u : ℂ) *
          (mellin φ u * (x : ℂ) ^ u))
        atTop (𝓝 ((1 / (2 * π) : ℂ) * ((∫ y : ℝ, hIntD f φ x (((3 / 2 : ℝ) : ℂ) + y * I)) -
          ∫ y : ℝ, hIntD f φ x (((-1 / 2 : ℝ) : ℂ) + y * I)))) := by
  set T := goodSeqD hd with hTdef
  have hT : ∀ k, T k ∈ Icc ((k + 1 : ℕ) : ℝ) ((k + 1 : ℕ) + 1) := fun k =>
    (Classical.choose_spec (good_heightD hd (k + 1))).1
  have hgood := fun k => (Classical.choose_spec (good_heightD hd (k + 1))).2
  have hT' : ∀ k : ℕ, T k ∈ Icc ((k : ℝ) + 1) ((k : ℝ) + 2) := goodSeqD_mem hd
  have hTpos : ∀ k, 0 < T k := fun k => by linarith [(hT' k).1, (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  set Rinf := ∫ y : ℝ, hIntD f φ x (((3 / 2 : ℝ) : ℂ) + y * I) with hRinf
  set Linf := ∫ y : ℝ, hIntD f φ x (((-1 / 2 : ℝ) : ℂ) + y * I) with hLinf
  set Sk := fun k => ∑ u ∈ zerosRectD f (T k), (multRectD f (T k) u : ℂ) * (mellin φ u * (x : ℂ) ^ u)
  set Bot := fun k => ∫ σ in (-1 / 2 : ℝ)..(3 / 2 : ℝ), hIntD f φ x ((σ : ℂ) + ((-T k : ℝ) : ℂ) * I)
  set Top := fun k => ∫ σ in (-1 / 2 : ℝ)..(3 / 2 : ℝ), hIntD f φ x ((σ : ℂ) + ((T k : ℝ) : ℂ) * I)
  set Right := fun k => ∫ y in (-T k)..(T k), hIntD f φ x (((3 / 2 : ℝ) : ℂ) + y * I)
  set Left := fun k => ∫ y in (-T k)..(T k), hIntD f φ x (((-1 / 2 : ℝ) : ℂ) + y * I)

  have hrect : ∀ k, Bot k - Top k + I * Right k - I * Left k = 2 * π * I * Sk k := by
    intro k
    have h := rect_identityD hd hφ hx (hTpos k) (fun σ hσ => ((hgood k σ hσ).1).2)
      (fun σ hσ => ((hgood k σ hσ).1).1)
    rw [← h]
    unfold rectInt
    simp only [zT_re, zT_im, wT_re, wT_im, smul_eq_mul]
    rfl

  have hside : ∀ k, ∀ S : ℝ, (S = T k ∨ S = -T k) →
      ‖∫ σ in (-1 / 2 : ℝ)..(3 / 2 : ℝ), hIntD f φ x ((σ : ℂ) + (S : ℂ) * I)‖ ≤
        HkD B (k + 1) * Real.exp (-(c * ((k + 1 : ℕ) : ℝ))) * (K * (x ^ (3 / 2 : ℝ) + x ^ (-1 / 2 : ℝ))) *
          |(3 / 2 : ℝ) - (-1 / 2)| := by
    intro k S hS
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ => ?_
    have hσ' : σ ∈ [[(-1 / 2 : ℝ), 3 / 2]] := Set.uIoc_subset_uIcc hσ
    have hσ2 : -1 / 2 ≤ σ ∧ σ ≤ 3 / 2 := by
      rw [Set.uIcc_of_le (by norm_num)] at hσ'; exact hσ'
    have hb : ‖logDeriv f ((σ : ℂ) + (S : ℂ) * I)‖ ≤ HkD B (k + 1) := by
      rcases hS with rfl | rfl
      · exact ((hgood k σ hσ').2).1
      · exact ((hgood k σ hσ').2).2
    have hS' : |S| = T k := by
      rcases hS with rfl | rfl
      · exact abs_of_pos (hTpos k)
      · rw [abs_neg]; exact abs_of_pos (hTpos k)
    have hG := hφ.strip ((σ : ℂ) + (S : ℂ) * I) (by simp; linarith) (by simp; linarith)
    have him : ((σ : ℂ) + (S : ℂ) * I).im = S := by simp
    have hre : ((σ : ℂ) + (S : ℂ) * I).re = σ := by simp
    rw [him, hS'] at hG
    have hexp : Real.exp (-(c * T k)) ≤ Real.exp (-(c * ((k + 1 : ℕ) : ℝ))) := by
      refine Real.exp_le_exp.2 ?_
      have := (hT' k).1; push_cast; nlinarith [hφ.c_pos]
    have hK : 0 ≤ K := hφ.K_nonneg
    have hxσ := rpow_le_of_mem hx hσ2.1 hσ2.2
    have hHk0 : 0 ≤ HkD B (k + 1) := le_trans (norm_nonneg _) hb
    rw [hIntD, norm_mul, norm_mul, norm_cpow_x hx, hre]
    calc ‖logDeriv f ((σ : ℂ) + (S : ℂ) * I)‖ *
          (‖mellin φ ((σ : ℂ) + (S : ℂ) * I)‖ * x ^ σ)
        ≤ HkD B (k + 1) * (K * Real.exp (-(c * ((k + 1 : ℕ) : ℝ))) *
          (x ^ (3 / 2 : ℝ) + x ^ (-1 / 2 : ℝ))) := by
          gcongr
          exact hG.trans (mul_le_mul_of_nonneg_left hexp hK)
      _ = _ := by ring
  have hdecay : Tendsto (fun k : ℕ => HkD B (k + 1) * Real.exp (-(c * ((k + 1 : ℕ) : ℝ))) *
      (K * (x ^ (3 / 2 : ℝ) + x ^ (-1 / 2 : ℝ))) * |(3 / 2 : ℝ) - (-1 / 2)|) atTop (𝓝 0) := by
    have h := ((tendsto_HkD_exp hd hφ.c_pos).comp (tendsto_add_atTop_nat 1)).mul_const
      (K * (x ^ (3 / 2 : ℝ) + x ^ (-1 / 2 : ℝ)))
    rw [zero_mul] at h
    have h2 := h.mul_const |(3 / 2 : ℝ) - (-1 / 2)|
    rw [zero_mul] at h2
    exact h2
  have hBot : Tendsto Bot atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => hside k (-T k) (Or.inr rfl)) hdecay
  have hTop : Tendsto Top atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => hside k (T k) (Or.inl rfl)) hdecay
  have hTtop : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun k => (hT' k).1) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hRight : Tendsto Right atTop (𝓝 Rinf) :=
    intervalIntegral_tendsto_integral (integrable_hIntD_right hd hφ hx)
      (tendsto_neg_atTop_atBot.comp hTtop) hTtop
  have hLeft : Tendsto Left atTop (𝓝 Linf) :=
    intervalIntegral_tendsto_integral (integrable_hIntD_left hd hφ hx)
      (tendsto_neg_atTop_atBot.comp hTtop) hTtop
  have hSk : ∀ k, Sk k = (Bot k - Top k + I * Right k - I * Left k) / (2 * π * I) := by
    intro k
    have hne : (2 * π * I : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
    rw [hrect k]; field_simp
  have hlim := ((((hBot.sub hTop).add (hRight.const_mul I)).sub (hLeft.const_mul I)).div_const
    (2 * π * I))
  rw [show Sk = fun k => (Bot k - Top k + I * Right k - I * Left k) / (2 * π * I) from funext hSk]
  convert hlim using 2
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

theorem explicit_formulaD {f : ℂ → ℂ} {B : ℝ → ℝ} {D CR : ℝ} (hd : LDatum f B D CR) {φ : ℝ → ℂ} {K c : ℝ} (hφ : GoodSmoothing φ K c) {x : ℝ} (hx : 0 < x) :
    ∃ T : ℕ → ℝ, (∀ k : ℕ, T k ∈ Icc ((k : ℝ) + 1) ((k : ℝ) + 2)) ∧
      Tendsto (fun k => ∑ u ∈ zerosRectD f (T k), (multRectD f (T k) u : ℂ) * (mellin φ u * (x : ℂ) ^ u))
        atTop (𝓝 ((1 / (2 * π) : ℂ) * ((∫ y : ℝ, hIntD f φ x (((3 / 2 : ℝ) : ℂ) + y * I)) -
          ∫ y : ℝ, hIntD f φ x (((-1 / 2 : ℝ) : ℂ) + y * I)))) :=
  ⟨goodSeqD hd, goodSeqD_mem hd, explicit_formulaD_seq hd hφ hx⟩

theorem ldatum_L {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1) :
    LDatum χ.LFunction (BT N) (DN N) C3 where
  diff := DirichletCharacter.differentiable_LFunction hχ1
  center_ge := norm_L_center_ge χ
  center_lt := fun T => by
    have h1 := norm_LFunction_two_le χ (s := 2 + T * I) (by simp)
    have h2 := one_le_BT (N := N) T
    have hpi := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  bound := fun T w hw => norm_L_le_BT hχ hχ1 hw
  B_ge := fun T => le_trans (by norm_num) (one_le_BT (N := N) T)
  B_mono := fun T T' h => BT_mono h
  logB_lin := LB_le_linear
  D_nonneg := DN_nonneg N
  nz_strip := fun s h1 h2 => LFunction_ne_zero_strip hχ hχ1 h1 h2
  nz_right := fun s h => DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) h.le
  right_bound := norm_logDeriv_L_right χ

end TernaryGoldbach.Explicit
end

-- Arith
noncomputable section
namespace LeanLab.Zinoviev1997
open Real Finset

theorem pair_count (m : ℕ) (hm : 6 ≤ m) :
    ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
      (fun p => 3 ≤ p.1 ∧ 3 ≤ p.2 ∧ p.1 + p.2 = m)).card = m - 5 := by
  have : ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
      (fun p => 3 ≤ p.1 ∧ 3 ≤ p.2 ∧ p.1 + p.2 = m)).card = (Finset.Icc 3 (m - 3)).card := by
    symm
    apply Finset.card_bij (fun a _ => (a, m - a))
    · intro a ha
      simp only [Finset.mem_Icc] at ha
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · intro a _ b _ h
      simp only [Prod.mk.injEq] at h
      exact h.1
    · rintro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
      exact ⟨a, by simp only [Finset.mem_Icc]; omega, by simp only [Prod.mk.injEq, true_and]; omega⟩
  rw [this, Nat.card_Icc]; omega

def S (N : ℕ) : ℕ :=
  ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
    (fun t => 3 ≤ t.1 ∧ 3 ≤ t.2.1 ∧ 3 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = N)).card

theorem S_eq_sum (N : ℕ) :
    S N = ∑ n ∈ Finset.Icc 3 N,
      ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun p => 3 ≤ p.1 ∧ 3 ≤ p.2 ∧ p.1 + p.2 + n = N)).card := by
  unfold S
  rw [Finset.card_eq_sum_card_fiberwise (f := fun t => t.2.2) (t := Finset.Icc 3 N)]
  · apply Finset.sum_congr rfl
    intro n hn
    apply Finset.card_bij (fun t _ => (t.1, t.2.1))
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht ⊢
      obtain ⟨⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩, rfl⟩ := ht
      exact ⟨⟨h1, h2⟩, h4, h5, h7⟩
    · rintro ⟨a, b, c⟩ ha ⟨a', b', c'⟩ hb h
      simp only [Finset.mem_filter] at ha hb
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.1, h.2, ha.2.trans hb.2.symm⟩
    · rintro ⟨a, b⟩ hab
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hab hn
      refine ⟨(a, b, n), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨hab.1.1, hab.1.2, by omega⟩, hab.2.1, hab.2.2.1, hn.1, hab.2.2.2⟩, trivial⟩
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_Icc] at ht ⊢
    omega

theorem inner_count (N n : ℕ) :
    ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun p => 3 ≤ p.1 ∧ 3 ≤ p.2 ∧ p.1 + p.2 + n = N)).card = N - n - 5 := by
  rcases Nat.lt_or_ge (N - n) 6 with h | h
  · rw [show N - n - 5 = 0 by omega, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp; omega
  · rw [← pair_count (N - n) h]
    refine congrArg Finset.card ?_
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩; exact ⟨⟨by omega, by omega⟩, h1, h2, by omega⟩
    · rintro ⟨h0, h1, h2, h3⟩; exact ⟨⟨by omega, by omega⟩, h1, h2, by omega⟩

theorem lemma33_count (N : ℕ) (hN : 8 ≤ N) : 2 * S N = (N - 8) * (N - 7) := by
  rw [S_eq_sum]
  simp_rw [inner_count]

  have key : ∀ M : ℕ, 2 * ∑ n ∈ Finset.Icc 3 (M + 8), (M + 8 - n - 5) = M * (M + 1) := by
    intro M
    induction M with
    | zero => decide
    | succ M ih =>
      rw [show M + 1 + 8 = (M + 8) + 1 by ring, Finset.sum_Icc_succ_top (by omega)]
      have : ∑ n ∈ Finset.Icc 3 (M + 8), (M + 8 + 1 - n - 5) =
          ∑ n ∈ Finset.Icc 3 (M + 8), (M + 8 - n - 5) + M + 1 := by
        have h1 : ∑ n ∈ Finset.Icc 3 (M + 8), (M + 8 + 1 - n - 5) =
            ∑ n ∈ Finset.Icc 3 (M + 8), ((M + 8 - n - 5) + if n ≤ M + 3 then 1 else 0) := by
          apply Finset.sum_congr rfl; intro n hn
          simp only [Finset.mem_Icc] at hn
          split_ifs <;> omega
        rw [h1, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, smul_eq_mul, mul_one]
        have : (Finset.filter (fun n => n ≤ M + 3) (Finset.Icc 3 (M + 8))) = Finset.Icc 3 (M + 3) := by
          ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [this, Nat.card_Icc]; omega
      rw [this]
      have : M + 8 + 1 - (M + 8 + 1) - 5 = 0 := by omega
      rw [this]; nlinarith [ih]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 8 := ⟨N - 8, by omega⟩
  rw [key]
  rw [show M + 8 - 8 = M by omega, show M + 8 - 7 = M + 1 by omega]

theorem lemma33_theta (N : ℝ) (hN : 4 ≤ N) :
    ∃ θ : ℝ, |θ| ≤ 1 ∧ (N - 8) * (N - 7) / 2 = N ^ 2 / 2 + 8 * θ * N := by
  refine ⟨(-15 * N + 56) / (16 * N), ?_, ?_⟩
  · rw [abs_div, abs_of_pos (by linarith : 0 < 16 * N), div_le_one (by linarith)]
    rw [abs_le]; constructor <;> nlinarith
  · field_simp; ring

theorem theorem34_J1 (N σ θ₁ θ₂ : ℝ) (hN : 2000 ≤ N) (hσ : 1.21 < σ) (h1 : |θ₁| ≤ 1)
    (h2 : |θ₂| ≤ 1) :
    0.18 * N ^ 2 < σ / exp 1 * (N ^ 2 / 2 + 8 * θ₁ * N) + 0.04 * θ₂ * N ^ 2 := by
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have hse : 0.444 < σ / exp 1 := by rw [lt_div_iff₀ he0]; nlinarith
  have hθ₁ := (abs_le.mp h1).1
  have hθ₂ := (abs_le.mp h2).1
  have hA : N ^ 2 / 2 - 8 * N ≤ N ^ 2 / 2 + 8 * θ₁ * N := by nlinarith
  have hA0 : 0 < N ^ 2 / 2 - 8 * N := by nlinarith
  have : 0.444 * (N ^ 2 / 2 - 8 * N) ≤ σ / exp 1 * (N ^ 2 / 2 + 8 * θ₁ * N) := by
    apply mul_le_mul hse.le hA hA0.le (by linarith)
  nlinarith

theorem theorem34_J2 (N L M T : ℝ) (hN : 0 < N) (hL : 0 < L)
    (hM : M ≤ 0.18 * N / L) (hT0 : 0 ≤ T) (hT : T ≤ 0.96 * N * L) : M * T < 0.179 * N ^ 2 := by
  calc M * T ≤ (0.18 * N / L) * (0.96 * N * L) := mul_le_mul hM hT hT0 (by positivity)
    _ = 0.1728 * N ^ 2 := by field_simp; ring
    _ < 0.179 * N ^ 2 := by nlinarith

theorem log_1e20_ge : (46 : ℝ) ≤ Real.log (10 ^ 20) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h : exp 46 = exp 1 ^ 46 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  calc exp 1 ^ 46 ≤ (2.7182818286 : ℝ) ^ 46 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 46
    _ ≤ 10 ^ 20 := by norm_num

theorem cube_lt_exp (x : ℝ) (hx : 46 ≤ x) : x ^ 3 < 0.0027 * exp (x / 2) := by
  have h := Real.pow_div_factorial_le_exp (x / 2) (by linarith) 12
  have h12 : ((12 : ℕ).factorial : ℝ) = 479001600 := by norm_num [Nat.factorial]
  rw [h12] at h
  have hx9 : (46 : ℝ) ^ 9 ≤ x ^ 9 := pow_le_pow_left₀ (by norm_num) hx 9
  have hx3 : 0 < x ^ 3 := by positivity
  have : x ^ 3 * 8.0e14 < x ^ 3 * x ^ 9 := by
    apply mul_lt_mul_of_pos_left _ hx3; norm_num at hx9 ⊢; linarith
  have : (x / 2) ^ 12 / 479001600 = x ^ 3 * x ^ 9 / (4096 * 479001600) := by ring
  nlinarith

theorem theorem34_final (N J₁ J₂ θ : ℝ) (hN : 10 ^ 20 ≤ N) (h1 : 0.18 * N ^ 2 < J₁)
    (h2 : |J₂| < 0.179 * N ^ 2) (hθ : |θ| ≤ 1) :
    0 < exp 1 * (J₁ + J₂) + θ * (N * Real.sqrt N) * Real.log N ^ 3 := by
  have hN0 : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hL : 46 ≤ Real.log N := le_trans log_1e20_ge (Real.log_le_log (by norm_num) hN)
  have hc := cube_lt_exp (Real.log N) hL
  have hsq : exp (Real.log N / 2) = Real.sqrt N := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN0]; congr 1; ring
  rw [hsq] at hc
  have hs0 : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  have hss : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  have hL3 : 0 < Real.log N ^ 3 := by positivity

  have herr : |θ * (N * Real.sqrt N) * Real.log N ^ 3| < 0.0027 * N ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < N * Real.sqrt N), abs_of_pos hL3]
    calc |θ| * (N * Real.sqrt N) * Real.log N ^ 3 ≤ 1 * (N * Real.sqrt N) * Real.log N ^ 3 := by
          gcongr
      _ = N * Real.sqrt N * Real.log N ^ 3 := by ring
      _ < N * Real.sqrt N * (0.0027 * Real.sqrt N) := by gcongr
      _ = 0.0027 * N ^ 2 := by rw [show N * Real.sqrt N * (0.0027 * Real.sqrt N) =
            0.0027 * N * (Real.sqrt N * Real.sqrt N) by ring, hss]; ring
  have he := Real.exp_one_gt_d9
  have hJ : 0.001 * N ^ 2 < J₁ + J₂ := by linarith [(abs_lt.mp h2).1]
  have hN2 : 0 < N ^ 2 := by positivity
  have : exp 1 * (0.001 * N ^ 2) < exp 1 * (J₁ + J₂) :=
    mul_lt_mul_of_pos_left hJ (Real.exp_pos 1)
  have h27 : 0.0027 * N ^ 2 ≤ exp 1 * (0.001 * N ^ 2) := by nlinarith
  linarith [(abs_lt.mp herr).1]

theorem phi_2730 : Nat.totient 2730 = 576 := by decide +kernel

theorem printed_phi_false : ¬ ∀ q : ℕ, 2330 < q → 14.1 * Real.sqrt q < Nat.totient q := by
  intro h
  have := h 2730 (by norm_num)
  rw [phi_2730] at this
  push_cast at this
  have hs2 : (41 : ℝ) < Real.sqrt 2730 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

theorem log_ten_bounds : 2.25 < Real.log 10 ∧ Real.log 10 < 2.35 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h : exp 2.25 ^ 4 < 10 ^ 4 := by
      rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * 2.25 = ((9 : ℕ) : ℝ) * 1 by norm_num,
        Real.exp_nat_mul]
      calc exp 1 ^ 9 < 2.7182818286 ^ 9 :=
            pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
        _ < 10 ^ 4 := by norm_num
    exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) h
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h : (10 : ℝ) ^ 20 < exp 2.35 ^ 20 := by
      rw [← Real.exp_nat_mul, show ((20 : ℕ) : ℝ) * 2.35 = ((47 : ℕ) : ℝ) * 1 by norm_num,
        Real.exp_nat_mul]
      calc (10 : ℝ) ^ 20 < 2.7182818283 ^ 47 := by norm_num
        _ < exp 1 ^ 47 := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
    exact lt_of_pow_lt_pow_left₀ 20 (Real.exp_pos _).le h

theorem printed_210_false :
    1.1 * Real.log (10 ^ 21) ^ 2 < 2730 ∧ (2730 : ℝ) ≤ 4900 * Real.log (10 ^ 21) ^ 4 ∧
    0.068 * (10 ^ 21 : ℝ) / Real.log (10 ^ 21) < (10 ^ 21 : ℝ) / (Nat.totient 2730 : ℝ) ∧
    0.18 < Real.log (10 ^ 21) / (Nat.totient 2730 : ℝ) + 0.1 := by
  obtain ⟨h1, h2⟩ := log_ten_bounds
  have hL : Real.log ((10 : ℝ) ^ 21) = 21 * Real.log 10 := by
    rw [Real.log_pow]; norm_num
  rw [hL, phi_2730]
  push_cast
  have hL0 : 0 < 21 * Real.log 10 := by linarith
  have h4 : (47.25 : ℝ) ^ 4 ≤ (21 * Real.log 10) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 4
  refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩
  · rw [div_lt_div_iff₀ hL0 (by norm_num)]; nlinarith
  · have : (0.08 : ℝ) < 21 * Real.log 10 / 576 := by rw [lt_div_iff₀ (by norm_num)]; nlinarith
    linarith

end LeanLab.Zinoviev1997
end

-- Energy
noncomputable section
open Real Finset ArithmeticFunction
open scoped ArithmeticFunction

namespace GoldbachEnergy

theorem psi_affine {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x ≤ 1.6*x + 1024 := by
  by_cases hx1 : x < 1
  · rw [Chebyshev.psi_eq_zero_of_lt_two (by linarith)]
    linarith
  have hs : 0 < √x := Real.sqrt_pos.mpr (by linarith)
  have hl := Real.log_le_sub_one_of_pos (show 0 < √x / 64 by positivity)
  rw [Real.log_div hs.ne' (by norm_num), Real.log_sqrt hx] at hl
  have h64 : Real.log 64 < 4.2 := by
    rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have h4 : Real.log 4 ≤ 1.4 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have hlog : Real.log x ≤ √x / 32 + 6.4 := by linarith
  have hup := Chebyshev.psi_le (le_of_not_gt hx1)
  have h0 := mul_le_mul_of_nonneg_right h4 hx
  have h1 := mul_le_mul_of_nonneg_left hlog hs.le
  nlinarith [Real.sq_sqrt hx, sq_nonneg (√x-64)]

def pre (a : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range k, a (i+1)
def weighted (a : ℕ → ℝ) (k : ℕ) (r : ℝ) := ∑ i ∈ range k, a (i+1)*r^(i+1)

private theorem weighted_slack {a : ℕ → ℝ} {C D r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (h : ∀ k : ℕ, pre a k ≤ C*k+D) (k : ℕ) :
    weighted a k r + (C*k+D-pre a k)*r^k ≤ C*(∑ i ∈ range k, r^(i+1))+D := by
  induction k with
  | zero => simp [weighted, pre]
  | succ k ih =>
    have hz : 0 ≤ C*k+D-pre a k := by linarith [h k]
    have hp : r^(k+1) ≤ r^k := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hr _) hr1
    have hmul := mul_le_mul_of_nonneg_left hp hz
    simp only [weighted, pre, sum_range_succ, Nat.cast_succ] at ih ⊢
    unfold pre at hmul
    linarith

theorem weighted_exp {a : ℕ → ℝ} {C D t : ℝ} (ht : 0 < t) (hC : 0 ≤ C)
    (h : ∀ k : ℕ, pre a k ≤ C*k+D) (k : ℕ) :
    weighted a k (exp (-t)) ≤ C/t + D := by
  let r := exp (-t)
  have hr : 0 < r := exp_pos _
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have aux := weighted_slack hr.le hr1 h k
  have hrem : 0 ≤ (C*k+D-pre a k)*r^k :=
    mul_nonneg (by linarith [h k]) (pow_nonneg hr.le _)
  have hrt : r*(1+t) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) hr.le
    have he : r* exp t = 1 := by dsimp [r]; rw [← Real.exp_add]; simp
    linarith
  have hs : ∀ j : ℕ, (∑ i ∈ range j, r^(i+1))*t + r^j ≤ 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ, pow_succ]
      have hh := mul_le_mul_of_nonneg_left hrt (pow_nonneg hr.le j)
      linarith
  have hsum : (∑ i ∈ range k, r^(i+1)) ≤ 1/t := by
    apply (le_div_iff₀ ht).mpr
    linarith [hs k, pow_nonneg hr.le k]
  have hfinal := mul_le_mul_of_nonneg_left hsum hC
  dsimp only [r] at *
  linarith [show C*(1/t)=C/t by ring]

private theorem pre_psi (k : ℕ) : pre (fun i => Λ i) k = Chebyshev.psi k := by
  rw [Chebyshev.psi_eq_sum_Icc]
  simp only [Nat.floor_natCast, ← Nat.range_succ_eq_Icc_zero]
  rw [sum_range_succ']
  simp [pre]

theorem mangoldt_weight (t : ℝ) (ht : 0 < t) (k : ℕ) :
    weighted (fun i => Λ i) k (exp (-t)) ≤ 1.6/t+1024 :=
  weighted_exp ht (by norm_num) (fun j => (pre_psi j).trans_le (psi_affine (by positivity))) k

end GoldbachEnergy
end

-- Moment
noncomputable section
open Real Finset ArithmeticFunction
open scoped ArithmeticFunction
namespace GoldbachEnergy

private theorem decay (t : ℝ) (n : ℕ) :
    exp (-t)^n = exp (-(n:ℝ)*t) := by
  rw [← exp_nat_mul]; congr 1; ring

private theorem point (N : ℝ) (hN : 0 < N) (n : ℕ) (hn : 0 < n) :
    Λ n ^ 2 * exp (-2*n/N) ≤
    Real.log N * (Λ n * exp (-(2/N)) ^ n) + Λ n * exp (-(1/N)) ^ n := by
  rw [decay, decay]
  let t := (n:ℝ)/N
  have ht : 0 < t := by dsimp [t]; positivity
  have hlog := Real.log_le_sub_one_of_pos ht
  dsimp only [t] at hlog
  rw [Real.log_div (by positivity) hN.ne'] at hlog
  have u : (Λ n : ℝ) ≤ Real.log N + t := by
    dsimp [t]; linarith [vonMangoldt_le_log (n := n)]
  have he : t ≤ exp t := by linarith [Real.add_one_le_exp t]
  have hp := mul_le_mul_of_nonneg_right he (Real.exp_pos (-2*t)).le
  rw [← Real.exp_add, show t+-2*t = -t by ring] at hp
  have hm := mul_le_mul_of_nonneg_right u (Real.exp_pos (-2*t)).le
  have h1 : (Λ n : ℝ) * exp (-2*t) ≤ Real.log N * exp (-2*t) + exp (-t) := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (vonMangoldt_nonneg (n := n))
  rw [show -2*(n:ℝ)/N = -2*t by dsimp [t]; ring,
    show -(n:ℝ)*(2/N) = -2*t by dsimp [t]; ring,
    show -(n:ℝ)*(1/N) = -t by dsimp [t]; ring]
  linarith

theorem energy_range (N : ℝ) (hN : 10^20 ≤ N) (M : ℕ) :
    ∑ i ∈ range M, Λ (i+1)^2 * exp (-2*((i+1:ℕ):ℝ)/N) ≤ 0.84 * N * Real.log N := by
  have hN0 : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hL : 45 ≤ Real.log N := by
    apply Real.le_log_iff_exp_le hN0 |>.mpr
    calc exp 45 = exp 1 ^ 45 := by rw [← exp_nat_mul]; norm_num
         _ ≤ (2.7182818286 : ℝ)^45 := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 45
         _ ≤ 10^20 := by norm_num
         _ ≤ N := hN
  have hmaj := Finset.sum_le_sum (s := range M)
    (fun (i : ℕ) _ => point N hN0 (i+1) (by omega))
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hmaj
  have h1 := mangoldt_weight (2/N) (by positivity) M
  have h2 := mangoldt_weight (1/N) (by positivity) M
  unfold weighted at h1 h2
  rw [show (1.6:ℝ)/(2/N) = 0.8*N by field_simp; ring] at h1
  rw [show (1.6:ℝ)/(1/N) = 1.6*N by field_simp] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Real.log N by linarith)
  have h4 : 1024 * Real.log N ≤ 0.001*N*Real.log N := by
    apply mul_le_mul_of_nonneg_right <;> linarith
  have h5 : 0.039*N*45 ≤ 0.039*N*Real.log N :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  linarith

theorem energy (N : ℕ) (hN : (10:ℝ)^20 ≤ N) (M : ℕ) :
    ∑ n ∈ Icc 1 M, Λ n^2 * exp (-2*n/N) ≤ 0.84*N*Real.log N := by
  have he := energy_range N hN M
  rw [← Finset.Ico_add_one_right_eq_Icc 1 M, Finset.sum_Ico_eq_sum_range]
  simpa only [Nat.add_sub_cancel_right, Nat.add_comm 1] using he

end GoldbachEnergy
end

-- BudgetCore
noncomputable section
open Real Finset ArithmeticFunction
open scoped ArithmeticFunction
namespace GoldbachEnergy

theorem energy_infinite (N : ℝ) (hN : 10^20 ≤ N) :
    (∑' i : ℕ, Λ (i+1)^2 * exp (-2*((i+1:ℕ):ℝ)/N)) ≤ 0.84*N*Real.log N := by
  exact Real.tsum_le_of_sum_range_le (fun i => mul_nonneg (sq_nonneg _) (exp_pos _).le)
    (energy_range N hN)

theorem principal_ratio_of (hratio : ∀ n : ℕ, 2331 ≤ n → 120*n < n.totient^2) (N : ℝ) (q : ℕ) (hN : 10^20 ≤ N)
    (hq : 1.1*(Real.log N)^2 < q) : Real.log N/(q.totient:ℝ) < 0.088 := by
  have hn : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hlog : 46.05 ≤ Real.log N := by
    have hh := Real.log_le_log (show (0:ℝ)<10^20 by norm_num) hN
    rw [Real.log_pow, Real.log_ten_eq] at hh
    push_cast at hh
    linarith [Real.log_two_gt_d9,Real.log_five_gt_d9]
  have hq1 : 2331 ≤ q := by
    by_contra! hc
    have hc' : (q:ℝ) ≤ 2330 := by exact_mod_cast (show q ≤ 2330 by omega)
    nlinarith [sq_nonneg (Real.log N-46.05)]
  have hφ : (120:ℝ)*q < (q.totient:ℝ)^2 := by exact_mod_cast hratio q hq1
  have hf : (0:ℝ)<q.totient := by exact_mod_cast (Nat.totient_pos.mpr (by omega : 0<q))
  rw [div_lt_iff₀ hf]
  by_contra! hu
  have hs := sq_le_sq' (by linarith : -(Real.log N) ≤ 0.088*(q.totient:ℝ)) hu
  nlinarith

theorem sup_budget_of (hratio : ∀ n : ℕ, 2331 ≤ n → 120*n < n.totient^2) {N p err s : ℝ} (hN : 10^20 ≤ N) {q : ℕ}
    (hq : 1.1*(Real.log N)^2 < q) (hp : p ≤ N / q.totient)
    (he : err ≤ 0.122 * N / Real.log N) (hs : s ≤ p+err) :
    s ≤ 0.21*N/Real.log N := by
  have hn : 0<N := lt_of_lt_of_le (by norm_num) hN
  have hl : 0<Real.log N := Real.log_pos (by linarith)
  have hφ : (0:ℝ)<q.totient := by
    have hq0 : (0:ℝ)<q := lt_trans (by positivity) hq
    exact_mod_cast (Nat.totient_pos.mpr (show 0<q by exact_mod_cast hq0))
  have hu := principal_ratio_of hratio N q hN hq
  rw [div_lt_iff₀ hφ] at hu
  have hp' := (le_div_iff₀ hφ).mp hp
  have hp'' : N/q.totient ≤ 0.088*N/Real.log N := by
    rw [le_div_iff₀ hl, div_mul_eq_mul_div, div_le_iff₀ hφ]
    nlinarith only [mul_le_mul_of_nonneg_left hu.le hn.le]
  linarith [show 0.088*N/Real.log N+0.122*N/Real.log N = 0.21*N/Real.log N by ring]

theorem positive {N J₁ J₂ θ M T : ℝ} (hN : 10^20 ≤ N)
    (h1 : 0.18*N^2 < J₁) (hθ : |θ| ≤ 1) (hM : M ≤ 0.21*N/Real.log N)
    (hT0 : 0 ≤ T) (hT : T ≤ 0.84*N*Real.log N) (hJ : |J₂| ≤ M*T) :
    0 < exp 1*(J₁+J₂) + θ*(N*Real.sqrt N)*Real.log N^3 := by
  have hn : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hl : 0 < Real.log N := Real.log_pos (by linarith)
  apply LeanLab.Zinoviev1997.theorem34_final N J₁ J₂ θ hN h1 _ hθ
  calc |J₂| ≤ (0.21*N/Real.log N)*(0.84*N*Real.log N) :=
              hJ.trans (mul_le_mul hM hT hT0 (by positivity))
       _ = 0.1764*N^2 := by field_simp; ring
       _ < 0.179*N^2 := by nlinarith [sq_pos_of_pos hn]

end GoldbachEnergy
end

-- Budget
noncomputable section
namespace GoldbachEnergy
theorem principal_ratio (N : ℝ) (q : ℕ) (hN : 10^20 ≤ N)
    (hq : 1.1*(Real.log N)^2 < q) : Real.log N/(q.totient:ℝ) < 0.088 :=
  principal_ratio_of phi_ratio N q hN hq
theorem sup_budget {N p err s : ℝ} (hN : 10^20 ≤ N) {q : ℕ}
    (hq : 1.1*(Real.log N)^2 < q) (hp : p ≤ N / q.totient)
    (he : err ≤ 0.122 * N / Real.log N) (hs : s ≤ p+err) :
    s ≤ 0.21*N/Real.log N := sup_budget_of phi_ratio hN hq hp he hs

end GoldbachEnergy
end

-- SharpMoment
noncomputable section
open Real Finset ArithmeticFunction
open scoped ArithmeticFunction
namespace GoldbachEnergy

theorem psi_affine_sharp {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x ≤ 1.4*x + 20000 := by
  by_cases h : x<1
  · rw [Chebyshev.psi_eq_zero_of_lt_two (by linarith)]; linarith
  have hs := Real.sqrt_pos.mpr (show 0<x by linarith)
  have hl := Real.log_le_sub_one_of_pos (show 0 < √x/1024 by positivity)
  rw [Real.log_div hs.ne' (by norm_num), Real.log_sqrt hx] at hl
  have hc : Real.log 1024 < 7 := by
    rw [show (1024:ℝ)=2^10 by norm_num,Real.log_pow]; norm_num1; linarith [Real.log_two_lt_d9]
  have h4 : Real.log 4 ≤ 1.387 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num1; linarith [Real.log_two_lt_d9]
  have hlog : Real.log x ≤ √x/512+12 := by linarith
  have hp := Chebyshev.psi_le (le_of_not_gt h)
  nlinarith only [hp, mul_le_mul_of_nonneg_right h4 hx, mul_le_mul_of_nonneg_left hlog hs.le,
    Real.sq_sqrt hx, sq_nonneg (√x-1400), hx]

private theorem mass_sharp (t : ℝ) (ht : 0<t) (M : ℕ) :
    weighted (fun n => Λ n) M (exp (-t)) ≤ 1.4/t + 20000 := by
  refine weighted_exp ht (by norm_num) (fun j => ?_) M
  apply le_trans (le_of_eq ?_) (psi_affine_sharp (x := j) (by positivity))
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, ← Nat.range_succ_eq_Icc_zero, sum_range_succ']
  simp [pre]

private theorem weight_point (N : ℝ) (hN : 0<N) (n : ℕ) (hn : 0<n) :
    Λ n^2*exp (-2*n/N) ≤ Real.log N*(Λ n*exp (-(2/N))^n) +
      0.14*(Λ n*exp (-(1/N))^n) := by
  let t := (n:ℝ)/N
  have ht : 0<t := by dsimp [t]; positivity
  have hlog := Real.log_le_sub_one_of_pos ht
  dsimp only [t] at hlog
  rw [Real.log_div (by positivity) hN.ne'] at hlog
  have hΛ : (Λ n:ℝ) ≤ Real.log N + (t-1) := by dsimp [t]; linarith [vonMangoldt_le_log (n := n)]
  have he2 : exp (-2) ≤ (0.14:ℝ) := by
    rw [Real.exp_neg,show (2:ℝ) = (2:ℕ)*1 by norm_num,Real.exp_nat_mul,inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2.7) (show (2.7:ℝ) ≤ exp 1 by linarith [Real.exp_one_gt_d9]) 2]
  have hlin : t-1 ≤ exp (t-2) := by linarith [Real.add_one_le_exp (t-2)]
  have he : (t-1)*exp (-2*t) ≤ 0.14*exp (-t) := by
    calc _ ≤ exp (t-2)*exp (-2*t) := mul_le_mul_of_nonneg_right hlin (exp_pos _).le
         _ = exp (-2)*exp (-t) := by rw [← exp_add,← exp_add]; congr 1; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right he2 (exp_pos _).le
  have h1 : Λ n*exp (-2*t) ≤ Real.log N*exp (-2*t)+0.14*exp (-t) := by
    linarith [mul_le_mul_of_nonneg_right hΛ (exp_pos (-2*t)).le]
  have hmul := mul_le_mul_of_nonneg_left h1 (vonMangoldt_nonneg (n := n))
  rw [← exp_nat_mul,← exp_nat_mul]
  rw [show (n:ℝ)*(-(2/N)) = -2*t by dsimp [t]; ring,
    show (n:ℝ)*(-(1/N)) = -t by dsimp [t]; ring,
    show -2*(n:ℝ)/N = -2*t by dsimp [t]; ring]
  linarith

theorem energy_range_sharp_from_two_e19 (N : ℝ) (hN : (2*10^19) ≤ N) (M : ℕ) :
    ∑ i ∈ range M, Λ (i+1)^2 * exp (-2*((i+1:ℕ):ℝ)/N) ≤ 0.705*N*Real.log N := by
  have hN0 : 0<N := lt_of_lt_of_le (by norm_num) hN
  have hL : 44 ≤ Real.log N := by
    apply Real.le_log_iff_exp_le hN0 |>.mpr
    calc exp 44 = exp 1^44 := by rw [← exp_nat_mul]; norm_num
         _ ≤ (2.7182818286:ℝ)^44 := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 44
         _ ≤ (2*10^19) := by norm_num
         _ ≤ N := hN
  have hm := Finset.sum_le_sum (s := range M) (fun i _ => weight_point N hN0 (i+1) (by omega))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hm
  have h1 := mass_sharp (2/N) (by positivity) M
  have h2 := mass_sharp (1/N) (by positivity) M
  unfold weighted at h1 h2
  rw [show (1.4:ℝ)/(2/N)=0.7*N by field_simp; ring] at h1
  rw [show (1.4:ℝ)/(1/N)=1.4*N by field_simp] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Real.log N by linarith)
  have h4 : 20000*Real.log N ≤ 0.0001*N*Real.log N := by
    apply mul_le_mul_of_nonneg_right <;> linarith
  have h5 : 0.0049*N*44 ≤ 0.0049*N*Real.log N := mul_le_mul_of_nonneg_left hL (by positivity)
  linarith

theorem energy_range_sharp (N : ℝ) (hN : 10^20 ≤ N) (M : ℕ) :
    ∑ i ∈ range M, Λ (i+1)^2 * exp (-2*((i+1:ℕ):ℝ)/N) ≤ 0.705*N*Real.log N :=
  energy_range_sharp_from_two_e19 N ((by norm_num : (2:ℝ)*10^19 ≤ 10^20).trans hN) M

end GoldbachEnergy
end

-- FourierEnergy
noncomputable section
open MeasureTheory Real Finset Filter ArithmeticFunction TernaryGoldbach
open scoped ArithmeticFunction Topology

namespace GoldbachEnergy

def amp (N : ℝ) (n : ℕ) : ℝ := Λ n * exp (-(n:ℝ)/N)
def wave (N α : ℝ) : ℂ := ∑' n : ℕ, (amp N n : ℂ) * e (n*α)
private theorem amp_nonneg (N : ℝ) (n : ℕ) : 0 ≤ amp N n :=
  mul_nonneg vonMangoldt_nonneg (exp_pos _).le

private theorem mass (N : ℝ) (hn : 0<N) (k : ℕ) :
    ∑ n ∈ range (k+1), amp N n ≤ 1.6*N+1024 := by
  rw [sum_range_succ']
  simp only [amp, show (Λ 0 : ℝ) = 0 by simp, zero_mul, add_zero]
  have h := mangoldt_weight (1/N) (by positivity) k
  unfold weighted at h
  rw [show (1.6:ℝ)/(1/N) = 1.6*N by field_simp] at h
  apply le_trans (le_of_eq ?_) h
  apply sum_congr rfl; intro n _
  congr 1
  rw [← exp_nat_mul]; congr 1; ring

theorem amp_summable (N : ℝ) (hn : 0<N) : Summable (amp N) := by
  apply summable_of_sum_range_le (amp_nonneg N) (c := 1.6*N+1024)
  intro k; cases k with
  | zero => simp; linarith
  | succ k => exact mass N hn k

theorem continuous_wave (N : ℝ) (hn : 0<N) : Continuous (wave N) := by
  apply continuous_tsum (u := amp N)
  · intro n
    exact continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))
  · exact amp_summable N hn
  · intro n α
    simp [norm_e, Real.norm_eq_abs, abs_of_nonneg (amp_nonneg N n)]

theorem partial_energy_sharp_from_two_e19 (N : ℝ) (hn : (2*10^19) ≤ N) (k : ℕ) :
    ∫ α in Set.Ioc (0:ℝ) 1, ‖expSum k (fun n => (amp N n:ℂ)) α‖^2 ≤
      0.705*N*Real.log N := by
  rw [setIntegral_norm_sq_expSum, sum_range_succ']
  simp only [amp, show (Λ 0 : ℝ) = 0 by simp, zero_mul, Complex.ofReal_zero, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  apply le_trans (le_of_eq ?_) (energy_range_sharp_from_two_e19 N hn k)
  apply sum_congr rfl; intro i _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg vonMangoldt_nonneg (exp_pos _).le), mul_pow,
    ← Real.exp_nat_mul]
  congr 2
  push_cast; ring

theorem partial_energy_sharp (N : ℝ) (hn : 10^20 ≤ N) (k : ℕ) :
    ∫ α in Set.Ioc (0:ℝ) 1, ‖expSum k (fun n => (amp N n:ℂ)) α‖^2 ≤
      0.705*N*Real.log N :=
  partial_energy_sharp_from_two_e19 N ((by norm_num : (2:ℝ)*10^19 ≤ 10^20).trans hn) k

theorem integral_energy_sharp_from_two_e19 (N : ℝ) (hn : (2*10^19) ≤ N) :
    ∫ α in Set.Ioc (0:ℝ) 1, ‖wave N α‖^2 ≤ 0.705*N*Real.log N := by
  have hn0 : 0<N := lt_of_lt_of_le (by norm_num) hn
  let s := Set.Ioc (0:ℝ) 1
  let P := fun (k : ℕ) => expSum k (fun n => (amp N n:ℂ))
  have hp (k : ℕ) : Continuous (P k) := continuous_expSum _ _
  have pointwise (α : ℝ) : Tendsto (fun k => P k α) atTop (𝓝 (wave N α)) := by
    have hs : Summable (fun n : ℕ => (amp N n : ℂ)*e (n*α)) := by
      apply Summable.of_norm_bounded (amp_summable N hn0)
      intro n; simp [norm_e, Real.norm_eq_abs, abs_of_nonneg (amp_nonneg N n)]
    exact hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have bound (k : ℕ) (α : ℝ) : ‖P k α‖ ≤ 1.6*N+1024 := by
    unfold P expSum
    apply le_trans (norm_sum_le ..)
    simpa only [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (amp_nonneg _ _)] using mass N hn0 k
  have ht := tendsto_integral_of_dominated_convergence (μ := volume.restrict s)
    (F := fun k α => ‖P k α‖^2) (f := fun α => ‖wave N α‖^2)
    (fun _ => (1.6*N+1024)^2)
    (fun k => ((hp k).norm.pow 2).aestronglyMeasurable)
    (by dsimp [s]; exact integrableOn_const measure_Ioc_lt_top.ne)
    (fun k => ae_of_all _ fun α => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (bound k α) 2)
    (ae_of_all _ fun α => (pointwise α).norm.pow 2)
  exact le_of_tendsto ht (Eventually.of_forall (partial_energy_sharp_from_two_e19 N hn))

theorem integral_energy_sharp (N : ℝ) (hn : 10^20 ≤ N) :
    ∫ α in Set.Ioc (0:ℝ) 1, ‖wave N α‖^2 ≤ 0.705*N*Real.log N :=
  integral_energy_sharp_from_two_e19 N ((by norm_num : (2:ℝ)*10^19 ≤ 10^20).trans hn)

theorem partial_energy (N : ℝ) (hn : 10^20 ≤ N) (k : ℕ) :
    ∫ α in Set.Ioc (0:ℝ) 1, ‖expSum k (fun n => (amp N n:ℂ)) α‖^2 ≤
      0.84*N*Real.log N := by
  apply (partial_energy_sharp N hn k).trans
  gcongr <;> first | (apply Real.log_nonneg; linarith) | linarith | norm_num

theorem integral_energy (N : ℝ) (hn : 10^20 ≤ N) :
    ∫ α in Set.Ioc (0:ℝ) 1, ‖wave N α‖^2 ≤ 0.84*N*Real.log N := by
  apply (integral_energy_sharp N hn).trans
  gcongr <;> first | (apply Real.log_nonneg; linarith) | linarith | norm_num

end GoldbachEnergy
end

-- MinorIntegral
noncomputable section
open MeasureTheory TernaryGoldbach Real Filter
namespace GoldbachEnergy

theorem minor_integral_scaled_from_two_e19 {N c : ℝ} (hc : 0 ≤ c) (hn : (2*10^19) ≤ N) {E : Set ℝ}
    (hE : MeasurableSet E) (hsub : E ⊆ Set.Ioc 0 1)
    (hsup : ∀ α ∈ E, ‖wave N α‖ ≤ c*N/Real.log N) :
    ‖∫ α in E, (wave N α)^3 * e (-N*α)‖ ≤ (c*0.705)*N^2 := by
  have hn0 : 0<N := lt_of_lt_of_le (by norm_num) hn
  have hL : 0<Real.log N := Real.log_pos (by linarith)
  let B := c*N/Real.log N
  have hb : 0 ≤ B := by dsimp [B]; positivity
  have hw := continuous_wave N hn0
  let v := fun x : ℝ => (wave N x)^3 * e (-N*x)
  have hv : Continuous v := by
    apply (hw.pow 3).mul; exact continuous_e.comp (continuous_const.mul continuous_id)
  have hi : IntegrableOn (fun x => ‖wave N x‖^2) (Set.Ioc (0:ℝ) 1) volume := (hw.norm.pow 2).integrableOn_Ioc
  have him : ∫ x in E, ‖wave N x‖^2 ≤ ∫ x in Set.Ioc (0:ℝ) 1, ‖wave N x‖^2 :=
    setIntegral_mono_set hi (ae_of_all _ (fun x => sq_nonneg _)) (ae_of_all _ (fun _ hx => hsub hx))
  calc ‖∫ x in E, v x‖ ≤ ∫ x in E, ‖v x‖ := norm_integral_le_integral_norm _
       _ ≤ ∫ x in E, B*‖wave N x‖^2 := by
         apply setIntegral_mono_on (hv.norm.integrableOn_Ioc.mono_set hsub)
           ((continuous_const.mul (hw.norm.pow 2)).integrableOn_Ioc.mono_set hsub) hE
         intro x hx
         simp only [v, norm_mul, norm_pow, norm_e, mul_one]
         calc ‖wave N x‖^3 = ‖wave N x‖ * ‖wave N x‖^2 := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right (hsup x hx) (sq_nonneg _)
       _ = B*(∫ x in E, ‖wave N x‖^2) := integral_const_mul _ _
       _ ≤ B*(0.705*N*Real.log N) := mul_le_mul_of_nonneg_left (him.trans (integral_energy_sharp_from_two_e19 N hn)) hb
       _ = _ := by dsimp [B]; field_simp <;> ring

theorem minor_integral_scaled {N c : ℝ} (hc : 0 ≤ c) (hn : 10^20 ≤ N) {E : Set ℝ}
    (hE : MeasurableSet E) (hsub : E ⊆ Set.Ioc 0 1)
    (hsup : ∀ α ∈ E, ‖wave N α‖ ≤ c*N/Real.log N) :
    ‖∫ α in E, (wave N α)^3 * e (-N*α)‖ ≤ (c*0.705)*N^2 :=
  minor_integral_scaled_from_two_e19 hc ((by norm_num : (2:ℝ)*10^19 ≤ 10^20).trans hn) hE hsub hsup

theorem minor_integral {N : ℝ} (hn : 10^20 ≤ N) {E : Set ℝ}
    (hE : MeasurableSet E) (hsub : E ⊆ Set.Ioc 0 1)
    (hsup : ∀ α ∈ E, ‖wave N α‖ ≤ 0.21*N/Real.log N) :
    ‖∫ α in E, (wave N α)^3 * e (-N*α)‖ ≤ 0.1764*N^2 := by
  exact (minor_integral_scaled (c := 0.21) (by norm_num) hn hE hsub hsup).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

end GoldbachEnergy
end

-- TernaryGoldbach.Helfgott.Defs
noncomputable section
open Complex MeasureTheory ArithmeticFunction

namespace TernaryGoldbach.Helfgott

noncomputable def mellinConv (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ r in Set.Ioi (0:ℝ), f r * g (t / r) / r

noncomputable def hBase (t : ℝ) : ℝ :=
  if t ∈ Set.Icc (0:ℝ) 2 then t ^ 2 * (2 - t) ^ 3 * Real.exp (t - 1 / 2) else 0

noncomputable def F (H y : ℝ) : ℝ := Real.sin (H * Real.log y) / (Real.pi * Real.log y)

noncomputable def hH (H t : ℝ) : ℝ :=
  ∫ y in Set.Ioi (0:ℝ), hBase (t / y) * F H y / y

noncomputable def etaPlus (t : ℝ) : ℝ := hH 200 t * t * Real.exp (-t ^ 2 / 2)

noncomputable def eta2 (t : ℝ) : ℝ :=
  if 0 < t then 4 * max (Real.log 2 - |Real.log (2 * t)|) 0 else 0

noncomputable def phi (t : ℝ) : ℝ := t ^ 2 * Real.exp (-t ^ 2 / 2)

def κ : ℝ := 49

noncomputable def etaStar (t : ℝ) : ℝ := mellinConv eta2 phi (κ * t)

noncomputable def S (η : ℝ → ℝ) (x α : ℝ) : ℂ :=
  ∑' n : ℕ, ((Λ n * η (n / x) : ℝ) : ℂ) * e (n * α)

noncomputable def majorArcs (δ₀ r x : ℝ) : Set ℝ :=
  (⋃ (q : ℕ) (_ : 1 ≤ q ∧ (q : ℝ) ≤ r ∧ Odd q) (a : ℤ) (_ : IsCoprime a (q : ℤ)),
      Set.Ioo (a / q - δ₀ * r / (2 * q * x)) (a / q + δ₀ * r / (2 * q * x))) ∪
  (⋃ (q : ℕ) (_ : 1 ≤ q ∧ (q : ℝ) ≤ 2 * r ∧ Even q) (a : ℤ) (_ : IsCoprime a (q : ℤ)),
      Set.Ioo (a / q - δ₀ * r / (q * x)) (a / q + δ₀ * r / (q * x)))

theorem measurableSet_majorArcs (δ₀ r x : ℝ) : MeasurableSet (majorArcs δ₀ r x) := by
  unfold majorArcs
  refine MeasurableSet.union ?_ ?_ <;>
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Ioo

def r₀ : ℝ := 150000

noncomputable def xOf (N : ℕ) : ℝ := N / (2 + 9 / (196 * √(2 * Real.pi)))

noncomputable def integrand (N : ℕ) (α : ℝ) : ℂ :=
  S etaPlus (xOf N) α ^ 2 * S etaStar (xOf N) α * e (-(N * α))

open Classical in

noncomputable def repSum (P : ℕ → Prop) (N : ℕ) : ℝ :=
  ∑ n₁ ∈ Finset.range (N + 1), ∑ n₂ ∈ Finset.range (N + 1), ∑ n₃ ∈ Finset.range (N + 1),
    if n₁ + n₂ + n₃ = N ∧ P n₁ ∧ P n₂ ∧ P n₃ then
      Λ n₁ * Λ n₂ * Λ n₃ * etaPlus (n₁ / xOf N) * etaPlus (n₂ / xOf N) *
        etaStar (n₃ / xOf N)
    else 0

end TernaryGoldbach.Helfgott
end

-- TernaryGoldbach.Helfgott.Numerics
noncomputable section
namespace TernaryGoldbach.Helfgott

theorem xOf_denom_bounds : 0 < 2 + 9 / (196 * √(2 * Real.pi)) ∧
    2 + 9 / (196 * √(2 * Real.pi)) ≤ 2.02 := by
  have hpi := Real.pi_gt_three
  have hs : (2.4 : ℝ) ≤ √(2 * Real.pi) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hs0 : 0 < √(2 * Real.pi) := by linarith
  refine ⟨by positivity, ?_⟩
  have : 9 / (196 * √(2 * Real.pi)) ≤ 9 / (196 * 2.4) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have h2 : (9 : ℝ) / (196 * 2.4) ≤ 0.02 := by norm_num
  linarith

theorem final_inequality (N : ℕ) (hN : 10 ^ 27 ≤ N) :
    7.3306 * (N * √N) * Real.log N < (1.049 - 1.0376) * xOf N ^ 2 / κ := by
  obtain ⟨hc0, hc1⟩ := xOf_denom_bounds
  set c := 2 + 9 / (196 * √(2 * Real.pi)) with hc
  have hNr : (10 : ℝ) ^ 27 ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNr
  set s := √(√(N : ℝ)) with hs
  have hs2 : s ^ 2 = √(N : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs4 : s ^ 4 = (N : ℝ) := by
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2, Real.sq_sqrt hN0.le]
  have hs0 : 0 < s := Real.sqrt_pos.2 (Real.sqrt_pos.2 hN0)
  have hsbig : (10 : ℝ) ^ 6 ≤ s := by
    by_contra h
    push Not at h
    have : s ^ 4 < ((10 : ℝ) ^ 6) ^ 4 := pow_lt_pow_left₀ h hs0.le (by norm_num)
    rw [hs4] at this
    linarith [show ((10 : ℝ) ^ 6) ^ 4 ≤ 10 ^ 27 by norm_num]
  have hlog : Real.log N = 4 * Real.log s := by
    rw [← hs4, Real.log_pow]; push_cast; ring
  have hlogs : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs0).trans (by linarith)
  have hx : xOf N ^ 2 = s ^ 8 / c ^ 2 := by
    rw [xOf, div_pow, ← hs4]; ring
  rw [hx, hlog, ← hs2, ← hs4]
  have hc2 : c ^ 2 ≤ 4.0804 := by nlinarith [mul_le_mul hc1 hc1 hc0.le (by norm_num)]
  have hc2' : 0 < c ^ 2 := by positivity
  have lhs : 7.3306 * (s ^ 4 * s ^ 2) * (4 * Real.log s) ≤ 29.3224 * s ^ 7 := by
    have : s ^ 4 * s ^ 2 * Real.log s ≤ s ^ 4 * s ^ 2 * s :=
      mul_le_mul_of_nonneg_left hlogs (by positivity)
    nlinarith
  have rhs : 0.0114 * s ^ 8 / (4.0804 * 49) ≤ (1.049 - 1.0376) * (s ^ 8 / c ^ 2) / κ := by
    rw [κ]
    have : s ^ 8 / 4.0804 ≤ s ^ 8 / c ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) hc2' hc2
    have h8 : 0 ≤ s ^ 8 := by positivity
    calc 0.0114 * s ^ 8 / (4.0804 * 49) = (1.049 - 1.0376) * (s ^ 8 / 4.0804) / 49 := by
          ring
      _ ≤ _ := by gcongr
  have key : 29.3224 * s ^ 7 < 0.0114 * s ^ 8 / (4.0804 * 49) := by
    have h7 : 0 < s ^ 7 := by positivity
    have : s ^ 8 = s * s ^ 7 := by ring
    rw [this, lt_div_iff₀ (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right hsbig h7.le]
  linarith

set_option maxRecDepth 10000 in
theorem final_inequality_crude (N : ℕ) (hN : 10 ^ 27 ≤ N) :
    6.7e6 * (N * √N) * Real.log N < (1.049 - 1.0376) * xOf N ^ 2 / κ := by
  obtain ⟨hc0, hc1⟩ := xOf_denom_bounds
  set c := 2 + 9 / (196 * √(2 * Real.pi)) with hc
  have hNr : (10 : ℝ) ^ 27 ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNr

  set a := √(N : ℝ)
  set b := √a
  set d := √b
  set f := √d
  set g := √f
  set v := √g
  have ha : a ^ 2 = N := Real.sq_sqrt hN0.le
  have hb : b ^ 2 = a := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hd : d ^ 2 = b := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hf : f ^ 2 = d := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hg : g ^ 2 = f := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hv : v ^ 2 = g := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hv32 : v ^ 32 = a := by
    rw [show v ^ 32 = ((((v ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 by ring, hv, hg, hf, hd, hb]
  have hv64 : v ^ 64 = (N : ℝ) := by
    rw [show v ^ 64 = (v ^ 32) ^ 2 by ring, hv32, ha]
  have hv0 : 0 < v := by
    have h1 : 0 < a := Real.sqrt_pos.2 hN0
    have h2 : 0 < b := Real.sqrt_pos.2 h1
    have h3 : 0 < d := Real.sqrt_pos.2 h2
    have h4 : 0 < f := Real.sqrt_pos.2 h3
    have h5 : 0 < g := Real.sqrt_pos.2 h4
    exact Real.sqrt_pos.2 h5
  have hvbig : (2.64 : ℝ) ≤ v := by
    by_contra h
    push Not at h
    have : v ^ 64 < (2.64 : ℝ) ^ 64 := pow_lt_pow_left₀ h hv0.le (by norm_num)
    rw [hv64] at this
    linarith [show (2.64 : ℝ) ^ 64 ≤ 10 ^ 27 by norm_num]
  have hlog : Real.log N = 64 * Real.log v := by
    rw [← hv64, Real.log_pow]; push_cast; ring

  have hlogv : Real.log v ≤ v / 2.7 := by
    have he := Real.exp_one_gt_d9
    have he0 : 0 < Real.exp 1 := Real.exp_pos 1
    have h1 := Real.log_le_sub_one_of_pos (div_pos hv0 he0)
    rw [Real.log_div hv0.ne' he0.ne', Real.log_exp] at h1
    have : v / Real.exp 1 ≤ v / 2.7 := div_le_div_of_nonneg_left hv0.le (by norm_num) (by linarith)
    linarith
  have hx : xOf N ^ 2 = v ^ 128 / c ^ 2 := by
    rw [xOf, div_pow, ← hv64]; ring
  rw [hx, hlog, ← hv32, ← hv64]
  have hc2 : c ^ 2 ≤ 4.0804 := by nlinarith [mul_le_mul hc1 hc1 hc0.le (by norm_num)]
  have hc2' : 0 < c ^ 2 := by positivity
  have lhs : 6.7e6 * (v ^ 64 * v ^ 32) * (64 * Real.log v) ≤ 1.589e8 * v ^ 97 := by
    have : v ^ 64 * v ^ 32 * Real.log v ≤ v ^ 64 * v ^ 32 * (v / 2.7) :=
      mul_le_mul_of_nonneg_left hlogv (by positivity)
    have e : v ^ 64 * v ^ 32 * (v / 2.7) = v ^ 97 / 2.7 := by ring
    have h97 : 0 ≤ v ^ 97 := by positivity
    rw [e] at this
    rw [show 6.7e6 * (v ^ 64 * v ^ 32) * (64 * Real.log v) = 4.288e8 * (v ^ 64 * v ^ 32 * Real.log v)
      by ring]
    calc 4.288e8 * (v ^ 64 * v ^ 32 * Real.log v) ≤ 4.288e8 * (v ^ 97 / 2.7) := by gcongr
      _ ≤ 1.589e8 * v ^ 97 := by rw [mul_div_assoc']; rw [div_le_iff₀ (by norm_num)]; nlinarith
  have rhs : 0.0114 * v ^ 128 / (4.0804 * 49) ≤ (1.049 - 1.0376) * (v ^ 128 / c ^ 2) / κ := by
    rw [κ]
    have : v ^ 128 / 4.0804 ≤ v ^ 128 / c ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) hc2' hc2
    calc 0.0114 * v ^ 128 / (4.0804 * 49) = (1.049 - 1.0376) * (v ^ 128 / 4.0804) / 49 := by
          ring
      _ ≤ _ := by gcongr
  have key : 1.589e8 * v ^ 97 < 0.0114 * v ^ 128 / (4.0804 * 49) := by
    have h97 : 0 < v ^ 97 := by positivity
    have h31 : (2.64 : ℝ) ^ 31 ≤ v ^ 31 := pow_le_pow_left₀ (by norm_num) hvbig 31
    rw [show v ^ 128 = v ^ 31 * v ^ 97 by ring, lt_div_iff₀ (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right h31 h97.le]
  linarith

end TernaryGoldbach.Helfgott
end

-- TernaryGoldbach.Helfgott.NonPrime
noncomputable section
open Finset
open ArithmeticFunction (vonMangoldt_nonneg vonMangoldt_le_log vonMangoldt_apply_prime)
open scoped ArithmeticFunction.vonMangoldt

namespace TernaryGoldbach.Helfgott

noncomputable def psi (N : ℕ) : ℝ := ∑ n ∈ range (N + 1), Λ n

open Classical in

noncomputable def theta (N : ℕ) : ℝ := ∑ n ∈ range (N + 1), if n.Prime then Λ n else 0

noncomputable def tri (f g h : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n₁ ∈ range (N + 1), ∑ n₂ ∈ range (N + 1), ∑ n₃ ∈ range (N + 1),
    if n₁ + n₂ + n₃ = N then f n₁ * g n₂ * h n₃ else 0

theorem tri_swap23 (f g h : ℕ → ℝ) (N : ℕ) : tri f g h N = tri f h g N := by
  unfold tri
  refine sum_congr rfl fun n₁ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n₂ _ => sum_congr rfl fun n₃ _ => ?_
  rw [show n₁ + n₃ + n₂ = n₁ + n₂ + n₃ by ring, mul_right_comm]

theorem tri_le {f g h : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (hh : ∀ n, 0 ≤ h n)
    {N : ℕ} {B : ℝ} (hB : ∀ n ≤ N, h n ≤ B) :
    tri f g h N ≤ (∑ n ∈ range (N + 1), f n) * (∑ n ∈ range (N + 1), g n) * B := by
  have hB0 : 0 ≤ B := (hh 0).trans (hB 0 (Nat.zero_le _))
  rw [sum_mul_sum, sum_mul]
  refine sum_le_sum fun n₁ _ => ?_
  rw [sum_mul]
  refine sum_le_sum fun n₂ _ => ?_
  rw [← sum_filter]
  calc ∑ n₃ ∈ (range (N + 1)).filter (fun n₃ => n₁ + n₂ + n₃ = N), f n₁ * g n₂ * h n₃
      ≤ ((range (N + 1)).filter (fun n₃ => n₁ + n₂ + n₃ = N)).card • (f n₁ * g n₂ * B) := by
        refine sum_le_card_nsmul _ _ _ fun n₃ hn₃ => ?_
        rw [mem_filter] at hn₃
        exact mul_le_mul_of_nonneg_left (hB n₃ (by omega)) (mul_nonneg (hf _) (hg _))
    _ ≤ 1 • (f n₁ * g n₂ * B) := by
        refine nsmul_le_nsmul_left (mul_nonneg (mul_nonneg (hf _) (hg _)) hB0) ?_
        refine card_le_one.2 fun a ha b hb => ?_
        rw [mem_filter] at ha hb
        omega
    _ = f n₁ * g n₂ * B := one_nsmul _

theorem vonMangoldt_le_log_of_le {n N : ℕ} (hN : 1 ≤ N) (hn : n ≤ N) : Λ n ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp only [ArithmeticFunction.map_zero]
    exact Real.log_nonneg (by exact_mod_cast hN)
  · exact vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast hn))

def Good (n : ℕ) : Prop := n.Prime ∧ Odd n

open Classical in

noncomputable def ΛBad (n : ℕ) : ℝ := if Good n then 0 else Λ n

theorem ΛBad_nonneg (n : ℕ) : 0 ≤ ΛBad n := by
  unfold ΛBad; split_ifs <;> simp [vonMangoldt_nonneg]

theorem ΛBad_le (n : ℕ) : ΛBad n ≤ Λ n := by
  unfold ΛBad; split_ifs <;> simp [vonMangoldt_nonneg]

theorem sum_ΛBad_le (N : ℕ) : ∑ n ∈ range (N + 1), ΛBad n ≤ psi N - theta N + Real.log 2 := by
  classical
  have hsplit : psi N - theta N = ∑ n ∈ range (N + 1), if n.Prime then 0 else Λ n := by
    rw [psi, theta, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    split_ifs <;> ring
  have hlog2 : ∑ n ∈ range (N + 1), (if n = 2 then Real.log 2 else 0) ≤ Real.log 2 := by
    rw [sum_ite_eq' (range (N + 1)) 2 (fun _ => Real.log 2)]
    split_ifs
    · exact le_rfl
    · exact Real.log_nonneg (by norm_num)
  rw [hsplit]
  refine le_trans ?_ (add_le_add le_rfl hlog2)
  rw [← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  unfold ΛBad Good
  have h2 : (0:ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  by_cases hp : n.Prime
  · by_cases ho : Odd n
    · simp only [hp, ho, and_self, ite_true]
      split_ifs <;> linarith
    · have : n = 2 := (hp.eq_two_or_odd').resolve_right ho
      subst this
      simp [hp, ho, vonMangoldt_apply_prime hp]
  · simp only [hp, false_and, ite_false, ite_true]
    split_ifs <;> simp [vonMangoldt_nonneg, h2]

theorem repSum_sub_le_of_bounds {N : ℕ} (hN : 1 ≤ N) {Ap As : ℝ}
    (hAp : ∀ t, 0 ≤ t → |etaPlus t| ≤ Ap) (hAs : ∀ t, 0 ≤ t → |etaStar t| ≤ As) :
    repSum (fun _ => True) N - repSum Good N ≤
      3 * (Ap ^ 2 * As) * Real.log N * (psi N - theta N + Real.log 2) * psi N := by
  classical
  have hx : 0 < xOf N := div_pos (by exact_mod_cast hN) xOf_denom_bounds.1
  have hAp0 : 0 ≤ Ap := (abs_nonneg _).trans (hAp 0 le_rfl)
  have hAs0 : 0 ≤ As := (abs_nonneg _).trans (hAs 0 le_rfl)
  set A := Ap ^ 2 * As
  have hA0 : 0 ≤ A := mul_nonneg (sq_nonneg _) hAs0

  have hpt : repSum (fun _ => True) N - repSum Good N ≤
      A * (tri ΛBad (fun n => Λ n) (fun n => Λ n) N + tri (fun n => Λ n) ΛBad (fun n => Λ n) N +
        tri (fun n => Λ n) (fun n => Λ n) ΛBad N) := by
    unfold repSum tri
    simp only [← sum_sub_distrib, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun n₁ _ => sum_le_sum fun n₂ _ => sum_le_sum fun n₃ _ => ?_
    have hΛ := fun n : ℕ => (vonMangoldt_nonneg (n := n))
    by_cases hs : n₁ + n₂ + n₃ = N
    · simp only [hs, true_and, and_true, ite_true]
      have hterm : |Λ n₁ * Λ n₂ * Λ n₃ * etaPlus (n₁ / xOf N) * etaPlus (n₂ / xOf N) *
          etaStar (n₃ / xOf N)| ≤ A * (Λ n₁ * Λ n₂ * Λ n₃) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hΛ n₁),
          abs_of_nonneg (hΛ n₂), abs_of_nonneg (hΛ n₃)]
        have h1 := hAp (n₁ / xOf N) (by positivity)
        have h2 := hAp (n₂ / xOf N) (by positivity)
        have h3 := hAs (n₃ / xOf N) (by positivity)
        have hP : 0 ≤ Λ n₁ * Λ n₂ * Λ n₃ := mul_nonneg (mul_nonneg (hΛ n₁) (hΛ n₂)) (hΛ n₃)
        calc Λ n₁ * Λ n₂ * Λ n₃ * |etaPlus (n₁ / xOf N)| * |etaPlus (n₂ / xOf N)| *
              |etaStar (n₃ / xOf N)|
            ≤ Λ n₁ * Λ n₂ * Λ n₃ * Ap * Ap * As := by gcongr
          _ = A * (Λ n₁ * Λ n₂ * Λ n₃) := by simp only [A]; ring
      have hB1 := ΛBad_nonneg n₁
      have hB2 := ΛBad_nonneg n₂
      have hB3 := ΛBad_nonneg n₃
      have hT : 0 ≤ ΛBad n₁ * Λ n₂ * Λ n₃ + Λ n₁ * ΛBad n₂ * Λ n₃ + Λ n₁ * Λ n₂ * ΛBad n₃ := by
        have := hΛ n₁; have := hΛ n₂; have := hΛ n₃; positivity
      split_ifs with hg
      · rw [sub_self]; exact mul_nonneg hA0 hT
      · rw [sub_zero]
        refine (le_abs_self _).trans (hterm.trans (mul_le_mul_of_nonneg_left ?_ hA0))
        have := hΛ n₁; have := hΛ n₂; have := hΛ n₃
        simp only [not_and_or] at hg
        rcases hg with hg | hg | hg
        · have : ΛBad n₁ = Λ n₁ := by simp [ΛBad, hg]
          rw [this]; nlinarith [mul_nonneg (mul_nonneg (hΛ n₁) hB2) (hΛ n₃),
            mul_nonneg (mul_nonneg (hΛ n₁) (hΛ n₂)) hB3]
        · have : ΛBad n₂ = Λ n₂ := by simp [ΛBad, hg]
          rw [this]; nlinarith [mul_nonneg (mul_nonneg hB1 (hΛ n₂)) (hΛ n₃),
            mul_nonneg (mul_nonneg (hΛ n₁) (hΛ n₂)) hB3]
        · have : ΛBad n₃ = Λ n₃ := by simp [ΛBad, hg]
          rw [this]; nlinarith [mul_nonneg (mul_nonneg hB1 (hΛ n₂)) (hΛ n₃),
            mul_nonneg (mul_nonneg (hΛ n₁) hB2) (hΛ n₃)]
    · simp [hs]

  have hΛ0 : ∀ n, 0 ≤ (fun n => Λ n) n := fun n => vonMangoldt_nonneg
  have hlog : ∀ n ≤ N, (fun n => Λ n) n ≤ Real.log N := fun n hn =>
    vonMangoldt_le_log_of_le hN hn
  have hlogB : ∀ n ≤ N, ΛBad n ≤ Real.log N := fun n hn =>
    (ΛBad_le n).trans (vonMangoldt_le_log_of_le hN hn)
  have T1 := tri_le ΛBad_nonneg hΛ0 hΛ0 hlog
  have T2 := tri_le hΛ0 ΛBad_nonneg hΛ0 hlog
  have T3 : tri (fun n => Λ n) (fun n => Λ n) ΛBad N ≤
      (∑ n ∈ range (N + 1), Λ n) * (∑ n ∈ range (N + 1), ΛBad n) * Real.log N := by
    rw [tri_swap23]; exact tri_le hΛ0 ΛBad_nonneg hΛ0 hlog
  have hbad := sum_ΛBad_le N
  have hpsi0 : 0 ≤ psi N := sum_nonneg fun n _ => vonMangoldt_nonneg
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hsumB0 : 0 ≤ ∑ n ∈ range (N + 1), ΛBad n := sum_nonneg fun n _ => ΛBad_nonneg n
  change _ ≤ (∑ n ∈ range (N + 1), ΛBad n) * psi N * Real.log N at T1
  change _ ≤ psi N * (∑ n ∈ range (N + 1), ΛBad n) * Real.log N at T2
  change _ ≤ psi N * (∑ n ∈ range (N + 1), ΛBad n) * Real.log N at T3
  have hmono : (∑ n ∈ range (N + 1), ΛBad n) * psi N * Real.log N ≤
      (psi N - theta N + Real.log 2) * psi N * Real.log N := by gcongr
  calc repSum (fun _ => True) N - repSum Good N
      ≤ A * (3 * ((∑ n ∈ range (N + 1), ΛBad n) * psi N * Real.log N)) := by
        refine hpt.trans (mul_le_mul_of_nonneg_left ?_ hA0)
        linarith
    _ ≤ A * (3 * ((psi N - theta N + Real.log 2) * psi N * Real.log N)) := by gcongr
    _ = _ := by ring

end TernaryGoldbach.Helfgott
end

namespace FourPrime.Raw
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch14x13 : RangeOK 304201334790 305241522182 :=
  checked dataBatch14x13 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch14x14 : RangeOK 305241522182 306281709574 :=
  checked dataBatch14x14 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch14x15 : RangeOK 306281709574 307321896966 :=
  checked dataBatch14x15 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch14x16 : RangeOK 307321896966 308362084358 :=
  checked dataBatch14x16 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch14x17 : RangeOK 308362084358 309402271750 :=
  checked dataBatch14x17 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch14x18 : RangeOK 309402271750 310344941574 :=
  checked dataBatch14x18 (by decide +kernel) (by decide) (by decide +kernel)
end FourPrime.Raw
