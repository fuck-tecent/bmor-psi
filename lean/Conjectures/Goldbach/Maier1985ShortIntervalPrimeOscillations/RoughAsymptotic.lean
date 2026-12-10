import Mathlib
import Lib.Speed
import Conjectures.Goldbach.Maier1985ShortIntervalPrimeOscillations.Buchstab
import Conjectures.Goldbach.Maier1985ShortIntervalPrimeOscillations.PrimeBounds

noncomputable section

namespace Conjectures.Goldbach.Maier1985.RoughAsymptotic

open Real Set Filter Topology MeasureTheory Finset Classical
open Conjectures.Goldbach.Maier1985.Buchstab
open Conjectures.Goldbach.Maier1985.PrimeBounds

/-! ### Rough-Number Counting Functions -/

def roughCount (x z : ℝ) : ℕ :=
  ((Finset.Icc (1 : ℕ) ⌊x⌋₊).filter
    (fun n : ℕ => ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z → ¬ p ∣ n)).card

def roughCountStrict (x z : ℝ) : ℕ :=
  ((Finset.Icc (1 : ℕ) ⌊x⌋₊).filter
    (fun n : ℕ => ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬ p ∣ n)).card

/-! ### Smooth Piecewise Extension of Buchstab Function on `[k, k + 1]` -/

lemma buchstab_eq_log_on_Icc_two_three {s : ℝ} (h2 : 2 ≤ s) (h3 : s ≤ 3) :
    buchstab s = (1 + Real.log (s - 1)) / s := by
  have heq := buchstab_integral_eq (a := 2) (b := s) le_rfl h2
  have hb2 : (2 : ℝ) * buchstab 2 = 1 := by
    rw [buchstab_eq_inv (by norm_num) (by norm_num)]; norm_num
  have hInt : ∫ t in (2 : ℝ)..s, buchstab (t - 1) = Real.log (s - 1) := by
    have hcongr : ∫ t in (2 : ℝ)..s, buchstab (t - 1) = ∫ t in (2 : ℝ)..s, 1 / (t - 1) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le h2] at ht
      exact buchstab_eq_inv (by linarith [ht.1]) (by linarith [ht.2])
    rw [hcongr]
    have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) s,
        HasDerivAt (fun x : ℝ => Real.log (x - 1)) (1 / (t - 1)) t := by
      intro t ht
      rw [Set.uIcc_of_le h2] at ht
      have hpos : 0 < t - 1 := by linarith [ht.1]
      have h1 : HasDerivAt (fun x : ℝ => x - 1) 1 t := (hasDerivAt_id' t).sub_const 1
      have h2' := h1.log hpos.ne'
      convert h2' using 1
    have hCont : ContinuousOn (fun t : ℝ => 1 / (t - 1)) (Set.Icc (2 : ℝ) s) := by
      apply ContinuousOn.div continuousOn_const (continuous_id.sub continuous_const).continuousOn
      intro t ht; change t - 1 ≠ 0; linarith [ht.1]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hCont.intervalIntegrable_of_Icc (μ := volume) h2)
    have hlog1 : Real.log ((2 : ℝ) - 1) = 0 := by norm_num
    rw [hftc, hlog1, sub_zero]
  have hs0 : s ≠ 0 := by linarith
  rw [eq_div_iff hs0]
  linarith

def buchstabSmooth (k : ℕ) (s : ℝ) : ℝ :=
  if k = 1 then 1 / s
  else if k = 2 then (1 + Real.log (s - 1)) / s
  else buchstab s

def buchstabSmoothDeriv (k : ℕ) (s : ℝ) : ℝ :=
  if k = 1 then -1 / s ^ 2
  else if k = 2 then (1 / (s - 1) - (1 + Real.log (s - 1)) / s) / s
  else (buchstab (s - 1) - buchstab s) / s

lemma buchstabSmooth_eq {k : ℕ} (_hk : 1 ≤ k) {s : ℝ}
    (hlo : (k : ℝ) ≤ s) (hhi : s ≤ (k : ℝ) + 1) :
    buchstabSmooth k s = buchstab s := by
  unfold buchstabSmooth
  split_ifs with h1 h2
  · subst h1
    norm_num at hlo hhi
    exact (buchstab_eq_inv hlo hhi).symm
  · subst h2
    norm_num at hlo hhi
    exact (buchstab_eq_log_on_Icc_two_three hlo hhi).symm
  · rfl

lemma buchstabSmooth_hasDerivAt {k : ℕ} (hk : 1 ≤ k) {s : ℝ}
    (hlo : (k : ℝ) ≤ s) (hhi : s ≤ (k : ℝ) + 1) :
    HasDerivAt (buchstabSmooth k) (buchstabSmoothDeriv k s) s := by
  unfold buchstabSmooth buchstabSmoothDeriv
  split_ifs with h1 h2
  · subst h1
    norm_num at hlo hhi
    have hs0 : s ≠ 0 := by linarith
    have h := (hasDerivAt_id' s).inv hs0
    convert h using 1
    ext x; simp only [one_div, Pi.inv_apply]
  · subst h2
    norm_num at hlo hhi
    have hs0 : s ≠ 0 := by linarith
    have hs1 : s - 1 ≠ 0 := by linarith
    have hnum : HasDerivAt (fun x : ℝ => 1 + Real.log (x - 1)) (1 / (s - 1)) s := by
      have hsub : HasDerivAt (fun x : ℝ => x - 1) 1 s := (hasDerivAt_id' s).sub_const 1
      have hlog := (hsub.log hs1).const_add 1
      convert hlog using 1
    have hq := hnum.div (hasDerivAt_id' s) hs0
    convert hq using 1
    field_simp [hs0, hs1]
  · have hk3 : 3 ≤ k := by omega
    have hk3R : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    have hs2 : 2 < s := by linarith
    have hs0 : s ≠ 0 := by linarith
    have hd := (buchstab_hasDerivAt hs2).div (hasDerivAt_id' s) hs0
    have hcongr : (fun x : ℝ => x * buchstab x / x) =ᶠ[𝓝 s] buchstab := by
      filter_upwards [isOpen_Ioi.mem_nhds (show s ∈ Set.Ioi (0 : ℝ) from by change (0 : ℝ) < s; linarith)] with x hx
      have hx0 : x ≠ 0 := ne_of_gt (Set.mem_Ioi.mp hx)
      field_simp [hx0]
    have hd' := hd.congr_of_eventuallyEq hcongr.symm
    convert hd' using 1
    field_simp [hs0]

lemma buchstabSmoothDeriv_abs_le_one {k : ℕ} (hk : 1 ≤ k) {s : ℝ}
    (hlo : (k : ℝ) ≤ s) (hhi : s ≤ (k : ℝ) + 1) :
    |buchstabSmoothDeriv k s| ≤ 1 := by
  unfold buchstabSmoothDeriv
  split_ifs with h1 h2
  · subst h1
    norm_num at hlo hhi
    rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity : 0 < s ^ 2)]
    rw [div_le_one (by positivity)]
    nlinarith
  · subst h2
    norm_num at hlo hhi
    have hlog : (1 + Real.log (s - 1)) / s = buchstab s := (buchstab_eq_log_on_Icc_two_three hlo hhi).symm
    have hinv : 1 / (s - 1) = buchstab (s - 1) :=
      (buchstab_eq_inv (by linarith) (by linarith)).symm
    rw [hlog, hinv]
    have hb1 := buchstab_mem_Icc (by linarith : 1 ≤ s - 1)
    have hb2 := buchstab_mem_Icc (by linarith : 1 ≤ s)
    rw [abs_div, abs_of_pos (by linarith : 0 < s), div_le_one (by linarith)]
    rw [abs_le]
    constructor <;> linarith
  · have hk3 : 3 ≤ k := by omega
    have hk3R : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    have hb1 := buchstab_mem_Icc (by linarith : 1 ≤ s - 1)
    have hb2 := buchstab_mem_Icc (by linarith : 1 ≤ s)
    rw [abs_div, abs_of_pos (by linarith : 0 < s), div_le_one (by linarith)]
    rw [abs_le]
    constructor <;> linarith

lemma buchstabSmoothDeriv_continuousOn {k : ℕ} (hk : 1 ≤ k) :
    ContinuousOn (buchstabSmoothDeriv k) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
  unfold buchstabSmoothDeriv
  split_ifs with h1 h2
  · subst h1
    push_cast
    apply ContinuousOn.div continuousOn_const (continuousOn_id.pow 2)
    intro s hs; exact pow_ne_zero 2 (by change s ≠ 0; linarith [hs.1])
  · subst h2
    push_cast
    apply ContinuousOn.div _ continuousOn_id (fun s hs => by dsimp only [id_eq]; linarith [hs.1])
    refine ContinuousOn.sub ?_ ?_
    · apply ContinuousOn.div continuousOn_const (continuous_id.sub continuous_const).continuousOn
      intro s hs; change s - 1 ≠ 0; linarith [hs.1]
    · apply ContinuousOn.div _ continuousOn_id (fun s hs => by dsimp only [id_eq]; linarith [hs.1])
      refine continuousOn_const.add ?_
      exact Real.continuousOn_log.comp (continuous_id.sub continuous_const).continuousOn
        (fun s hs => by change s - 1 ≠ 0; linarith [hs.1])
  · have hk3 : 3 ≤ k := by omega
    have hk3R : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    apply ContinuousOn.div _ continuousOn_id (fun s hs => by dsimp only [id_eq]; linarith [hs.1])
    refine ContinuousOn.sub ?_ ?_
    · exact continuousOn_buchstab_Ici.comp (continuous_id.sub continuous_const).continuousOn
        (fun s hs => by change 1 ≤ s - 1; linarith [hs.1])
    · exact continuousOn_buchstab_Ici.mono (fun s hs => by change 1 ≤ s; linarith [hs.1])

lemma buchstabSmooth_continuousOn_open {k : ℕ} (hk : 1 ≤ k) :
    ContinuousOn (fun r : ℝ => buchstabSmooth k (r - 1)) (Set.Ioi ((k : ℝ) + 1 / 2)) := by
  unfold buchstabSmooth
  split_ifs with h1 h2
  · subst h1
    push_cast
    apply ContinuousOn.div continuousOn_const (continuous_id.sub continuous_const).continuousOn
    intro r hr; change r - 1 ≠ 0; linarith [Set.mem_Ioi.mp hr]
  · subst h2
    push_cast
    apply ContinuousOn.div _ (continuous_id.sub continuous_const).continuousOn
      (fun r hr => by change r - 1 ≠ 0; linarith [Set.mem_Ioi.mp hr])
    refine continuousOn_const.add ?_
    exact Real.continuousOn_log.comp
      ((continuous_id.sub continuous_const).sub continuous_const).continuousOn
      (fun r hr => by change r - 1 - 1 ≠ 0; linarith [Set.mem_Ioi.mp hr])
  · have hk3 : 3 ≤ k := by omega
    have hk3R : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    exact continuousOn_buchstab_Ici.comp (continuous_id.sub continuous_const).continuousOn
      (fun r hr => by change 1 ≤ r - 1; linarith [Set.mem_Ioi.mp hr])

/-! ### Change-of-Variables Integral and Abel Summation Step -/

lemma buchstab_change_of_vars {k : ℕ} (hk : 1 ≤ k) {z x w : ℝ}
    (hz : 2 ≤ z) (hzw : z ≤ w) (hw : w = x ^ (1 / ((k : ℝ) + 1)))
    (hx_lo : z ^ (k + 1) < x) (hx_hi : x ≤ z ^ (k + 2)) :
    ∫ t in z..w, buchstabSmooth k (Real.log x / Real.log t - 1) / (t * (Real.log t) ^ 2) =
      (1 / Real.log x) * ∫ s in ((k : ℝ) + 1)..(Real.log x / Real.log z), buchstab (s - 1) := by
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hx0 : 0 < x := lt_trans (by positivity) hx_lo
  have hlogx : 0 < Real.log x := by
    have h1 : ((k : ℝ) + 1) * Real.log z < Real.log x := by
      have h := Real.log_lt_log (by positivity) hx_lo
      rw [Real.log_pow] at h; push_cast at h; exact h
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hlogw : Real.log w = Real.log x / ((k : ℝ) + 1) := by
    rw [hw, Real.log_rpow hx0]; ring
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsw : Real.log x / Real.log w = (k : ℝ) + 1 := by
    rw [hlogw]; field_simp [hlogx.ne', hk1_pos.ne']
  have hsz_lo : (k : ℝ) + 1 ≤ Real.log x / Real.log z := by
    rw [le_div_iff₀ hlogz]
    have h := Real.log_le_log (by positivity) hx_lo.le
    rw [Real.log_pow] at h; push_cast at h; exact h
  have hsz_hi : Real.log x / Real.log z ≤ (k : ℝ) + 2 := by
    rw [div_le_iff₀ hlogz]
    have h := Real.log_le_log hx0 hx_hi
    rw [Real.log_pow] at h; push_cast at h; exact h
  let H : ℝ → ℝ := fun t =>
    -(1 / Real.log x) * ∫ s in ((k : ℝ) + 1)..(Real.log x / Real.log t), buchstabSmooth k (s - 1)
  have hContOpen := buchstabSmooth_continuousOn_open hk
  have hderiv : ∀ t ∈ Set.uIcc z w,
      HasDerivAt H (buchstabSmooth k (Real.log x / Real.log t - 1) / (t * (Real.log t) ^ 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le hzw] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlogt : 0 < Real.log t := lt_of_lt_of_le hlogz (Real.log_le_log (by linarith) ht.1)
    have hlogt_le : Real.log t ≤ Real.log w := Real.log_le_log ht0 ht.2
    have hst_lo : (k : ℝ) + 1 ≤ Real.log x / Real.log t := by
      rw [← hsw]
      exact div_le_div_of_nonneg_left hlogx.le hlogt hlogt_le
    have hst_mem : Real.log x / Real.log t ∈ Set.Ioi ((k : ℝ) + 1 / 2) := by
      change (k : ℝ) + 1 / 2 < Real.log x / Real.log t; linarith
    have hIntS : IntervalIntegrable (fun r : ℝ => buchstabSmooth k (r - 1)) volume
        ((k : ℝ) + 1) (Real.log x / Real.log t) := by
      refine (hContOpen.mono ?_).intervalIntegrable_of_Icc (μ := volume) hst_lo
      intro r hr; change (k : ℝ) + 1 / 2 < r; linarith [hr.1]
    have hMeasS : StronglyMeasurableAtFilter (fun r : ℝ => buchstabSmooth k (r - 1))
        (𝓝 (Real.log x / Real.log t)) volume :=
      hContOpen.stronglyMeasurableAtFilter isOpen_Ioi _ hst_mem
    have hContAtS : ContinuousAt (fun r : ℝ => buchstabSmooth k (r - 1)) (Real.log x / Real.log t) :=
      hContOpen.continuousAt (isOpen_Ioi.mem_nhds hst_mem)
    have hdOuter : HasDerivAt (fun u : ℝ => ∫ r in ((k : ℝ) + 1)..u, buchstabSmooth k (r - 1))
        (buchstabSmooth k (Real.log x / Real.log t - 1)) (Real.log x / Real.log t) :=
      intervalIntegral.integral_hasDerivAt_right hIntS hMeasS hContAtS
    have hdInner : HasDerivAt (fun y : ℝ => Real.log x / Real.log y)
        (-Real.log x / (t * (Real.log t) ^ 2)) t := by
      have hlogd : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
      have hinv := hlogd.inv hlogt.ne'
      have hmul := hinv.const_mul (Real.log x)
      convert hmul using 1
      · ext y; simp only [div_eq_mul_inv, Pi.inv_apply]
      · field_simp [ht0.ne', hlogt.ne']
    have hcomp := (hdOuter.comp t hdInner).const_mul (-(1 / Real.log x))
    convert hcomp using 1
    · ext y; dsimp only [H, Function.comp_apply]
    · field_simp [hlogx.ne', ht0.ne', hlogt.ne']
  have hContIntegrand : ContinuousOn
      (fun t : ℝ => buchstabSmooth k (Real.log x / Real.log t - 1) / (t * (Real.log t) ^ 2))
      (Set.Icc z w) := by
    apply ContinuousOn.div
    · refine hContOpen.comp ?_ ?_
      · apply ContinuousOn.div continuousOn_const
          (Real.continuousOn_log.mono (fun t ht => by change t ≠ 0; linarith [ht.1]))
        intro t ht
        exact ne_of_gt (lt_of_lt_of_le hlogz (Real.log_le_log (by linarith) ht.1))
      · intro t ht
        have hlogt : 0 < Real.log t := lt_of_lt_of_le hlogz (Real.log_le_log (by linarith) ht.1)
        have hlogt_le : Real.log t ≤ Real.log w := Real.log_le_log (by linarith [ht.1]) ht.2
        have hst_lo : (k : ℝ) + 1 ≤ Real.log x / Real.log t := by
          rw [← hsw]
          exact div_le_div_of_nonneg_left hlogx.le hlogt hlogt_le
        change (k : ℝ) + 1 / 2 < Real.log x / Real.log t
        linarith
    · refine continuousOn_id.mul ?_
      exact (Real.continuousOn_log.mono (fun t ht => by change t ≠ 0; linarith [ht.1])).pow 2
    · intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hlogt : 0 < Real.log t := lt_of_lt_of_le hlogz (Real.log_le_log (by linarith) ht.1)
      exact mul_ne_zero ht0.ne' (pow_ne_zero 2 hlogt.ne')
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hContIntegrand.intervalIntegrable_of_Icc (μ := volume) hzw)
  have hHw : H w = 0 := by
    dsimp only [H]
    rw [hsw, intervalIntegral.integral_same, mul_zero]
  have hHz : H z = -(1 / Real.log x) * ∫ s in ((k : ℝ) + 1)..(Real.log x / Real.log z), buchstab (s - 1) := by
    dsimp only [H]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hsz_lo] at hs
    exact buchstabSmooth_eq hk (by linarith [hs.1]) (by linarith [hs.2])
  rw [hHw, hHz] at hftc
  linarith

private lemma buchstab_g_deriv_bound {k : ℕ} (hk : 1 ≤ k) {x t : ℝ}
    (ht : 2 ≤ t) (hlogx_pos : 0 < Real.log x)
    (hlogx_le : Real.log x ≤ ((k : ℝ) + 2) * Real.log t)
    (hsr1 : (k : ℝ) ≤ Real.log x / Real.log t - 1)
    (hsr2 : Real.log x / Real.log t - 1 ≤ (k : ℝ) + 1) :
    |buchstabSmoothDeriv k (Real.log x / Real.log t - 1) * (-Real.log x / (t * (Real.log t) ^ 2)) /
        (t * (Real.log t) ^ 2) -
      buchstabSmooth k (Real.log x / Real.log t - 1) * (Real.log t + 2) / (t ^ 2 * (Real.log t) ^ 3)| ≤
      (2 * (k : ℝ) + 9) / (t ^ 2 * (Real.log t) ^ 2) := by
  have ht0 : 0 < t := by linarith
  have hlogt : (1 / 2 : ℝ) < Real.log t :=
    lt_of_lt_of_le log_two_gt_half (Real.log_le_log (by norm_num) ht)
  have hlogt0 : 0 < Real.log t := by linarith
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 := buchstabSmoothDeriv_abs_le_one hk hsr1 hsr2
  have h2 : |buchstabSmooth k (Real.log x / Real.log t - 1)| ≤ 1 := by
    rw [buchstabSmooth_eq hk hsr1 hsr2]
    have hb := buchstab_mem_Icc (by linarith : 1 ≤ Real.log x / Real.log t - 1)
    rw [abs_of_nonneg (by linarith [hb.1])]; exact hb.2
  have htri := abs_sub
    (buchstabSmoothDeriv k (Real.log x / Real.log t - 1) * (-Real.log x / (t * (Real.log t) ^ 2)) /
      (t * (Real.log t) ^ 2))
    (buchstabSmooth k (Real.log x / Real.log t - 1) * (Real.log t + 2) / (t ^ 2 * (Real.log t) ^ 3))
  have hA : |buchstabSmoothDeriv k (Real.log x / Real.log t - 1) *
      (-Real.log x / (t * (Real.log t) ^ 2)) / (t * (Real.log t) ^ 2)| ≤
      (2 * (k : ℝ) + 4) / (t ^ 2 * (Real.log t) ^ 2) := by
    rw [abs_div, abs_mul, abs_div, abs_neg, abs_of_pos hlogx_pos,
      abs_of_pos (by positivity : 0 < t * (Real.log t) ^ 2)]
    have hle1 : |buchstabSmoothDeriv k (Real.log x / Real.log t - 1)| *
        (Real.log x / (t * (Real.log t) ^ 2)) / (t * (Real.log t) ^ 2) ≤
        1 * (Real.log x / (t * (Real.log t) ^ 2)) / (t * (Real.log t) ^ 2) := by gcongr
    have hrew : 1 * (Real.log x / (t * (Real.log t) ^ 2)) / (t * (Real.log t) ^ 2) =
        Real.log x / (t ^ 2 * (Real.log t) ^ 4) := by ring
    rw [hrew] at hle1
    have hle2 : Real.log x / (t ^ 2 * (Real.log t) ^ 4) ≤
        (2 * (k : ℝ) + 4) / (t ^ 2 * (Real.log t) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1' : Real.log x ≤ (2 * (k : ℝ) + 4) * (Real.log t) ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right h1' (by positivity : 0 ≤ t ^ 2 * (Real.log t) ^ 2)
      linarith
    linarith
  have hB : |buchstabSmooth k (Real.log x / Real.log t - 1) * (Real.log t + 2) /
      (t ^ 2 * (Real.log t) ^ 3)| ≤ 5 / (t ^ 2 * (Real.log t) ^ 2) := by
    rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < Real.log t + 2),
      abs_of_pos (by positivity : 0 < t ^ 2 * (Real.log t) ^ 3)]
    have hle1 : |buchstabSmooth k (Real.log x / Real.log t - 1)| * (Real.log t + 2) /
        (t ^ 2 * (Real.log t) ^ 3) ≤ 1 * (Real.log t + 2) / (t ^ 2 * (Real.log t) ^ 3) := by gcongr
    have hle2 : 1 * (Real.log t + 2) / (t ^ 2 * (Real.log t) ^ 3) ≤
        5 / (t ^ 2 * (Real.log t) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hlt5 : Real.log t + 2 ≤ 5 * Real.log t := by linarith
      have hmul := mul_le_mul_of_nonneg_right hlt5 (by positivity : 0 ≤ t ^ 2 * (Real.log t) ^ 2)
      linarith
    linarith
  have hsum : (2 * (k : ℝ) + 4) / (t ^ 2 * (Real.log t) ^ 2) +
      5 / (t ^ 2 * (Real.log t) ^ 2) = (2 * (k : ℝ) + 9) / (t ^ 2 * (Real.log t) ^ 2) := by ring
  linarith

set_option maxHeartbeats 800000 in
lemma abel_buchstab_prime_sum {Cθ : ℝ} (hCθ : 0 < Cθ)
    (hθ : ∀ t : ℝ, 2 ≤ t → |Chebyshev.theta t - t| ≤ Cθ * Real.sqrt t * (Real.log t) ^ 2)
    {k : ℕ} (hk : 1 ≤ k) {z x w : ℝ}
    (hz : 2 ≤ z) (hzw : z ≤ w) (hw : w = x ^ (1 / ((k : ℝ) + 1)))
    (hx_lo : z ^ (k + 1) < x) (hx_hi : x ≤ z ^ (k + 2)) :
    |(∑ p ∈ (Finset.Ioc ⌊z⌋₊ ⌊w⌋₊).filter Nat.Prime,
        buchstab (Real.log (x / (p : ℝ)) / Real.log (p : ℝ)) * ((x / (p : ℝ)) / Real.log (p : ℝ))) -
      (x / Real.log x) * ∫ s in ((k : ℝ) + 1)..(Real.log x / Real.log z), buchstab (s - 1)| ≤
      (64 * (k : ℝ) + 320) * Cθ * x / (Real.log z) ^ 2 := by
  have hlogz : (1 / 2 : ℝ) < Real.log z :=
    lt_of_lt_of_le log_two_gt_half (Real.log_le_log (by norm_num) hz)
  have hlogz0 : 0 < Real.log z := by linarith
  have hx0 : 0 < x := lt_trans (by positivity) hx_lo
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogx_pos : 0 < Real.log x := by
    have h := Real.log_lt_log (by positivity) hx_lo
    rw [Real.log_pow] at h; push_cast at h
    nlinarith
  have hlogx_hi : Real.log x ≤ ((k : ℝ) + 2) * Real.log z := by
    have h := Real.log_le_log hx0 hx_hi
    rw [Real.log_pow] at h; push_cast at h; exact h
  have hlogw : Real.log w = Real.log x / ((k : ℝ) + 1) := by
    rw [hw, Real.log_rpow hx0]; ring
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsw : Real.log x / Real.log w = (k : ℝ) + 1 := by
    rw [hlogw]; field_simp [hlogx_pos.ne', hk1_pos.ne']
  have hsz_hi : Real.log x / Real.log z ≤ (k : ℝ) + 2 := by
    rw [div_le_iff₀ hlogz0]; exact hlogx_hi
  let c : ℕ → ℝ := fun n => if n.Prime then Real.log (n : ℝ) else 0
  let φ : ℝ → ℝ := fun t => buchstabSmooth k (Real.log x / Real.log t - 1)
  let g : ℝ → ℝ := fun t => φ t / (t * (Real.log t) ^ 2)
  let g' : ℝ → ℝ := fun t =>
    buchstabSmoothDeriv k (Real.log x / Real.log t - 1) * (-Real.log x / (t * (Real.log t) ^ 2)) /
      (t * (Real.log t) ^ 2) -
    φ t * (Real.log t + 2) / (t ^ 2 * (Real.log t) ^ 3)
  have hst_range : ∀ t ∈ Set.Icc z w,
      (k : ℝ) ≤ Real.log x / Real.log t - 1 ∧ Real.log x / Real.log t - 1 ≤ (k : ℝ) + 1 := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlogt : 0 < Real.log t := lt_of_lt_of_le hlogz0 (Real.log_le_log (by linarith) ht.1)
    have hlogt_le : Real.log t ≤ Real.log w := Real.log_le_log ht0 ht.2
    have hlogz_le : Real.log z ≤ Real.log t := Real.log_le_log (by linarith) ht.1
    constructor
    · have h1 : (k : ℝ) + 1 ≤ Real.log x / Real.log t := by
        rw [← hsw]; exact div_le_div_of_nonneg_left hlogx_pos.le hlogt hlogt_le
      linarith
    · have h2 : Real.log x / Real.log t ≤ Real.log x / Real.log z :=
        div_le_div_of_nonneg_left hlogx_pos.le hlogz0 hlogz_le
      linarith
  have hderiv : ∀ t ∈ Set.Icc z w, HasDerivAt g (g' t) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlogt : 0 < Real.log t := lt_of_lt_of_le hlogz0 (Real.log_le_log (by linarith) ht.1)
    have hsr := hst_range t ht
    have hdInner : HasDerivAt (fun y : ℝ => Real.log x / Real.log y - 1)
        (-Real.log x / (t * (Real.log t) ^ 2)) t := by
      have h1 := ((Real.hasDerivAt_log ht0.ne').inv hlogt.ne').const_mul (Real.log x)
      have h2 := h1.sub_const 1
      convert h2 using 1
      · ext y; simp only [div_eq_mul_inv, Pi.inv_apply]
      · field_simp [ht0.ne', hlogt.ne']
    have hdPhi : HasDerivAt φ
        (buchstabSmoothDeriv k (Real.log x / Real.log t - 1) * (-Real.log x / (t * (Real.log t) ^ 2))) t := by
      have h := (buchstabSmooth_hasDerivAt hk hsr.1 hsr.2).comp t hdInner
      exact h
    have hdDen : HasDerivAt (fun y : ℝ => y * (Real.log y) ^ 2)
        ((Real.log t) ^ 2 + 2 * Real.log t) t := by
      have hsq : HasDerivAt (fun y : ℝ => (Real.log y) ^ 2) (2 * Real.log t * t⁻¹) t := by
        have h := (Real.hasDerivAt_log ht0.ne').pow 2
        convert h using 1
        ring
      have hm := (hasDerivAt_id' t).mul hsq
      convert hm using 1
      field_simp [ht0.ne']
    have hq := hdPhi.div hdDen (by positivity)
    convert hq using 1
    dsimp only [g']
    field_simp [ht0.ne', hlogt.ne']
  have hContG' : ContinuousOn g' (Set.Icc z w) := by
    have hContLog : ContinuousOn Real.log (Set.Icc z w) :=
      Real.continuousOn_log.mono (fun t ht => by change t ≠ 0; linarith [ht.1])
    have hContArg : ContinuousOn (fun t : ℝ => Real.log x / Real.log t - 1) (Set.Icc z w) := by
      refine ContinuousOn.sub ?_ continuousOn_const
      apply ContinuousOn.div continuousOn_const hContLog
      intro t ht; exact ne_of_gt (lt_of_lt_of_le hlogz0 (Real.log_le_log (by linarith) ht.1))
    have hContDerivComp : ContinuousOn
        (fun t : ℝ => buchstabSmoothDeriv k (Real.log x / Real.log t - 1)) (Set.Icc z w) :=
      (buchstabSmoothDeriv_continuousOn hk).comp hContArg (fun t ht => hst_range t ht)
    have hContPhi : ContinuousOn φ (Set.Icc z w) :=
      (buchstabSmooth_continuousOn_open hk).comp
        (ContinuousOn.div continuousOn_const hContLog
          (fun t ht => ne_of_gt (lt_of_lt_of_le hlogz0 (Real.log_le_log (by linarith) ht.1))))
        (fun t ht => by
          change (k : ℝ) + 1 / 2 < Real.log x / Real.log t
          linarith [(hst_range t ht).1])
    refine ContinuousOn.sub ?_ ?_
    · apply ContinuousOn.div
      · refine hContDerivComp.mul ?_
        apply ContinuousOn.div continuousOn_const (continuousOn_id.mul (hContLog.pow 2))
        intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hlogt : 0 < Real.log t := lt_of_lt_of_le hlogz0 (Real.log_le_log (by linarith) ht.1)
        exact mul_ne_zero ht0.ne' (pow_ne_zero 2 hlogt.ne')
      · exact continuousOn_id.mul (hContLog.pow 2)
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hlogt : 0 < Real.log t := lt_of_lt_of_le hlogz0 (Real.log_le_log (by linarith) ht.1)
        exact mul_ne_zero ht0.ne' (pow_ne_zero 2 hlogt.ne')
    · apply ContinuousOn.div
      · exact hContPhi.mul (hContLog.add continuousOn_const)
      · exact (continuousOn_id.pow 2).mul (hContLog.pow 3)
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hlogt : 0 < Real.log t := lt_of_lt_of_le hlogz0 (Real.log_le_log (by linarith) ht.1)
        exact mul_ne_zero (pow_ne_zero 2 ht0.ne') (pow_ne_zero 3 hlogt.ne')
  have hIntDeriv : IntegrableOn (deriv g) (Set.Icc z w) volume := by
    refine (hContG'.integrableOn_Icc).congr_fun (fun t ht => ?_) measurableSet_Icc
    exact ((hderiv t ht).deriv).symm
  have habel := sum_mul_eq_sub_sub_integral_mul c (by linarith : (0 : ℝ) ≤ z) hzw
    (fun t ht => (hderiv t ht).differentiableAt) hIntDeriv
  have hSumEq : (∑ p ∈ (Finset.Ioc ⌊z⌋₊ ⌊w⌋₊).filter Nat.Prime,
        buchstab (Real.log (x / (p : ℝ)) / Real.log (p : ℝ)) * ((x / (p : ℝ)) / Real.log (p : ℝ))) =
      x * ∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊w⌋₊, g (n : ℝ) * c n := by
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hpr : p.Prime
    · have hp_mem : (p : ℝ) ∈ Set.Icc z w := by
        have hmem := Finset.mem_Ioc.mp hp
        have hlt : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z
        have h1 : (⌊z⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hmem.1
        have h2 : (p : ℝ) ≤ w := le_trans (by exact_mod_cast hmem.2) (Nat.floor_le (by linarith))
        exact ⟨by linarith, h2⟩
      have hp0 : (0 : ℝ) < (p : ℝ) := by linarith [hp_mem.1]
      have hlogp : 0 < Real.log (p : ℝ) :=
        lt_of_lt_of_le hlogz0 (Real.log_le_log (by linarith) hp_mem.1)
      have hsr := hst_range (p : ℝ) hp_mem
      have hlogdiv : Real.log (x / (p : ℝ)) / Real.log (p : ℝ) = Real.log x / Real.log (p : ℝ) - 1 := by
        rw [Real.log_div hx0.ne' hp0.ne']
        field_simp [hlogp.ne']
      simp only [c, g, φ, hpr, ↓reduceIte]
      rw [hlogdiv, buchstabSmooth_eq hk hsr.1 hsr.2]
      field_simp [hp0.ne', hlogp.ne']
    · simp only [c, hpr, ↓reduceIte, mul_zero]
  have hIBP_main : g w * w - g z * z - ∫ t in Set.Ioc z w, deriv g t * t =
      ∫ t in z..w, g t := by
    rw [← intervalIntegral.integral_of_le hzw]
    have hContG : ContinuousOn g (Set.Icc z w) :=
      fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    have hdProd : ∀ t ∈ Set.uIcc z w,
        HasDerivAt (fun y : ℝ => g y * y) (deriv g t * t + g t) t := by
      intro t ht
      rw [Set.uIcc_of_le hzw] at ht
      have hdg := hderiv t ht
      rw [← hdg.deriv] at hdg
      convert hdg.mul (hasDerivAt_id' t) using 1
      ring
    have hInt1 : IntervalIntegrable (fun t : ℝ => deriv g t * t) volume z w := by
      have hCont1 : ContinuousOn (fun t : ℝ => g' t * t) (Set.Icc z w) := hContG'.mul continuousOn_id
      have hInt' := hCont1.intervalIntegrable_of_Icc (μ := volume) hzw
      refine hInt'.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le hzw] at ht
      rw [(hderiv t ⟨le_of_lt ht.1, ht.2⟩).deriv]
    have hInt2 : IntervalIntegrable g volume z w := hContG.intervalIntegrable_of_Icc (μ := volume) hzw
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdProd (hInt1.add hInt2)
    rw [intervalIntegral.integral_add hInt1 hInt2] at hftc
    linarith
  have hCOV : ∫ t in z..w, g t =
      (1 / Real.log x) * ∫ s in ((k : ℝ) + 1)..(Real.log x / Real.log z), buchstab (s - 1) :=
    buchstab_change_of_vars hk hz hzw hw hx_lo hx_hi
  let E : ℝ → ℝ := fun t => Chebyshev.theta t - t
  have hg'_pt : ∀ t ∈ Set.Ioc z w, |deriv g t| ≤ (2 * (k : ℝ) + 9) / (t ^ 2 * (Real.log t) ^ 2) := by
    intro t ht
    have htIcc : t ∈ Set.Icc z w := ⟨le_of_lt ht.1, ht.2⟩
    have hsr := hst_range t htIcc
    rw [(hderiv t htIcc).deriv]
    have hlogx_le_t : Real.log x ≤ ((k : ℝ) + 2) * Real.log t := by
      have := Real.log_le_log (by linarith) (le_of_lt ht.1)
      nlinarith
    exact buchstab_g_deriv_bound hk (by linarith [ht.1]) hlogx_pos hlogx_le_t hsr.1 hsr.2
  have hInt_t : IntegrableOn (fun t : ℝ => deriv g t * t) (Set.Ioc z w) volume := by
    have hCont1 : ContinuousOn (fun t : ℝ => g' t * t) (Set.Icc z w) := hContG'.mul continuousOn_id
    refine (hCont1.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun (fun t ht => ?_)
      measurableSet_Ioc
    dsimp only
    rw [(hderiv t ⟨le_of_lt ht.1, ht.2⟩).deriv]
  have hInt_th : IntegrableOn (fun t : ℝ => deriv g t * Chebyshev.theta t) (Set.Ioc z w) volume := by
    have h1 : AEStronglyMeasurable (deriv g) (volume.restrict (Set.Ioc z w)) :=
      (hIntDeriv.mono_set Set.Ioc_subset_Icc_self).aestronglyMeasurable
    have h2 : AEStronglyMeasurable Chebyshev.theta (volume.restrict (Set.Ioc z w)) :=
      Chebyshev.theta_mono.measurable.aestronglyMeasurable
    refine Integrable.mono' (integrableOn_const (C := (2 * (k : ℝ) + 9) * (2 * w) / (z ^ 2 * (Real.log z) ^ 2))
      (hs := measure_Ioc_lt_top.ne)) (h1.mul h2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_mul]
    have hth_le : |Chebyshev.theta t| ≤ 2 * w := by
      rw [abs_of_nonneg (Chebyshev.theta_nonneg t)]
      have hlog4 := log_four_le_two
      have ht0 : 0 ≤ t := by linarith [ht.1]
      have hth1 := Chebyshev.theta_le_log4_mul_x ht0
      nlinarith [ht.2]
    have hden : z ^ 2 * (Real.log z) ^ 2 ≤ t ^ 2 * (Real.log t) ^ 2 := by
      have h1' : z ^ 2 ≤ t ^ 2 := by nlinarith [ht.1]
      have h2' : (Real.log z) ^ 2 ≤ (Real.log t) ^ 2 := by
        have := Real.log_le_log (by linarith) (le_of_lt ht.1)
        nlinarith
      exact mul_le_mul h1' h2' (sq_nonneg _) (sq_nonneg _)
    have hg'_const : |deriv g t| ≤ (2 * (k : ℝ) + 9) / (z ^ 2 * (Real.log z) ^ 2) :=
      le_trans (hg'_pt t ht) (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    calc |deriv g t| * |Chebyshev.theta t|
        ≤ ((2 * (k : ℝ) + 9) / (z ^ 2 * (Real.log z) ^ 2)) * (2 * w) :=
          mul_le_mul hg'_const hth_le (abs_nonneg _) (by positivity)
      _ = (2 * (k : ℝ) + 9) * (2 * w) / (z ^ 2 * (Real.log z) ^ 2) := by ring
  have hIntE : IntegrableOn (fun t : ℝ => deriv g t * E t) (Set.Ioc z w) volume := by
    refine IntegrableOn.congr_fun (hInt_th.sub hInt_t) (fun t _ => ?_) measurableSet_Ioc
    dsimp only [Pi.sub_apply, E]; ring
  have hDiffSum : (∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊w⌋₊, g (n : ℝ) * c n) - ∫ t in z..w, g t =
      g w * E w - g z * E z - ∫ t in Set.Ioc z w, deriv g t * E t := by
    have hIntSplit : ∫ t in Set.Ioc z w, deriv g t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
        (∫ t in Set.Ioc z w, deriv g t * t) + ∫ t in Set.Ioc z w, deriv g t * E t := by
      rw [← integral_add hInt_t hIntE]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t _
      dsimp only
      rw [theta_sum_Icc_zero t]
      dsimp only [E]; ring
    rw [theta_sum_Icc_zero w, theta_sum_Icc_zero z, hIntSplit] at habel
    dsimp only [E]
    linarith
  have hBound_pt : ∀ t ∈ Set.Icc z w, |g t * E t| ≤ Cθ / Real.sqrt z := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlogt : 0 < Real.log t := lt_of_lt_of_le hlogz0 (Real.log_le_log (by linarith) ht.1)
    have hsr := hst_range t ht
    have hphi : |φ t| ≤ 1 := by
      dsimp only [φ]
      rw [buchstabSmooth_eq hk hsr.1 hsr.2]
      have hb := buchstab_mem_Icc (by linarith : 1 ≤ Real.log x / Real.log t - 1)
      rw [abs_of_nonneg (by linarith [hb.1])]; exact hb.2
    have hEt : |E t| ≤ Cθ * Real.sqrt t * (Real.log t) ^ 2 := hθ t (by linarith [ht.1])
    dsimp only [g]
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < t * (Real.log t) ^ 2)]
    have h1 : |φ t| / (t * (Real.log t) ^ 2) * |E t| ≤
        1 / (t * (Real.log t) ^ 2) * (Cθ * Real.sqrt t * (Real.log t) ^ 2) :=
      mul_le_mul (div_le_div_of_nonneg_right hphi (by positivity)) hEt (abs_nonneg _) (by positivity)
    have hsqt : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
    have hsqt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hrew : 1 / (t * (Real.log t) ^ 2) * (Cθ * Real.sqrt t * (Real.log t) ^ 2) =
        Cθ / Real.sqrt t := by
      field_simp [ht0.ne', hlogt.ne', hsqt_pos.ne']
      exact Real.sq_sqrt ht0.le
    have hmono : Cθ / Real.sqrt t ≤ Cθ / Real.sqrt z :=
      div_le_div_of_nonneg_left hCθ.le (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt ht.1)
    linarith
  have hBound_int : |∫ t in Set.Ioc z w, deriv g t * E t| ≤
      2 * (2 * (k : ℝ) + 9) * Cθ / Real.sqrt z := by
    have hnorm : ‖∫ t in Set.Ioc z w, deriv g t * E t‖ ≤
        ∫ t in Set.Ioc z w, ‖deriv g t * E t‖ := norm_integral_le_integral_norm _
    rw [Real.norm_eq_abs] at hnorm
    have hDomCont : ContinuousOn (fun t : ℝ => (2 * (k : ℝ) + 9) * Cθ * t ^ (-(3 / 2 : ℝ))) (Set.Icc z w) := by
      apply ContinuousOn.mul continuousOn_const
      exact ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (by linarith [ht.1]))
    have hDom : IntegrableOn (fun t : ℝ => (2 * (k : ℝ) + 9) * Cθ * t ^ (-(3 / 2 : ℝ)))
        (Set.Ioc z w) volume :=
      hDomCont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hle : ∫ t in Set.Ioc z w, ‖deriv g t * E t‖ ≤
        ∫ t in Set.Ioc z w, (2 * (k : ℝ) + 9) * Cθ * t ^ (-(3 / 2 : ℝ)) := by
      apply setIntegral_mono_on hIntE.norm hDom measurableSet_Ioc
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hlogt : 0 < Real.log t := lt_of_lt_of_le hlogz0 (Real.log_le_log (by linarith) (le_of_lt ht.1))
      rw [Real.norm_eq_abs, abs_mul]
      have hprod := mul_le_mul (hg'_pt t ht) (hθ t (by linarith [ht.1])) (abs_nonneg _) (by positivity)
      have hpow_eq : (2 * (k : ℝ) + 9) / (t ^ 2 * (Real.log t) ^ 2) * (Cθ * Real.sqrt t * (Real.log t) ^ 2) =
          (2 * (k : ℝ) + 9) * Cθ * t ^ (-(3 / 2 : ℝ)) := by
        have htrpow : Real.sqrt t / t ^ 2 = t ^ (-(3 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, show t ^ 2 = t ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub ht0]
          congr 1; norm_num
        calc (2 * (k : ℝ) + 9) / (t ^ 2 * (Real.log t) ^ 2) * (Cθ * Real.sqrt t * (Real.log t) ^ 2)
            = (2 * (k : ℝ) + 9) * Cθ * (Real.sqrt t / t ^ 2) := by field_simp [ht0.ne', hlogt.ne']
          _ = (2 * (k : ℝ) + 9) * Cθ * t ^ (-(3 / 2 : ℝ)) := by rw [htrpow]
      linarith
    have heval : ∫ t in Set.Ioc z w, (2 * (k : ℝ) + 9) * Cθ * t ^ (-(3 / 2 : ℝ)) =
        2 * (2 * (k : ℝ) + 9) * Cθ * (1 / Real.sqrt z - 1 / Real.sqrt w) := by
      rw [← intervalIntegral.integral_of_le hzw, intervalIntegral.integral_const_mul]
      have hd : ∀ t ∈ Set.uIcc z w,
          HasDerivAt (fun y : ℝ => -2 * y ^ (-(1 / 2 : ℝ))) (t ^ (-(3 / 2 : ℝ))) t := by
        intro t ht
        rw [Set.uIcc_of_le hzw] at ht
        have ht0 : 0 < t := by linarith [ht.1]
        have h1 := (Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := -(1 / 2 : ℝ))).const_mul (-2 : ℝ)
        convert h1 using 1
        norm_num; ring
      have hContRpow : ContinuousOn (fun t : ℝ => t ^ (-(3 / 2 : ℝ))) (Set.Icc z w) :=
        ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (by linarith [ht.1]))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hContRpow.intervalIntegrable_of_Icc (μ := volume) hzw)
      rw [hftc]
      have hsqz : z ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt z := by
        rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, one_div]
      have hsqw : w ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt w := by
        rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, one_div]
      rw [hsqz, hsqw]; ring
    have hposw : 0 ≤ 2 * (2 * (k : ℝ) + 9) * Cθ * (1 / Real.sqrt w) := by positivity
    have halg : 2 * (2 * (k : ℝ) + 9) * Cθ * (1 / Real.sqrt z - 1 / Real.sqrt w) =
        2 * (2 * (k : ℝ) + 9) * Cθ / Real.sqrt z - 2 * (2 * (k : ℝ) + 9) * Cθ * (1 / Real.sqrt w) := by ring
    linarith
  have hDiffAbs : |(∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊w⌋₊, g (n : ℝ) * c n) - ∫ t in z..w, g t| ≤
      (4 * (k : ℝ) + 20) * Cθ / Real.sqrt z := by
    rw [hDiffSum]
    have h1 := hBound_pt w ⟨hzw, le_rfl⟩
    have h2 := hBound_pt z ⟨le_rfl, hzw⟩
    have htri : |g w * E w - g z * E z - ∫ t in Set.Ioc z w, deriv g t * E t| ≤
        |g w * E w| + |g z * E z| + |∫ t in Set.Ioc z w, deriv g t * E t| := by
      calc |g w * E w - g z * E z - ∫ t in Set.Ioc z w, deriv g t * E t|
          ≤ |g w * E w - g z * E z| + |∫ t in Set.Ioc z w, deriv g t * E t| := abs_sub _ _
        _ ≤ |g w * E w| + |g z * E z| + |∫ t in Set.Ioc z w, deriv g t * E t| := by
            linarith [abs_sub (g w * E w) (g z * E z)]
    have hsum : Cθ / Real.sqrt z + Cθ / Real.sqrt z + 2 * (2 * (k : ℝ) + 9) * Cθ / Real.sqrt z =
        (4 * (k : ℝ) + 20) * Cθ / Real.sqrt z := by ring
    linarith
  have hinv_sqrt : 1 / Real.sqrt z ≤ 16 / (Real.log z) ^ 2 := by
    have hsq := log_sq_le_sixteen_sqrt (by linarith : 1 ≤ z)
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) (by positivity)]
    linarith
  have hMain : x * |(∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊w⌋₊, g (n : ℝ) * c n) - ∫ t in z..w, g t| ≤
      (64 * (k : ℝ) + 320) * Cθ * x / (Real.log z) ^ 2 := by
    calc x * |(∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊w⌋₊, g (n : ℝ) * c n) - ∫ t in z..w, g t|
        ≤ x * ((4 * (k : ℝ) + 20) * Cθ / Real.sqrt z) :=
          mul_le_mul_of_nonneg_left hDiffAbs hx0.le
      _ = x * ((4 * (k : ℝ) + 20) * Cθ) * (1 / Real.sqrt z) := by ring
      _ ≤ x * ((4 * (k : ℝ) + 20) * Cθ) * (16 / (Real.log z) ^ 2) :=
          mul_le_mul_of_nonneg_left hinv_sqrt (by positivity)
      _ = (64 * (k : ℝ) + 320) * Cθ * x / (Real.log z) ^ 2 := by ring
  rw [hSumEq, show (x / Real.log x) * ∫ s in ((k : ℝ) + 1)..(Real.log x / Real.log z), buchstab (s - 1) =
      x * ((1 / Real.log x) * ∫ s in ((k : ℝ) + 1)..(Real.log x / Real.log z), buchstab (s - 1)) by ring,
    ← hCOV, ← mul_sub, abs_mul, abs_of_pos hx0]
  exact hMain

/-! ### Buchstab Identity and Rough-Number Asymptotics -/

lemma roughCount_base_eq {z x : ℝ} (hz : 2 ≤ z) (hzx : z ≤ x) (hx2 : x ≤ z ^ 2) :
    (roughCount x z : ℝ) = 1 + (primeCount x : ℝ) - (primeCount z : ℝ) := by
  have hS_eq : (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter
      (fun n : ℕ => ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z → ¬ p ∣ n) =
      insert (1 : ℕ) ((Finset.Ioc ⌊z⌋₊ ⌊x⌋₊).filter Nat.Prime) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hn1, hnx⟩, hrough⟩
      by_cases h1 : n = 1
      · exact Or.inl h1
      · right
        have hmp : n.minFac.Prime := Nat.minFac_prime h1
        have hgt : z < (n.minFac : ℝ) := by
          by_contra hle
          exact hrough n.minFac hmp (le_of_not_gt hle) (Nat.minFac_dvd n)
        have hnp : n.Prime := by
          by_contra hnotp
          have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnotp
          have hsq1 : ((n.minFac : ℝ) ^ 2) ≤ (n : ℝ) := by exact_mod_cast hsq
          have hsq2 : (n : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hnx
          have hsq3 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
          have hsqR : (n.minFac : ℝ) ^ 2 ≤ x := by linarith
          have hgt2 : z ^ 2 < (n.minFac : ℝ) ^ 2 := by nlinarith
          linarith
        have hnz : ⌊z⌋₊ < n := by
          have hle : (n.minFac : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.minFac_le (by omega)
          have hzn : z < (n : ℝ) := lt_of_lt_of_le hgt hle
          by_contra hle'
          have h1' : (n : ℝ) ≤ (⌊z⌋₊ : ℝ) := by exact_mod_cast (by omega : n ≤ ⌊z⌋₊)
          linarith [Nat.floor_le (by linarith : 0 ≤ z)]
        exact ⟨⟨hnz, hnx⟩, hnp⟩
    · rintro (rfl | ⟨⟨hnz, hnx⟩, hp⟩)
      · refine ⟨⟨le_rfl, Nat.le_floor (by norm_num; linarith)⟩, ?_⟩
        intro p hp _ hdvd
        exact hp.not_dvd_one hdvd
      · refine ⟨⟨hp.one_le, hnx⟩, ?_⟩
        intro q hq hqz hdvd
        have hEq : q = n := (Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd
        subst hEq
        have hlt : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z
        have hge : (⌊z⌋₊ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hnz
        linarith
  have h1notMem : (1 : ℕ) ∉ (Finset.Ioc ⌊z⌋₊ ⌊x⌋₊).filter Nat.Prime := by
    simp [Nat.not_prime_one]
  have hpart : ((Finset.Icc (1 : ℕ) ⌊x⌋₊).filter Nat.Prime) =
      ((Finset.Icc (1 : ℕ) ⌊z⌋₊).filter Nat.Prime) ∪
      ((Finset.Ioc ⌊z⌋₊ ⌊x⌋₊).filter Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hle : p ≤ ⌊z⌋₊
      · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨_, h2⟩, hp⟩)
      · exact ⟨⟨h1, le_trans h2 (Nat.floor_mono hzx)⟩, hp⟩
      · exact ⟨⟨hp.one_le, h2⟩, hp⟩
  have hdisj : Disjoint ((Finset.Icc (1 : ℕ) ⌊z⌋₊).filter Nat.Prime)
      ((Finset.Ioc ⌊z⌋₊ ⌊x⌋₊).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2
    omega
  have hcard1 : roughCount x z = 1 + ((Finset.Ioc ⌊z⌋₊ ⌊x⌋₊).filter Nat.Prime).card := by
    unfold roughCount
    rw [hS_eq, Finset.card_insert_of_notMem h1notMem, add_comm]
  have hcard2 : primeCount x = primeCount z + ((Finset.Ioc ⌊z⌋₊ ⌊x⌋₊).filter Nat.Prime).card := by
    unfold primeCount
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  have h1R : (roughCount x z : ℝ) = 1 + (((Finset.Ioc ⌊z⌋₊ ⌊x⌋₊).filter Nat.Prime).card : ℝ) := by
    exact_mod_cast hcard1
  have h2R : (primeCount x : ℝ) = (primeCount z : ℝ) +
      (((Finset.Ioc ⌊z⌋₊ ⌊x⌋₊).filter Nat.Prime).card : ℝ) := by
    exact_mod_cast hcard2
  linarith

lemma roughCount_buchstab_identity {x z w : ℝ} (hx : 0 ≤ x) (hz : 1 ≤ z) (hzw : z ≤ w) :
    roughCount x z = roughCount x w +
      ∑ p ∈ (Finset.Ioc ⌊z⌋₊ ⌊w⌋₊).filter Nat.Prime,
        roughCountStrict (x / (p : ℝ)) (p : ℝ) := by
  let Sz := (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n : ℕ => ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z → ¬ p ∣ n)
  let Sw := (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n : ℕ => ∀ p : ℕ, p.Prime → (p : ℝ) ≤ w → ¬ p ∣ n)
  let Pset := (Finset.Ioc ⌊z⌋₊ ⌊w⌋₊).filter Nat.Prime
  let F : ℕ → Finset ℕ := fun p =>
    ((Finset.Icc (1 : ℕ) ⌊x / (p : ℝ)⌋₊).filter
      (fun m : ℕ => ∀ q : ℕ, q.Prime → (q : ℝ) < (p : ℝ) → ¬ q ∣ m)).image (fun m => p * m)
  have hSw_sub : Sw ⊆ Sz := by
    intro n hn
    simp only [Sz, Sw, Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, fun p hp hpz => hn.2 p hp (hpz.trans hzw)⟩
  have hdiff_eq : Sz \ Sw = Pset.biUnion F := by
    ext n
    simp only [Finset.mem_sdiff, Sz, Sw, Pset, F, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨hn1, hnx⟩, hrz⟩, hnotw⟩
      have hEx : ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ w ∧ q ∣ n := by
        by_contra hall
        push Not at hall
        exact hnotw ⟨⟨hn1, hnx⟩, hall⟩
      obtain ⟨q, hq, hqw, hqn⟩ := hEx
      have hn_ne1 : n ≠ 1 := by
        rintro rfl; exact hq.not_dvd_one hqn
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn_ne1
      have hpn : p ∣ n := Nat.minFac_dvd n
      have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqn
      have hpw : (p : ℝ) ≤ w := le_trans (by exact_mod_cast hp_le_q) hqw
      have hzp : z < (p : ℝ) := by
        by_contra hle
        exact hrz p hp (le_of_not_gt hle) hpn
      have hpz_nat : ⌊z⌋₊ < p := by
        by_contra hle
        have h1' : (p : ℝ) ≤ (⌊z⌋₊ : ℝ) := by exact_mod_cast (by omega : p ≤ ⌊z⌋₊)
        linarith [Nat.floor_le (by linarith : 0 ≤ z)]
      refine ⟨p, ⟨⟨hpz_nat, Nat.le_floor hpw⟩, hp⟩, n / p, ⟨⟨?_, ?_⟩, ?_⟩, Nat.mul_div_cancel' hpn⟩
      · exact Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
      · apply Nat.le_floor
        have hmul : (p : ℝ) * ((n / p : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' hpn
        have hnR : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hnx) (Nat.floor_le hx)
        rw [le_div_iff₀ (by exact_mod_cast hp.pos : (0 : ℝ) < (p : ℝ))]
        linarith
      · intro r hr hrp hrdvd
        have hrn : r ∣ n := dvd_trans hrdvd (Nat.div_dvd_of_dvd hpn)
        have hle : p ≤ r := Nat.minFac_le_of_dvd hr.two_le hrn
        have hleR : (p : ℝ) ≤ (r : ℝ) := by exact_mod_cast hle
        linarith
    · rintro ⟨p, ⟨⟨hpz_nat, hpw⟩, hp⟩, m, ⟨⟨hm1, hmx⟩, hrm⟩, rfl⟩
      have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hpwR : (p : ℝ) ≤ w := le_trans (by exact_mod_cast hpw) (Nat.floor_le (by linarith))
      have hzp : z < (p : ℝ) := by
        have hlt := Nat.lt_floor_add_one z
        have hge : (⌊z⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hpz_nat
        linarith
      have hmR : (m : ℝ) ≤ x / (p : ℝ) := le_trans (by exact_mod_cast hmx) (Nat.floor_le (by positivity))
      have hpmx : ((p * m : ℕ) : ℝ) ≤ x := by
        push_cast
        have := (le_div_iff₀ hpR).mp hmR
        linarith
      refine ⟨⟨⟨Nat.mul_pos hp.pos hm1, Nat.le_floor hpmx⟩, ?_⟩, ?_⟩
      · intro r hr hrz hrdvd
        rcases hr.dvd_mul.mp hrdvd with hrp | hrm'
        · have hEq : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
          subst hEq; linarith
        · exact hrm r hr (lt_of_le_of_lt hrz hzp) hrm'
      · intro hbad
        exact hbad.2 p hp hpwR (dvd_mul_right p m)
  have hdisj : Set.PairwiseDisjoint (↑Pset : Set ℕ) F := by
    intro p1 hp1 p2 hp2 hne
    change Disjoint (F p1) (F p2)
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Pset, Finset.mem_coe, Finset.mem_filter] at hp1 hp2
    simp only [F, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hn1 hn2
    obtain ⟨m1, ⟨⟨_, _⟩, hrm1⟩, rfl⟩ := hn1
    obtain ⟨m2, ⟨⟨_, _⟩, hrm2⟩, heq⟩ := hn2
    have hmin : ∀ (p m : ℕ), p.Prime → (∀ q : ℕ, q.Prime → (q : ℝ) < (p : ℝ) → ¬ q ∣ m) →
        (p * m).minFac = p := by
      intro p m hp hrm
      have h1 : p * m ≠ 1 := by
        intro h; exact hp.ne_one (Nat.eq_one_of_mul_eq_one_right h)
      apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p m))
      by_contra hlt
      have hmp := Nat.minFac_prime h1
      have hmdvd := Nat.minFac_dvd (p * m)
      rcases hmp.dvd_mul.mp hmdvd with h1' | h2'
      · have := (Nat.prime_dvd_prime_iff_eq hmp hp).mp h1'; omega
      · exact hrm (p * m).minFac hmp (by exact_mod_cast (by omega : (p * m).minFac < p)) h2'
    have hmin1 := hmin p1 m1 hp1.2 hrm1
    have hmin2 := hmin p2 m2 hp2.2 hrm2
    rw [heq] at hmin2
    exact hne (hmin1.symm.trans hmin2)
  have hcard_F : ∀ p ∈ Pset, (F p).card = roughCountStrict (x / (p : ℝ)) (p : ℝ) := by
    intro p hp
    simp only [Pset, Finset.mem_filter] at hp
    dsimp only [F, roughCountStrict]
    exact Finset.card_image_of_injective _ (mul_right_injective₀ hp.2.ne_zero)
  change Sz.card = Sw.card + ∑ p ∈ Pset, roughCountStrict (x / (p : ℝ)) (p : ℝ)
  have hadd : Sz.card = Sw.card + (Sz \ Sw).card := by
    have := Finset.card_sdiff_add_card_eq_card hSw_sub
    omega
  rw [hadd, hdiff_eq, Finset.card_biUnion hdisj]
  congr 1
  exact Finset.sum_congr rfl hcard_F

lemma roughCountStrict_sub_roughCount_le {y : ℝ} (hy : 0 ≤ y) {p : ℕ} (hp : 1 ≤ p) :
    0 ≤ (roughCountStrict y (p : ℝ) : ℝ) - (roughCount y (p : ℝ) : ℝ) ∧
    (roughCountStrict y (p : ℝ) : ℝ) - (roughCount y (p : ℝ) : ℝ) ≤ y / (p : ℝ) := by
  let S1 := (Finset.Icc (1 : ℕ) ⌊y⌋₊).filter (fun n : ℕ => ∀ q : ℕ, q.Prime → (q : ℝ) ≤ (p : ℝ) → ¬ q ∣ n)
  let S2 := (Finset.Icc (1 : ℕ) ⌊y⌋₊).filter (fun n : ℕ => ∀ q : ℕ, q.Prime → (q : ℝ) < (p : ℝ) → ¬ q ∣ n)
  have hsub : S1 ⊆ S2 := by
    intro n hn
    simp only [S1, S2, Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, fun q hq hqp => hn.2 q hq (le_of_lt hqp)⟩
  have hdiff_sub : S2 \ S1 ⊆ (Finset.Icc (1 : ℕ) ⌊y / (p : ℝ)⌋₊).image (fun k => p * k) := by
    intro n hn
    simp only [Finset.mem_sdiff, S1, S2, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image] at hn ⊢
    obtain ⟨⟨⟨hn1, hny⟩, hlt⟩, hnotle⟩ := hn
    have hEx : ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ (p : ℝ) ∧ q ∣ n := by
      by_contra hall
      push Not at hall
      exact hnotle ⟨⟨hn1, hny⟩, hall⟩
    obtain ⟨q, hq, hqp, hqn⟩ := hEx
    have hqp_eq : q = p := by
      by_contra hne
      have hlt' : (q : ℝ) < (p : ℝ) := lt_of_le_of_ne hqp (by exact_mod_cast hne)
      exact hlt q hq hlt' hqn
    subst hqp_eq
    refine ⟨n / q, ⟨?_, ?_⟩, Nat.mul_div_cancel' hqn⟩
    · exact Nat.div_pos (Nat.le_of_dvd (by omega) hqn) hq.pos
    · apply Nat.le_floor
      have hmul : (q : ℝ) * ((n / q : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hqn
      have hnR : (n : ℝ) ≤ y := le_trans (by exact_mod_cast hny) (Nat.floor_le hy)
      rw [le_div_iff₀ (by exact_mod_cast hq.pos : (0 : ℝ) < (q : ℝ))]
      linarith
  have hdiff_card : (S2 \ S1).card ≤ ⌊y / (p : ℝ)⌋₊ := by
    calc (S2 \ S1).card
        ≤ ((Finset.Icc (1 : ℕ) ⌊y / (p : ℝ)⌋₊).image (fun k => p * k)).card := Finset.card_le_card hdiff_sub
      _ ≤ (Finset.Icc (1 : ℕ) ⌊y / (p : ℝ)⌋₊).card := Finset.card_image_le
      _ = ⌊y / (p : ℝ)⌋₊ := by rw [Nat.card_Icc]; omega
  have hdiff_eq : (roughCountStrict y (p : ℝ) : ℝ) - (roughCount y (p : ℝ) : ℝ) = ((S2 \ S1).card : ℝ) := by
    change (S2.card : ℝ) - (S1.card : ℝ) = ((S2 \ S1).card : ℝ)
    have h := Finset.card_sdiff_add_card_eq_card hsub
    have hR : ((S2 \ S1).card : ℝ) + (S1.card : ℝ) = (S2.card : ℝ) := by exact_mod_cast h
    linarith
  rw [hdiff_eq]
  refine ⟨Nat.cast_nonneg _, ?_⟩
  have h1 : ((S2 \ S1).card : ℝ) ≤ (⌊y / (p : ℝ)⌋₊ : ℝ) := by exact_mod_cast hdiff_card
  exact le_trans h1 (Nat.floor_le (div_nonneg hy (by positivity)))

/-! ### Main Rough-Number Asymptotic Theorem under RH -/

set_option maxHeartbeats 800000 in
theorem roughCount_asymp_of_RH
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    ∀ k : ℕ, 1 ≤ k →
      ∃ C : ℝ, 0 < C ∧ ∀ z x : ℝ, 2 ≤ z → z ≤ x → x ≤ z ^ (k + 1) →
        |(roughCount x z : ℝ) - buchstab (Real.log x / Real.log z) * (x / Real.log z)| ≤
          C * (x / (Real.log z) ^ 2 + z / Real.log z) := by
  obtain ⟨Cθ, hCθ, hθ⟩ := theta_asymp_of_RH hRH
  obtain ⟨Cπ, hCπ, hπ⟩ := pi_asymp_of_RH hRH
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨Cπ + 1002, by linarith, fun z x hz hzx hx2 => ?_⟩
      have hlogz : (1 / 2 : ℝ) < Real.log z :=
        lt_of_lt_of_le log_two_gt_half (Real.log_le_log (by norm_num) hz)
      have hlogz0 : 0 < Real.log z := by linarith
      have hlogx : Real.log z ≤ Real.log x := Real.log_le_log (by linarith) hzx
      have hu1 : 1 ≤ Real.log x / Real.log z := (one_le_div hlogz0).mpr hlogx
      have hu2 : Real.log x / Real.log z ≤ 2 := by
        rw [div_le_iff₀ hlogz0]
        have h := Real.log_le_log (by linarith) hx2
        rw [Real.log_pow] at h; push_cast at h; exact h
      have hbuch : buchstab (Real.log x / Real.log z) * (x / Real.log z) = x / Real.log x := by
        rw [buchstab_eq_inv hu1 hu2]
        field_simp [hlogz0.ne', (lt_of_lt_of_le hlogz0 hlogx).ne']
      rw [hbuch, roughCount_base_eq hz hzx hx2]
      have hrew : (1 + (primeCount x : ℝ) - (primeCount z : ℝ)) - x / Real.log x =
          ((primeCount x : ℝ) - x / Real.log x) + 1 - (primeCount z : ℝ) := by ring
      rw [hrew]
      have h1 := hπ x (by linarith)
      have h1' : |(primeCount x : ℝ) - x / Real.log x| ≤ Cπ * x / (Real.log z) ^ 2 := by
        have hsq : (Real.log z) ^ 2 ≤ (Real.log x) ^ 2 := by nlinarith
        exact le_trans h1 (div_le_div_of_nonneg_left (mul_nonneg hCπ.le (by linarith)) (by positivity) hsq)
      have h2 : (primeCount z : ℝ) ≤ 1000 * z / Real.log z := primeCount_le_mul_div_log hz
      have h3 : (1 : ℝ) ≤ z / Real.log z := by
        rw [one_le_div hlogz0]
        exact le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
      have htri : |((primeCount x : ℝ) - x / Real.log x) + 1 - (primeCount z : ℝ)| ≤
          |(primeCount x : ℝ) - x / Real.log x| + 1 + (primeCount z : ℝ) := by
        calc |((primeCount x : ℝ) - x / Real.log x) + 1 - (primeCount z : ℝ)|
            ≤ |((primeCount x : ℝ) - x / Real.log x) + 1| + |(primeCount z : ℝ)| := abs_sub _ _
          _ ≤ |(primeCount x : ℝ) - x / Real.log x| + |1| + |(primeCount z : ℝ)| := by
              linarith [abs_add_le ((primeCount x : ℝ) - x / Real.log x) 1]
          _ = |(primeCount x : ℝ) - x / Real.log x| + 1 + (primeCount z : ℝ) := by
              rw [abs_one]; congr 1; exact abs_of_nonneg (Nat.cast_nonneg _)
      have hpos1 : 0 ≤ x / (Real.log z) ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
      have hpos2 : 0 ≤ z / Real.log z := by positivity
      have h1'' : Cπ * x / (Real.log z) ^ 2 = Cπ * (x / (Real.log z) ^ 2) := by ring
      have h2'' : 1000 * z / Real.log z = 1000 * (z / Real.log z) := by ring
      nlinarith
    | succ m =>
      let k' : ℕ := m + 1
      have hk' : 1 ≤ k' := by omega
      obtain ⟨Ck, hCk, hIH⟩ := ih hk'
      let Cnext := 1026 * Ck + (64 * (k' : ℝ) + 320) * Cθ + 8
      refine ⟨Cnext, by positivity, fun z x hz hzx hx_hi => ?_⟩
      by_cases hle : x ≤ z ^ (k' + 1)
      · have hprev := hIH z x hz hzx hle
        have hCge : Ck ≤ Cnext := by
          dsimp only [Cnext]
          have h0 : 0 ≤ (64 * (k' : ℝ) + 320) * Cθ := by positivity
          linarith
        have hpos : 0 ≤ x / (Real.log z) ^ 2 + z / Real.log z := by
          exact add_nonneg (div_nonneg (by linarith) (sq_nonneg _))
            (div_nonneg (by linarith) (Real.log_pos (by linarith)).le)
        exact le_trans hprev (mul_le_mul_of_nonneg_right hCge hpos)
      · have hx_lo : z ^ (k' + 1) < x := lt_of_not_ge hle
        have hx0 : 0 < x := lt_trans (by positivity) hx_lo
        have hlogz : (1 / 2 : ℝ) < Real.log z :=
          lt_of_lt_of_le log_two_gt_half (Real.log_le_log (by norm_num) hz)
        have hlogz0 : 0 < Real.log z := by linarith
        set w := x ^ (1 / ((k' : ℝ) + 1))
        have hw_pos : 0 < w := Real.rpow_pos_of_pos hx0 _
        have hk'1_pos : (0 : ℝ) < (k' : ℝ) + 1 := by positivity
        have hwk : w ^ (k' + 1) = x := by
          dsimp only [w]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
          push_cast
          have h1 : 1 / ((k' : ℝ) + 1) * ((k' : ℝ) + 1) = 1 := by field_simp [hk'1_pos.ne']
          rw [h1, Real.rpow_one]
        have hzw : z ≤ w := by
          have h1 : z ^ (k' + 1) ≤ w ^ (k' + 1) := by rw [hwk]; exact hx_lo.le
          by_contra hlt
          have hlt' : w < z := lt_of_not_ge hlt
          have hpow := pow_lt_pow_left₀ hlt' hw_pos.le (by omega : k' + 1 ≠ 0)
          linarith
        have hwx : w ≤ x := by
          have hw1 : 1 ≤ w := by linarith
          have hle_exp : (1 : ℝ) ≤ (k' : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k']
          have := Real.rpow_le_rpow_of_exponent_le hw1 hle_exp
          rw [Real.rpow_one, show w ^ ((k' : ℝ) + 1) = w ^ (k' + 1) by norm_cast, hwk] at this
          exact this
        have hw_sq_le_x : w ^ 2 ≤ x := by
          have hw1 : 1 ≤ w := by linarith
          calc w ^ 2 ≤ w ^ (k' + 1) := pow_le_pow_right₀ hw1 (by omega)
            _ = x := hwk
        have hlogw : Real.log w = Real.log x / ((k' : ℝ) + 1) := by
          dsimp only [w]; rw [Real.log_rpow hx0]; ring
        have hlogw_ge : Real.log z ≤ Real.log w := Real.log_le_log (by linarith) hzw
        have hlogw0 : 0 < Real.log w := lt_of_lt_of_le hlogz0 hlogw_ge
        have hlogx_pos : 0 < Real.log x := by
          have := Real.log_lt_log (by positivity) hx_lo
          rw [Real.log_pow] at this; push_cast at this; nlinarith [Nat.cast_nonneg (α := ℝ) k']
        have hIdentR : (roughCount x z : ℝ) = (roughCount x w : ℝ) +
            ∑ p ∈ (Finset.Ioc ⌊z⌋₊ ⌊w⌋₊).filter Nat.Prime,
              (roughCountStrict (x / (p : ℝ)) (p : ℝ) : ℝ) := by
          exact_mod_cast roughCount_buchstab_identity hx0.le (by linarith) hzw
        let u := Real.log x / Real.log z
        have hu_lo : (k' : ℝ) + 1 ≤ u := by
          dsimp only [u]; rw [le_div_iff₀ hlogz0]
          have h := Real.log_le_log (by positivity) hx_lo.le
          rw [Real.log_pow] at h; push_cast at h; exact h
        have hMainDecomp : buchstab u * (x / Real.log z) =
            buchstab (Real.log x / Real.log w) * (x / Real.log w) +
            (x / Real.log x) * ∫ s in ((k' : ℝ) + 1)..u, buchstab (s - 1) := by
          have hsw : Real.log x / Real.log w = (k' : ℝ) + 1 := by
            rw [hlogw]; field_simp [hlogx_pos.ne', hk'1_pos.ne']
          have hk'1R : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'
          have hbi := buchstab_integral_eq (a := (k' : ℝ) + 1) (b := u) (by linarith) hu_lo
          rw [hsw, hlogw]
          dsimp only [u] at hbi ⊢
          have hmul := congrArg (fun t => t * (x / Real.log x)) hbi
          field_simp [hlogz0.ne', hlogx_pos.ne', hk'1_pos.ne'] at hmul ⊢
          linarith
        have hErr1 : |(roughCount x w : ℝ) - buchstab (Real.log x / Real.log w) * (x / Real.log w)| ≤
            5 * Ck * (x / (Real.log z) ^ 2) := by
          have h1 := hIH w x (by linarith) hwx (by rw [hwk])
          have hA : x / (Real.log w) ^ 2 ≤ x / (Real.log z) ^ 2 :=
            div_le_div_of_nonneg_left hx0.le (by positivity) (by nlinarith)
          have hB : w / Real.log w ≤ 4 * x / (Real.log z) ^ 2 := by
            have hw_le_sq : w ≤ Real.sqrt x := by
              rw [Real.le_sqrt hw_pos.le hx0.le]; exact hw_sq_le_x
            have hz_le_sq : z ≤ Real.sqrt x := le_trans hzw hw_le_sq
            have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
            have hlogz_le_z : Real.log z ≤ z :=
              le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
            rw [div_le_div_iff₀ hlogw0 (by positivity)]
            calc w * (Real.log z) ^ 2
                = (w * Real.log z) * Real.log z := by ring
              _ ≤ (Real.sqrt x * z) * Real.log w :=
                  mul_le_mul (mul_le_mul hw_le_sq hlogz_le_z hlogz0.le (Real.sqrt_nonneg x))
                    hlogw_ge hlogz0.le (by positivity)
              _ ≤ (Real.sqrt x * Real.sqrt x) * Real.log w :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz_le_sq (Real.sqrt_nonneg x))
                    hlogw0.le
              _ = x * Real.log w := by rw [hsqx]
              _ ≤ 4 * x * Real.log w := by nlinarith
          have hB' : 4 * x / (Real.log z) ^ 2 = 4 * (x / (Real.log z) ^ 2) := by ring
          have hsum : x / (Real.log w) ^ 2 + w / Real.log w ≤ 5 * (x / (Real.log z) ^ 2) := by linarith
          nlinarith
        let Pset := (Finset.Ioc ⌊z⌋₊ ⌊w⌋₊).filter Nat.Prime
        have hErr2 : |∑ p ∈ Pset, ((roughCountStrict (x / (p : ℝ)) (p : ℝ) : ℝ) -
              (roughCount (x / (p : ℝ)) (p : ℝ) : ℝ))| ≤ 8 * (x / (Real.log z) ^ 2) := by
          have hnonneg : 0 ≤ ∑ p ∈ Pset, ((roughCountStrict (x / (p : ℝ)) (p : ℝ) : ℝ) -
              (roughCount (x / (p : ℝ)) (p : ℝ) : ℝ)) := by
            apply Finset.sum_nonneg
            intro p hp
            exact (roughCountStrict_sub_roughCount_le (by positivity) (Finset.mem_filter.mp hp).2.one_le).1
          rw [abs_of_nonneg hnonneg]
          have hle1 : ∑ p ∈ Pset, ((roughCountStrict (x / (p : ℝ)) (p : ℝ) : ℝ) -
                (roughCount (x / (p : ℝ)) (p : ℝ) : ℝ)) ≤
              ∑ p ∈ Pset, x * (1 / ((p : ℝ) ^ 2)) := by
            apply Finset.sum_le_sum
            intro p hp
            have hpr := (Finset.mem_filter.mp hp).2
            have h := (roughCountStrict_sub_roughCount_le (y := x / (p : ℝ)) (by positivity) hpr.one_le).2
            have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
            have hrew : x / (p : ℝ) / (p : ℝ) = x * (1 / ((p : ℝ) ^ 2)) := by field_simp [hp0.ne']
            linarith
          rw [← Finset.mul_sum] at hle1
          have htail := sum_inv_prime_sq_tail (w := w) hz
          have h2 : x * (2 / z) ≤ 8 * (x / (Real.log z) ^ 2) := by
            have hlsq : (Real.log z) ^ 2 ≤ 4 * z := log_sq_le_four_mul (by linarith)
            have hinv : 2 / z ≤ 8 / (Real.log z) ^ 2 := by
              rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
            calc x * (2 / z) ≤ x * (8 / (Real.log z) ^ 2) := mul_le_mul_of_nonneg_left hinv hx0.le
              _ = 8 * (x / (Real.log z) ^ 2) := by ring
          exact le_trans hle1 (le_trans (mul_le_mul_of_nonneg_left htail hx0.le) h2)
        have hErr3 : |∑ p ∈ Pset, ((roughCount (x / (p : ℝ)) (p : ℝ) : ℝ) -
              buchstab (Real.log (x / (p : ℝ)) / Real.log (p : ℝ)) * ((x / (p : ℝ)) / Real.log (p : ℝ)))| ≤
            1020 * Ck * (x / (Real.log z) ^ 2) := by
          have htri := Finset.abs_sum_le_sum_abs
            (fun p : ℕ => (roughCount (x / (p : ℝ)) (p : ℝ) : ℝ) -
              buchstab (Real.log (x / (p : ℝ)) / Real.log (p : ℝ)) * ((x / (p : ℝ)) / Real.log (p : ℝ))) Pset
          have hsum_le : ∑ p ∈ Pset, |(roughCount (x / (p : ℝ)) (p : ℝ) : ℝ) -
                buchstab (Real.log (x / (p : ℝ)) / Real.log (p : ℝ)) * ((x / (p : ℝ)) / Real.log (p : ℝ))| ≤
              ∑ p ∈ Pset, Ck * ((x / (p : ℝ)) / (Real.log (p : ℝ)) ^ 2 + (p : ℝ) / Real.log (p : ℝ)) := by
            apply Finset.sum_le_sum
            intro p hp
            simp only [Pset, Finset.mem_filter, Finset.mem_Ioc] at hp
            have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.two_le
            have hp_gt_z : z < (p : ℝ) := by
              have hlt := Nat.lt_floor_add_one z
              have hge : (⌊z⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp.1.1
              linarith
            have hp_le_w : (p : ℝ) ≤ w := le_trans (by exact_mod_cast hp.1.2) (Nat.floor_le hw_pos.le)
            have hp_le_xp : (p : ℝ) ≤ x / (p : ℝ) := by
              rw [le_div_iff₀ (by linarith)]
              calc (p : ℝ) * (p : ℝ) = (p : ℝ) ^ 2 := by ring
                _ ≤ w ^ 2 := by nlinarith
                _ ≤ x := hw_sq_le_x
            have hxp_le : x / (p : ℝ) ≤ (p : ℝ) ^ (k' + 1) := by
              rw [div_le_iff₀ (by linarith)]
              have hpow : z ^ (k' + 2) ≤ (p : ℝ) ^ (k' + 2) :=
                pow_le_pow_left₀ (by linarith) hp_gt_z.le (k' + 2)
              have hmul : (p : ℝ) ^ (k' + 1) * (p : ℝ) = (p : ℝ) ^ (k' + 2) := by ring
              linarith
            exact hIH (p : ℝ) (x / (p : ℝ)) hp_ge2 hp_le_xp hxp_le
          rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum_le
          have hPartA : ∑ p ∈ Pset, (x / (p : ℝ)) / (Real.log (p : ℝ)) ^ 2 ≤ 20 * (x / (Real.log z) ^ 2) := by
            have hrew : ∑ p ∈ Pset, (x / (p : ℝ)) / (Real.log (p : ℝ)) ^ 2 =
                x * ∑ p ∈ Pset, 1 / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro p _; ring
            rw [hrew]
            have hmul := mul_le_mul_of_nonneg_left (sum_inv_prime_log_sq_tail hz hzw) hx0.le
            have h20 : x * (20 / (Real.log z) ^ 2) = 20 * (x / (Real.log z) ^ 2) := by ring
            linarith
          have hPartB : ∑ p ∈ Pset, (p : ℝ) / Real.log (p : ℝ) ≤ 1000 * (x / (Real.log z) ^ 2) := by
            have hterm : ∀ p ∈ Pset, (p : ℝ) / Real.log (p : ℝ) ≤ w / Real.log z := by
              intro p hp
              simp only [Pset, Finset.mem_filter, Finset.mem_Ioc] at hp
              have hp_le_w : (p : ℝ) ≤ w := le_trans (by exact_mod_cast hp.1.2) (Nat.floor_le hw_pos.le)
              have hp_gt_z : z < (p : ℝ) := by
                have hlt := Nat.lt_floor_add_one z
                have hge : (⌊z⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp.1.1
                linarith
              have hlogp : Real.log z ≤ Real.log (p : ℝ) := Real.log_le_log (by linarith) hp_gt_z.le
              calc (p : ℝ) / Real.log (p : ℝ)
                  ≤ w / Real.log (p : ℝ) := div_le_div_of_nonneg_right hp_le_w (by linarith)
                _ ≤ w / Real.log z := div_le_div_of_nonneg_left hw_pos.le hlogz0 hlogp
            have hsum1 : ∑ p ∈ Pset, (p : ℝ) / Real.log (p : ℝ) ≤ (Pset.card : ℝ) * (w / Real.log z) := by
              calc ∑ p ∈ Pset, (p : ℝ) / Real.log (p : ℝ)
                  ≤ ∑ _p ∈ Pset, (w / Real.log z) := Finset.sum_le_sum hterm
                _ = (Pset.card : ℝ) * (w / Real.log z) := by simp [Finset.sum_const, nsmul_eq_mul]
            have hcard_le : (Pset.card : ℝ) ≤ (primeCount w : ℝ) := by
              unfold primeCount
              have hsub : Pset ⊆ (Finset.Icc (1 : ℕ) ⌊w⌋₊).filter Nat.Prime := by
                intro p hp
                simp only [Pset, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
                exact ⟨⟨hp.2.one_le, hp.1.2⟩, hp.2⟩
              exact_mod_cast Finset.card_le_card hsub
            have hpiw : (primeCount w : ℝ) ≤ 1000 * w / Real.log w :=
              primeCount_le_mul_div_log (by linarith)
            have hpiw' : (primeCount w : ℝ) ≤ 1000 * w / Real.log z :=
              le_trans hpiw (div_le_div_of_nonneg_left (by positivity) hlogz0 hlogw_ge)
            calc ∑ p ∈ Pset, (p : ℝ) / Real.log (p : ℝ)
                ≤ (Pset.card : ℝ) * (w / Real.log z) := hsum1
              _ ≤ (1000 * w / Real.log z) * (w / Real.log z) :=
                  mul_le_mul_of_nonneg_right (le_trans hcard_le hpiw') (by positivity)
              _ = 1000 * (w ^ 2 / (Real.log z) ^ 2) := by ring
              _ ≤ 1000 * (x / (Real.log z) ^ 2) := by
                  have := div_le_div_of_nonneg_right hw_sq_le_x (by positivity : 0 ≤ (Real.log z) ^ 2)
                  linarith
          have hcomb : Ck * ((∑ p ∈ Pset, (x / (p : ℝ)) / (Real.log (p : ℝ)) ^ 2) +
              ∑ p ∈ Pset, (p : ℝ) / Real.log (p : ℝ)) ≤ 1020 * Ck * (x / (Real.log z) ^ 2) := by
            have : (∑ p ∈ Pset, (x / (p : ℝ)) / (Real.log (p : ℝ)) ^ 2) +
                ∑ p ∈ Pset, (p : ℝ) / Real.log (p : ℝ) ≤ 1020 * (x / (Real.log z) ^ 2) := by linarith
            nlinarith
          linarith
        have hErr4 := abel_buchstab_prime_sum hCθ hθ hk' hz hzw rfl hx_lo hx_hi
        have hDecompAll : (roughCount x z : ℝ) - buchstab u * (x / Real.log z) =
            ((roughCount x w : ℝ) - buchstab (Real.log x / Real.log w) * (x / Real.log w)) +
            (∑ p ∈ Pset, ((roughCountStrict (x / (p : ℝ)) (p : ℝ) : ℝ) - (roughCount (x / (p : ℝ)) (p : ℝ) : ℝ))) +
            (∑ p ∈ Pset, ((roughCount (x / (p : ℝ)) (p : ℝ) : ℝ) -
              buchstab (Real.log (x / (p : ℝ)) / Real.log (p : ℝ)) * ((x / (p : ℝ)) / Real.log (p : ℝ)))) +
            ((∑ p ∈ Pset, buchstab (Real.log (x / (p : ℝ)) / Real.log (p : ℝ)) * ((x / (p : ℝ)) / Real.log (p : ℝ))) -
              (x / Real.log x) * ∫ s in ((k' : ℝ) + 1)..u, buchstab (s - 1)) := by
          rw [hIdentR, hMainDecomp]
          simp only [Finset.sum_sub_distrib]
          ring
        have htriAll : |(roughCount x z : ℝ) - buchstab u * (x / Real.log z)| ≤
            |(roughCount x w : ℝ) - buchstab (Real.log x / Real.log w) * (x / Real.log w)| +
            |∑ p ∈ Pset, ((roughCountStrict (x / (p : ℝ)) (p : ℝ) : ℝ) - (roughCount (x / (p : ℝ)) (p : ℝ) : ℝ))| +
            |∑ p ∈ Pset, ((roughCount (x / (p : ℝ)) (p : ℝ) : ℝ) -
              buchstab (Real.log (x / (p : ℝ)) / Real.log (p : ℝ)) * ((x / (p : ℝ)) / Real.log (p : ℝ)))| +
            |(∑ p ∈ Pset, buchstab (Real.log (x / (p : ℝ)) / Real.log (p : ℝ)) * ((x / (p : ℝ)) / Real.log (p : ℝ))) -
              (x / Real.log x) * ∫ s in ((k' : ℝ) + 1)..u, buchstab (s - 1)| := by
          rw [hDecompAll]
          set A := (roughCount x w : ℝ) - buchstab (Real.log x / Real.log w) * (x / Real.log w)
          set B := ∑ p ∈ Pset, ((roughCountStrict (x / (p : ℝ)) (p : ℝ) : ℝ) - (roughCount (x / (p : ℝ)) (p : ℝ) : ℝ))
          set D := ∑ p ∈ Pset, ((roughCount (x / (p : ℝ)) (p : ℝ) : ℝ) -
              buchstab (Real.log (x / (p : ℝ)) / Real.log (p : ℝ)) * ((x / (p : ℝ)) / Real.log (p : ℝ)))
          set F := (∑ p ∈ Pset, buchstab (Real.log (x / (p : ℝ)) / Real.log (p : ℝ)) * ((x / (p : ℝ)) / Real.log (p : ℝ))) -
              (x / Real.log x) * ∫ s in ((k' : ℝ) + 1)..u, buchstab (s - 1)
          calc |A + B + D + F| ≤ |A + B + D| + |F| := abs_add_le _ _
            _ ≤ |A + B| + |D| + |F| := by linarith [abs_add_le (A + B) D]
            _ ≤ |A| + |B| + |D| + |F| := by linarith [abs_add_le A B]
        have hpos_z : 0 ≤ z / Real.log z := by positivity
        have hpos_x : 0 ≤ x / (Real.log z) ^ 2 := by positivity
        have hCnext_bound :
            5 * Ck * (x / (Real.log z) ^ 2) + 8 * (x / (Real.log z) ^ 2) +
            1020 * Ck * (x / (Real.log z) ^ 2) +
            (64 * (k' : ℝ) + 320) * Cθ * x / (Real.log z) ^ 2 ≤
            Cnext * (x / (Real.log z) ^ 2 + z / Real.log z) := by
          dsimp only [Cnext]
          have hrew : (64 * (k' : ℝ) + 320) * Cθ * x / (Real.log z) ^ 2 =
              (64 * (k' : ℝ) + 320) * Cθ * (x / (Real.log z) ^ 2) := by ring
          have hpos_Cθ : 0 ≤ (64 * (k' : ℝ) + 320) * Cθ := by positivity
          rw [hrew]
          nlinarith
        change |(roughCount x z : ℝ) - buchstab u * (x / Real.log z)| ≤ _
        linarith

theorem roughCount_ratio_close_of_RH
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {u : ℝ} (hu : 1 < u) {ε : ℝ} (hε : 0 < ε) :
    ∃ z₀ : ℝ, 2 ≤ z₀ ∧ ∀ z M : ℝ, z₀ ≤ z → (1 / 2 : ℝ) * z ^ u ≤ M → M ≤ 2 * z ^ u →
      |(roughCount M z : ℝ) / (M / Real.log z) - buchstab u| ≤ ε := by
  let k : ℕ := Nat.ceil u
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) < (k : ℝ) := lt_of_lt_of_le hu (Nat.le_ceil u)
    have : 1 < k := by exact_mod_cast this
    omega
  obtain ⟨C, hC, hAsymp⟩ := roughCount_asymp_of_RH hRH k hk1
  have hContAt : ContinuousAt buchstab u :=
    continuousOn_buchstab_Ici.continuousAt (Ici_mem_nhds hu)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hContAt (ε / 2) (by linarith)
  have hLim1 : Tendsto (fun z : ℝ => Real.log 2 / Real.log z) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
      (tendsto_const_nhds (x := Real.log 2)).mul (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  have hLim2 : Tendsto (fun z : ℝ => C / Real.log z) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
      (tendsto_const_nhds (x := C)).mul (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  have hLim3 : Tendsto (fun z : ℝ => 2 * C / z ^ (u - 1)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun z : ℝ => z ^ (u - 1)) atTop atTop :=
      tendsto_rpow_atTop (by linarith : 0 < u - 1)
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
      (tendsto_const_nhds (x := 2 * C)).mul (tendsto_inv_atTop_zero.comp hpow)
  obtain ⟨Z1, hZ1⟩ := eventually_atTop.mp (hLim1.eventually (gt_mem_nhds hδpos))
  obtain ⟨Z2, hZ2⟩ := eventually_atTop.mp (hLim2.eventually (gt_mem_nhds (show 0 < ε / 4 by linarith)))
  obtain ⟨Z3, hZ3⟩ := eventually_atTop.mp (hLim3.eventually (gt_mem_nhds (show 0 < ε / 4 by linarith)))
  obtain ⟨Z4, hZ4⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (by linarith : 0 < u - 1)).eventually (eventually_ge_atTop (2 : ℝ)))
  refine ⟨max (max (max Z1 Z2) (max Z3 Z4)) 2, le_max_right _ _, fun z M hz hMlo hMhi => ?_⟩
  have hz2 : 2 ≤ z := le_trans (le_max_right _ _) hz
  have hz1 : Z1 ≤ z := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hz
  have hz2' : Z2 ≤ z := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hz
  have hz3 : Z3 ≤ z := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hz
  have hz4 : Z4 ≤ z := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hz
  have hz0 : 0 < z := by linarith
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hzu_pos : 0 < z ^ u := Real.rpow_pos_of_pos hz0 u
  have hMpos : 0 < M := by linarith
  have hzM : z ≤ M := by
    have hpow2 : 2 ≤ z ^ (u - 1) := hZ4 z hz4
    have hmul : z ^ u = z * z ^ (u - 1) := by
      rw [← Real.rpow_one_add' hz0.le (by linarith : 1 + (u - 1) ≠ 0)]
      congr 1; ring
    nlinarith
  have hMk : M ≤ z ^ (k + 1) := by
    have hu_le_k : u ≤ (k : ℝ) := Nat.le_ceil u
    have h1 : z ^ u ≤ z ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hu_le_k
    have h2 : z ^ (k : ℝ) = z ^ k := Real.rpow_natCast z k
    have h3 : 2 * z ^ k ≤ z ^ (k + 1) := by
      rw [pow_succ]; nlinarith [pow_pos hz0 k]
    linarith
  have hA := hAsymp z M hz2 hzM hMk
  have hDen_pos : 0 < M / Real.log z := div_pos hMpos hlogz
  have hStep1 : |(roughCount M z : ℝ) / (M / Real.log z) - buchstab (Real.log M / Real.log z)| ≤
      ε / 2 := by
    have hrew : (roughCount M z : ℝ) / (M / Real.log z) - buchstab (Real.log M / Real.log z) =
        ((roughCount M z : ℝ) - buchstab (Real.log M / Real.log z) * (M / Real.log z)) /
          (M / Real.log z) := by
      field_simp [hDen_pos.ne']
    rw [hrew, abs_div, abs_of_pos hDen_pos, div_le_iff₀ hDen_pos]
    have h1 : C / Real.log z < ε / 4 := hZ2 z hz2'
    have h2 : 2 * C / z ^ (u - 1) < ε / 4 := hZ3 z hz3
    have hzM_ratio : z / M ≤ 2 / z ^ (u - 1) := by
      have hmul : z ^ u = z * z ^ (u - 1) := by
        rw [← Real.rpow_one_add' hz0.le (by linarith : 1 + (u - 1) ≠ 0)]
        congr 1; ring
      rw [div_le_div_iff₀ hMpos (Real.rpow_pos_of_pos hz0 _)]
      linarith
    have hRHS : C * (M / (Real.log z) ^ 2 + z / Real.log z) =
        (C / Real.log z + C * (z / M)) * (M / Real.log z) := by
      field_simp [hMpos.ne', hlogz.ne']
    rw [hRHS] at hA
    have hCsum : C / Real.log z + C * (z / M) ≤ ε / 2 := by
      have hCz : C * (z / M) ≤ 2 * C / z ^ (u - 1) := by
        have hmul := mul_le_mul_of_nonneg_left hzM_ratio hC.le
        have h2C : C * (2 / z ^ (u - 1)) = 2 * C / z ^ (u - 1) := by ring
        linarith
      linarith
    exact le_trans hA (mul_le_mul_of_nonneg_right hCsum hDen_pos.le)
  have hStep2 : |buchstab (Real.log M / Real.log z) - buchstab u| ≤ ε / 2 := by
    have hdist : dist (Real.log M / Real.log z) u < δ := by
      rw [Real.dist_eq]
      have hdiff : Real.log M / Real.log z - u = Real.log (M / z ^ u) / Real.log z := by
        rw [Real.log_div hMpos.ne' hzu_pos.ne', Real.log_rpow hz0]
        field_simp [hlogz.ne']
      rw [hdiff, abs_div, abs_of_pos hlogz]
      have hratio_lo : (1 / 2 : ℝ) ≤ M / z ^ u := (le_div_iff₀ hzu_pos).mpr hMlo
      have hratio_hi : M / z ^ u ≤ 2 := (div_le_iff₀ hzu_pos).mpr hMhi
      have hlog_abs : |Real.log (M / z ^ u)| ≤ Real.log 2 := by
        rw [abs_le]
        constructor
        · have h := Real.log_le_log (by norm_num) hratio_lo
          rw [one_div, Real.log_inv] at h
          linarith
        · exact Real.log_le_log (by positivity) hratio_hi
      have h1 : |Real.log (M / z ^ u)| / Real.log z ≤ Real.log 2 / Real.log z :=
        div_le_div_of_nonneg_right hlog_abs hlogz.le
      exact lt_of_le_of_lt h1 (hZ1 z hz1)
    have h := hδ hdist
    rw [Real.dist_eq] at h
    exact le_of_lt h
  have htri := abs_add_le ((roughCount M z : ℝ) / (M / Real.log z) - buchstab (Real.log M / Real.log z))
    (buchstab (Real.log M / Real.log z) - buchstab u)
  have hrew : (roughCount M z : ℝ) / (M / Real.log z) - buchstab u =
      ((roughCount M z : ℝ) / (M / Real.log z) - buchstab (Real.log M / Real.log z)) +
      (buchstab (Real.log M / Real.log z) - buchstab u) := by ring
  rw [hrew]
  linarith

end Conjectures.Goldbach.Maier1985.RoughAsymptotic
