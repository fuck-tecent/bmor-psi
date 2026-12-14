import Mathlib
import Conjectures.Tfc.Tf098.Scalar

noncomputable section

namespace Tf098

open MeasureTheory Filter Topology Set Metric Real
open scoped ENNReal

/-! ### Part 4: Radial tent bumps and the exact -J(h) ≤ area(h) * (log(1/w) + C) bound -/

def tentBump (r_b w : ℝ) (i : Fin 3) (x : X) : ℝ :=
  let δ := w / 3
  let m := r_b + ((i : ℕ) + 1 / 2 : ℝ) * δ
  max 0 (1 - (2 / δ) * |‖x‖ - m|)

def tentComb (r_b w : ℝ) (coeff : Fin 3 → ℝ) (x : X) : ℝ :=
  coeff 0 * tentBump r_b w 0 x + coeff 1 * tentBump r_b w 1 x + coeff 2 * tentBump r_b w 2 x

lemma tentBump_nonneg (r_b w : ℝ) (i : Fin 3) (x : X) : 0 ≤ tentBump r_b w i x :=
  le_max_left _ _

lemma tentBump_le_one {r_b w : ℝ} (hw : 0 < w) (i : Fin 3) (x : X) :
    tentBump r_b w i x ≤ 1 := by
  unfold tentBump
  have hδ : 0 < w / 3 := by linarith
  have h2δ : 0 ≤ 2 / (w / 3) := by positivity
  have hab : 0 ≤ |‖x‖ - (r_b + ((i : ℕ) + 1 / 2 : ℝ) * (w / 3))| := abs_nonneg _
  exact max_le zero_le_one (by nlinarith)

lemma tentBump_eq_zero_of_not_mem {r_b w : ℝ} (hw : 0 < w) (i : Fin 3) {x : X}
    (hx : ¬(r_b + (i : ℕ) * (w / 3) < ‖x‖ ∧ ‖x‖ < r_b + ((i : ℕ) + 1) * (w / 3))) :
    tentBump r_b w i x = 0 := by
  unfold tentBump
  have hδ : 0 < w / 3 := by linarith
  apply max_eq_left
  have hge : w / 3 / 2 ≤ |‖x‖ - (r_b + ((i : ℕ) + 1 / 2 : ℝ) * (w / 3))| := by
    by_contra hlt
    push Not at hlt
    apply hx
    have hab := abs_lt.mp hlt
    constructor <;> linarith
  have hmul : 1 ≤ (2 / (w / 3)) * |‖x‖ - (r_b + ((i : ℕ) + 1 / 2 : ℝ) * (w / 3))| := by
    have h1 := mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ 2 / (w / 3))
    have h2 : (2 / (w / 3)) * (w / 3 / 2) = 1 := by field_simp [hδ.ne']
    linarith
  linarith

lemma tentBump_lipschitz {r_b w : ℝ} (hw : 0 < w) (i : Fin 3) (x y : X) :
    |tentBump r_b w i x - tentBump r_b w i y| ≤ (6 / w) * ‖x - y‖ := by
  unfold tentBump
  dsimp only
  set m : ℝ := r_b + ((i : ℕ) + 1 / 2 : ℝ) * (w / 3)
  have h6w : 2 / (w / 3) = 6 / w := by field_simp [hw.ne']; ring
  rw [h6w]
  have h1 : |max (0 : ℝ) (1 - 6 / w * |‖x‖ - m|) - max 0 (1 - 6 / w * |‖y‖ - m|)| ≤
      |(1 - 6 / w * |‖x‖ - m|) - (1 - 6 / w * |‖y‖ - m|)| := by
    set u := 1 - 6 / w * |‖x‖ - m|
    set v := 1 - 6 / w * |‖y‖ - m|
    rcases le_or_gt 0 u with hu | hu <;> rcases le_or_gt 0 v with hv | hv
    · rw [max_eq_right hu, max_eq_right hv]
    · rw [max_eq_right hu, max_eq_left hv.le, sub_zero, abs_of_nonneg hu, abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left hu.le, max_eq_right hv, zero_sub, abs_neg, abs_of_nonneg hv, abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left hu.le, max_eq_left hv.le, sub_self, abs_zero]; exact abs_nonneg _
  have h2 : |(1 - 6 / w * |‖x‖ - m|) - (1 - 6 / w * |‖y‖ - m|)| =
      (6 / w) * abs (|‖x‖ - m| - |‖y‖ - m|) := by
    have hsimp : (1 - 6 / w * |‖x‖ - m|) - (1 - 6 / w * |‖y‖ - m|) =
        -(6 / w) * (|‖x‖ - m| - |‖y‖ - m|) := by ring
    rw [hsimp, abs_mul, abs_neg, abs_of_pos (by positivity)]
  have h3 : abs (|‖x‖ - m| - |‖y‖ - m|) ≤ ‖x - y‖ := by
    calc
      _ ≤ |(‖x‖ - m) - (‖y‖ - m)| := abs_abs_sub_abs_le _ _
      _ = |‖x‖ - ‖y‖| := by congr 1; ring
      _ ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
  exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left h3 (by positivity))

lemma tentComb_eq_zero_of_not_shell {r_b w : ℝ} (hw : 0 < w) (coeff : Fin 3 → ℝ) {x : X}
    (hx : ¬(r_b < ‖x‖ ∧ ‖x‖ < r_b + w)) : tentComb r_b w coeff x = 0 := by
  unfold tentComb
  have h0 : tentBump r_b w 0 x = 0 := tentBump_eq_zero_of_not_mem hw 0 (fun h => by norm_num at h; exact hx ⟨by linarith, by linarith⟩)
  have h1 : tentBump r_b w 1 x = 0 := tentBump_eq_zero_of_not_mem hw 1 (fun h => by norm_num at h; exact hx ⟨by linarith, by linarith⟩)
  have h2 : tentBump r_b w 2 x = 0 := tentBump_eq_zero_of_not_mem hw 2 (fun h => by norm_num at h; exact hx ⟨by linarith, by linarith⟩)
  rw [h0, h1, h2]; ring

lemma tentComb_abs_le_one {r_b w : ℝ} (hw : 0 < w) {coeff : Fin 3 → ℝ}
    (hunit : (coeff 0) ^ 2 + (coeff 1) ^ 2 + (coeff 2) ^ 2 = 1) (x : X) :
    |tentComb r_b w coeff x| ≤ 1 := by
  have hc0 : |coeff 0| ≤ 1 := by
    have : (coeff 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (coeff 1), sq_nonneg (coeff 2)]
    rw [← sq_abs] at this; nlinarith [abs_nonneg (coeff 0)]
  have hc1 : |coeff 1| ≤ 1 := by
    have : (coeff 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (coeff 0), sq_nonneg (coeff 2)]
    rw [← sq_abs] at this; nlinarith [abs_nonneg (coeff 1)]
  have hc2 : |coeff 2| ≤ 1 := by
    have : (coeff 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (coeff 0), sq_nonneg (coeff 1)]
    rw [← sq_abs] at this; nlinarith [abs_nonneg (coeff 2)]
  unfold tentComb
  by_cases h0 : r_b < ‖x‖ ∧ ‖x‖ < r_b + w / 3
  · have hb1 : tentBump r_b w 1 x = 0 := tentBump_eq_zero_of_not_mem hw 1 (fun h => by norm_num at h; linarith [h.1, h0.2])
    have hb2 : tentBump r_b w 2 x = 0 := tentBump_eq_zero_of_not_mem hw 2 (fun h => by norm_num at h; linarith [h.1, h0.2])
    rw [hb1, hb2, mul_zero, add_zero, mul_zero, add_zero, abs_mul,
      abs_of_nonneg (tentBump_nonneg _ _ _ _)]
    exact mul_le_one₀ hc0 (tentBump_nonneg _ _ _ _) (tentBump_le_one hw 0 x)
  · by_cases h1 : r_b + w / 3 < ‖x‖ ∧ ‖x‖ < r_b + 2 * (w / 3)
    · have hb0 : tentBump r_b w 0 x = 0 := tentBump_eq_zero_of_not_mem hw 0 (fun h => by norm_num at h; linarith [h.2, h1.1])
      have hb2 : tentBump r_b w 2 x = 0 := tentBump_eq_zero_of_not_mem hw 2 (fun h => by norm_num at h; linarith [h.1, h1.2])
      rw [hb0, hb2, mul_zero, zero_add, mul_zero, add_zero, abs_mul,
        abs_of_nonneg (tentBump_nonneg _ _ _ _)]
      exact mul_le_one₀ hc1 (tentBump_nonneg _ _ _ _) (tentBump_le_one hw 1 x)
    · have hb0 : tentBump r_b w 0 x = 0 := tentBump_eq_zero_of_not_mem hw 0 (fun h => by norm_num at h; exact h0 ⟨by linarith, by linarith⟩)
      have hb1 : tentBump r_b w 1 x = 0 := tentBump_eq_zero_of_not_mem hw 1 (fun h => by norm_num at h; exact h1 ⟨by linarith, by linarith⟩)
      rw [hb0, hb1, mul_zero, zero_add, mul_zero, zero_add, abs_mul,
        abs_of_nonneg (tentBump_nonneg _ _ _ _)]
      exact mul_le_one₀ hc2 (tentBump_nonneg _ _ _ _) (tentBump_le_one hw 2 x)

lemma tentComb_lipschitz {r_b w : ℝ} (hw : 0 < w) {coeff : Fin 3 → ℝ}
    (hunit : (coeff 0) ^ 2 + (coeff 1) ^ 2 + (coeff 2) ^ 2 = 1) :
    LipschitzWith (Real.toNNReal (18 / w)) (tentComb r_b w coeff) := by
  have hc0 : |coeff 0| ≤ 1 := by
    have : (coeff 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (coeff 1), sq_nonneg (coeff 2)]
    rw [← sq_abs] at this; nlinarith [abs_nonneg (coeff 0)]
  have hc1 : |coeff 1| ≤ 1 := by
    have : (coeff 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (coeff 0), sq_nonneg (coeff 2)]
    rw [← sq_abs] at this; nlinarith [abs_nonneg (coeff 1)]
  have hc2 : |coeff 2| ≤ 1 := by
    have : (coeff 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (coeff 0), sq_nonneg (coeff 1)]
    rw [← sq_abs] at this; nlinarith [abs_nonneg (coeff 2)]
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  unfold tentComb
  have hsplit : (coeff 0 * tentBump r_b w 0 x + coeff 1 * tentBump r_b w 1 x + coeff 2 * tentBump r_b w 2 x) -
      (coeff 0 * tentBump r_b w 0 y + coeff 1 * tentBump r_b w 1 y + coeff 2 * tentBump r_b w 2 y) =
      coeff 0 * (tentBump r_b w 0 x - tentBump r_b w 0 y) +
      coeff 1 * (tentBump r_b w 1 x - tentBump r_b w 1 y) +
      coeff 2 * (tentBump r_b w 2 x - tentBump r_b w 2 y) := by ring
  rw [hsplit]
  have t1 := abs_add_le
    (coeff 0 * (tentBump r_b w 0 x - tentBump r_b w 0 y) +
     coeff 1 * (tentBump r_b w 1 x - tentBump r_b w 1 y))
    (coeff 2 * (tentBump r_b w 2 x - tentBump r_b w 2 y))
  have t2 := abs_add_le
    (coeff 0 * (tentBump r_b w 0 x - tentBump r_b w 0 y))
    (coeff 1 * (tentBump r_b w 1 x - tentBump r_b w 1 y))
  rw [abs_mul] at t1
  rw [abs_mul, abs_mul] at t2
  have l0 := tentBump_lipschitz (r_b := r_b) hw 0 x y
  have l1 := tentBump_lipschitz (r_b := r_b) hw 1 x y
  have l2 := tentBump_lipschitz (r_b := r_b) hw 2 x y
  have b0 : |coeff 0| * |tentBump r_b w 0 x - tentBump r_b w 0 y| ≤ (6 / w) * ‖x - y‖ :=
    (mul_le_mul_of_nonneg_right hc0 (abs_nonneg _)).trans (by simpa using l0)
  have b1 : |coeff 1| * |tentBump r_b w 1 x - tentBump r_b w 1 y| ≤ (6 / w) * ‖x - y‖ :=
    (mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)).trans (by simpa using l1)
  have b2 : |coeff 2| * |tentBump r_b w 2 x - tentBump r_b w 2 y| ≤ (6 / w) * ‖x - y‖ :=
    (mul_le_mul_of_nonneg_right hc2 (abs_nonneg _)).trans (by simpa using l2)
  linarith [show (18 / w) * ‖x - y‖ = (6 / w) * ‖x - y‖ + (6 / w) * ‖x - y‖ + (6 / w) * ‖x - y‖ by ring]

lemma tentComb_espace {r_b w : ℝ} (hrb : 0 ≤ r_b) (hw : 0 < w) {coeff : Fin 3 → ℝ}
    (hunit : (coeff 0) ^ 2 + (coeff 1) ^ 2 + (coeff 2) ^ 2 = 1) :
    TF086transfer.Espace (tentComb r_b w coeff) := by
  let h := tentComb r_b w coeff
  have hlip := tentComb_lipschitz (r_b := r_b) hw hunit
  have hcont : Continuous h := hlip.continuous
  have hcs : HasCompactSupport h := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : X) (r_b + w)) ?_
    intro x hx
    rw [mem_closedBall_zero_iff]
    by_contra hgt
    push Not at hgt
    exact hx (tentComb_eq_zero_of_not_shell hw coeff (fun hm => by linarith [hm.2]))
  have hmem : MemLp h 2 volume := by
    refine (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr ?_
    refine ((integrableOn_const (C := (1 : ℝ)) measure_closedBall_lt_top.ne).integrable_indicator
      measurableSet_closedBall (s := closedBall (0 : X) (r_b + w))).mono'
      (hcont.pow 2).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases hx : x ∈ closedBall (0 : X) (r_b + w)
    · rw [Set.indicator_of_mem hx]
      have hab : |h x| ≤ 1 := tentComb_abs_le_one (r_b := r_b) hw hunit x
      have hsq : |h x| ^ 2 = (h x) ^ 2 := sq_abs _
      nlinarith [abs_nonneg (h x)]
    · rw [Set.indicator_of_notMem hx]
      have hgt : r_b + w < ‖x‖ := not_le.mp (mt mem_closedBall_zero_iff.mpr hx)
      rw [show h x = 0 from tentComb_eq_zero_of_not_shell hw coeff (fun hm => by linarith [hm.2])]
      norm_num
  have hH_ne : TF082.H h ≠ ⊤ := by
    obtain ⟨A₀, hA₀, hinc⟩ := Smooth082.inc_le hlip hcs
    let g : X → ℝ := (ball (0 : X) 1).indicator (fun z => ‖z‖⁻¹)
    have hg : Integrable (fun z => A₀ * g z) volume := Smooth082.inv_ball_integrable.const_mul A₀
    have hn : 0 ≤ᵐ[volume] (fun z => A₀ * g z) :=
      .of_forall fun z => mul_nonneg hA₀ (Set.indicator_nonneg (fun _ _ => by positivity) _)
    apply ne_of_lt
    calc
      TF082.H h ≤ ∫⁻ z, ENNReal.ofReal (A₀ * g z) := by
        refine lintegral_mono fun z => ?_
        split
        · next hz =>
          apply ENNReal.ofReal_le_ofReal
          have hp := hz.1
          have hm : z ∈ ball (0 : X) 1 := mem_ball_zero_iff.mpr hz.2
          dsimp [g]
          rw [Set.indicator_of_mem hm]
          exact (mul_le_mul_of_nonneg_left (hinc z hz.2) (by positivity :
            0 ≤ ‖z‖ ^ (-(3 : ℝ)))).trans (by
              rw [Real.rpow_neg hp.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              field_simp; exact le_rfl)
        · exact bot_le
      _ < ⊤ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hg hn]
        exact ENNReal.ofReal_lt_top
  have hnear : Integrable (TF086transfer.near h h) TF086transfer.μ :=
    (TF086transfer.H_iff hmem).mpr hH_ne
  have hW : Integrable (fun x : X => (h x) ^ 2 * (1 + Real.log (2 + ‖x‖))) volume := by
    have hW_cont : Continuous (fun x : X => (h x) ^ 2 * (1 + Real.log (2 + ‖x‖))) :=
      (hcont.pow 2).mul (continuous_const.add ((continuous_const.add continuous_norm).log
        fun x => (add_pos_of_pos_of_nonneg zero_lt_two (norm_nonneg x)).ne'))
    have hW_cs : HasCompactSupport (fun x : X => (h x) ^ 2 * (1 + Real.log (2 + ‖x‖))) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : X) (r_b + w)) ?_
      intro x hx
      rw [mem_closedBall_zero_iff]
      by_contra hgt; push Not at hgt
      have h0 : h x = 0 := tentComb_eq_zero_of_not_shell hw coeff (fun hm => by linarith [hm.2])
      exact hx (by simp [h0])
    exact hW_cont.integrable_of_hasCompactSupport hW_cs
  exact ⟨hmem, hnear, hW⟩

lemma tentComb_area_ge {r_b w : ℝ} (hrb : R / 2 ≤ r_b) (hw : 0 < w)
    {coeff : Fin 3 → ℝ} (hunit : (coeff 0) ^ 2 + (coeff 1) ^ 2 + (coeff 2) ^ 2 = 1) :
    (1 / (32 * R)) * w ≤ area (tentComb r_b w coeff) := by
  have hRpos : 0 < R := Tf093.R_pos
  have hδ : 0 < w / 3 := by linarith
  let h := tentComb r_b w coeff
  have hmem := (tentComb_espace (r_b := r_b) (by linarith [hRpos]) hw hunit).1
  let Aset : Fin 3 → Set X := fun i =>
    ball (0 : X) (r_b + ((i : ℕ) + 3 / 4 : ℝ) * (w / 3)) \
      ball (0 : X) (r_b + ((i : ℕ) + 1 / 4 : ℝ) * (w / 3))
  have hA_meas : ∀ i : Fin 3, MeasurableSet (Aset i) := fun _ =>
    measurableSet_ball.diff measurableSet_ball
  have hA_vol : ∀ i : Fin 3, (1 / (8 * R)) * w ≤ volume.real (Aset i) := by
    intro i
    let r1 : ℝ := r_b + ((i : ℕ) + 1 / 4 : ℝ) * (w / 3)
    let r2 : ℝ := r_b + ((i : ℕ) + 3 / 4 : ℝ) * (w / 3)
    have hr1_ge : R / 2 ≤ r1 := by dsimp [r1]; nlinarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
    have hr12 : r1 ≤ r2 := by dsimp [r1, r2]; linarith
    have hdiff : r2 - r1 = w / 6 := by dsimp [r1, r2]; ring
    have heq : volume.real (Aset i) = volume.real (ball (0 : X) r2) - volume.real (ball (0 : X) r1) := by
      unfold Measure.real Aset
      rw [measure_diff (Metric.ball_subset_ball hr12) measurableSet_ball.nullMeasurableSet
        measure_ball_lt_top.ne, ENNReal.toReal_sub_of_le (measure_mono (Metric.ball_subset_ball hr12))
        measure_ball_lt_top.ne]
    rw [heq, Tf095.volume_real_ball_eq r2 (by linarith), Tf095.volume_real_ball_eq r1 (by linarith)]
    have hfac : (r2 / R) ^ 3 - (r1 / R) ^ 3 =
        ((r2 / R) ^ 2 + (r2 / R) * (r1 / R) + (r1 / R) ^ 2) * ((r2 - r1) / R) := by ring
    rw [hfac, hdiff]
    have h12 : (1 / 2 : ℝ) ≤ r1 / R := (le_div_iff₀ hRpos).mpr (by linarith)
    have h22 : (1 / 2 : ℝ) ≤ r2 / R := (le_div_iff₀ hRpos).mpr (by linarith)
    have hsum : (3 / 4 : ℝ) ≤ (r2 / R) ^ 2 + (r2 / R) * (r1 / R) + (r1 / R) ^ 2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ (w / 6) / R)
    linarith [show (3 / 4 : ℝ) * ((w / 6) / R) = (1 / (8 * R)) * w by ring]
  have hA_val : ∀ (i : Fin 3) (x : X), x ∈ Aset i → (coeff i) ^ 2 / 4 ≤ (h x) ^ 2 := by
    intro i x hx
    have hlo : r_b + ((i : ℕ) + 1 / 4 : ℝ) * (w / 3) ≤ ‖x‖ :=
      not_lt.mp (mt mem_ball_zero_iff.mpr hx.2)
    have hhi : ‖x‖ < r_b + ((i : ℕ) + 3 / 4 : ℝ) * (w / 3) := mem_ball_zero_iff.mp hx.1
    have hbi : (1 / 2 : ℝ) ≤ tentBump r_b w i x := by
      unfold tentBump
      refine le_trans ?_ (le_max_right _ _)
      have hab : |‖x‖ - (r_b + ((i : ℕ) + 1 / 2 : ℝ) * (w / 3))| ≤ (w / 3) / 4 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hm := mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ 2 / (w / 3))
      have hsimp : (2 / (w / 3)) * ((w / 3) / 4) = 1 / 2 := by field_simp [hδ.ne']; ring
      linarith
    have hzero : ∀ j : Fin 3, j ≠ i → tentBump r_b w j x = 0 := by
      intro j hji
      apply tentBump_eq_zero_of_not_mem hw j
      intro hmemj
      have hne : (j : ℕ) ≠ (i : ℕ) := fun heq => hji (Fin.ext heq)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (j : ℕ) + 1 ≤ (i : ℕ) := hlt
        have hle' : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hle
        nlinarith [hmemj.2]
      · have hle : (i : ℕ) + 1 ≤ (j : ℕ) := hgt
        have hle' : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hle
        nlinarith [hmemj.1]
    have hheq : h x = coeff i * tentBump r_b w i x := by
      dsimp [h, tentComb]
      fin_cases i
      · simp only [Fin.zero_eta, hzero 1 (by decide), hzero 2 (by decide)]; ring
      · simp only [Fin.mk_one, hzero 0 (by decide), hzero 2 (by decide)]; ring
      · simp only [Fin.reduceFinMk, hzero 0 (by decide), hzero 1 (by decide)]; ring
    rw [hheq, mul_pow]
    have hsq : (1 / 4 : ℝ) ≤ (tentBump r_b w i x) ^ 2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hsq (sq_nonneg (coeff i))
    linarith
  have hpt : ∀ x : X,
      (Aset 0).indicator (fun _ => (coeff 0) ^ 2 / 4) x +
      (Aset 1).indicator (fun _ => (coeff 1) ^ 2 / 4) x +
      (Aset 2).indicator (fun _ => (coeff 2) ^ 2 / 4) x ≤ (h x) ^ 2 := by
    intro x
    have hdisj : ∀ i j : Fin 3, i ≠ j → x ∈ Aset i → x ∉ Aset j := by
      intro i j hij hxi hxj
      have hi1 := not_lt.mp (mt mem_ball_zero_iff.mpr hxi.2)
      have hi2 := mem_ball_zero_iff.mp hxi.1
      have hj1 := not_lt.mp (mt mem_ball_zero_iff.mpr hxj.2)
      have hj2 := mem_ball_zero_iff.mp hxj.1
      have hne : (i : ℕ) ≠ (j : ℕ) := fun heq => hij (Fin.ext heq)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hlt
        nlinarith
      · have hle : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hgt
        nlinarith
    by_cases h0 : x ∈ Aset 0
    · rw [Set.indicator_of_mem h0, Set.indicator_of_notMem (hdisj 0 1 (by decide) h0),
        Set.indicator_of_notMem (hdisj 0 2 (by decide) h0), add_zero, add_zero]
      exact hA_val 0 x h0
    · by_cases h1 : x ∈ Aset 1
      · rw [Set.indicator_of_notMem h0, Set.indicator_of_mem h1,
          Set.indicator_of_notMem (hdisj 1 2 (by decide) h1), zero_add, add_zero]
        exact hA_val 1 x h1
      · by_cases h2 : x ∈ Aset 2
        · rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1,
            Set.indicator_of_mem h2, zero_add, zero_add]
          exact hA_val 2 x h2
        · rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1,
            Set.indicator_of_notMem h2, zero_add, zero_add]
          exact sq_nonneg _
  have hint_A : ∀ i : Fin 3, Integrable ((Aset i).indicator (fun _ => (coeff i) ^ 2 / 4)) volume :=
    fun i => (integrableOn_const (ne_top_of_le_ne_top measure_ball_lt_top.ne
      (measure_mono diff_subset))).integrable_indicator (hA_meas i)
  have hint_A01 : Integrable (fun x : X =>
      (Aset 0).indicator (fun _ => (coeff 0) ^ 2 / 4) x +
      (Aset 1).indicator (fun _ => (coeff 1) ^ 2 / 4) x) volume :=
    (hint_A 0).add (hint_A 1)
  have hint_A012 : Integrable (fun x : X =>
      (Aset 0).indicator (fun _ => (coeff 0) ^ 2 / 4) x +
      (Aset 1).indicator (fun _ => (coeff 1) ^ 2 / 4) x +
      (Aset 2).indicator (fun _ => (coeff 2) ^ 2 / 4) x) volume :=
    hint_A01.add (hint_A 2)
  unfold area Tf095.area Tf093.area
  have hle := integral_mono hint_A012 hmem.integrable_sq hpt
  rw [integral_add hint_A01 (hint_A 2), integral_add (hint_A 0) (hint_A 1),
    integral_indicator (hA_meas 0), integral_indicator (hA_meas 1), integral_indicator (hA_meas 2),
    setIntegral_const, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hle
  have hb0 := mul_le_mul_of_nonneg_right (hA_vol 0) (by positivity : 0 ≤ (coeff 0) ^ 2 / 4)
  have hb1 := mul_le_mul_of_nonneg_right (hA_vol 1) (by positivity : 0 ≤ (coeff 1) ^ 2 / 4)
  have hb2 := mul_le_mul_of_nonneg_right (hA_vol 2) (by positivity : 0 ≤ (coeff 2) ^ 2 / 4)
  have hsum : (1 / (8 * R)) * w * ((coeff 0) ^ 2 / 4) +
      (1 / (8 * R)) * w * ((coeff 1) ^ 2 / 4) +
      (1 / (8 * R)) * w * ((coeff 2) ^ 2 / 4) = (1 / (32 * R)) * w := by
    have : (1 / (8 * R)) * w * ((coeff 0) ^ 2 / 4) +
        (1 / (8 * R)) * w * ((coeff 1) ^ 2 / 4) +
        (1 / (8 * R)) * w * ((coeff 2) ^ 2 / 4) =
        ((1 / (32 * R)) * w) * ((coeff 0) ^ 2 + (coeff 1) ^ 2 + (coeff 2) ^ 2) := by ring
    rw [this, hunit, mul_one]
  linarith

set_option maxHeartbeats 1200000 in
lemma tentComb_neg_J_le :
    ∃ C_J : ℝ, 0 < C_J ∧
      ∀ {r_b r_a : ℝ} {coeff : Fin 3 → ℝ},
        R / 2 ≤ r_b → r_b < r_a → r_a ≤ 2 * R →
        r_a - r_b < min (1 / 2) (R / 16) →
        (coeff 0) ^ 2 + (coeff 1) ^ 2 + (coeff 2) ^ 2 = 1 →
        -J (tentComb r_b (r_a - r_b) coeff) ≤
          area (tentComb r_b (r_a - r_b) coeff) * (Real.log (1 / (r_a - r_b)) + C_J) := by
  have hRpos : 0 < R := Tf093.R_pos
  have hσpos : 0 < σ := Tf093.σ_pos
  let I₁ : ℝ := ∫ u : X, (ball (0 : X) 1).indicator (fun z => ‖z‖⁻¹) u
  have hI₁_nn : 0 ≤ I₁ :=
    integral_nonneg fun z => Set.indicator_nonneg (fun _ _ => by positivity) z
  let C_shell : ℝ := 1024 + (16 / R) ^ 3 * (12 / R) * (R / 16)
  let C_nearA : ℝ := (26244 * 32 * I₁) / (2 * σ)
  let C_nearB : ℝ := C_shell / σ
  let C_far : ℝ := volume.real (ball (0 : X) (max 1 (4 * R))) / σ
  let C_J : ℝ := |κ| + C_nearA + C_nearB + C_far + 1
  refine ⟨C_J, by positivity, ?_⟩
  intro r_b r_a coeff hrb hrba hra hw_small hunit
  set w : ℝ := r_a - r_b
  have hw_pos : 0 < w := sub_pos.mpr hrba
  have hw_half : w < 1 / 2 := lt_of_lt_of_le hw_small (min_le_left _ _)
  have hw_R16 : w < R / 16 := lt_of_lt_of_le hw_small (min_le_right _ _)
  let h : X → ℝ := tentComb r_b w coeff
  have hE : TF086transfer.Espace h := tentComb_espace (by linarith) hw_pos hunit
  have hmem : MemLp h 2 volume := hE.1
  have harea_ge : (1 / (32 * R)) * w ≤ area h := tentComb_area_ge hrb hw_pos hunit
  have harea_pos : 0 < area h := lt_of_lt_of_le (by positivity) harea_ge
  have hlip := tentComb_lipschitz (r_b := r_b) hw_pos hunit
  let S : Set X := {y : X | r_b < ‖y‖ ∧ ‖y‖ < r_a}
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hsupp : ∀ x : X, x ∉ S → h x = 0 := fun x hx => by
    apply tentComb_eq_zero_of_not_shell hw_pos coeff
    simpa [S, w, add_sub_cancel] using hx
  -- Bound (H h).toReal = ∫ z, nr 1 h z
  have hnr_int : Integrable (TF082.nr 1 h) volume := (TF086transfer.near_iff hmem).mp hE.2.1
  have hH_val : (H h).toReal = ∫ z : X, TF082.nr 1 h z := (TF082.H_val hnr_int).2
  -- Split ∫ nr 1 h into ball 0 w (Piece A) and {w < ‖z‖ < 1} (Piece B)
  let Bw : Set X := ball (0 : X) w
  let Ann : Set X := {z : X | w < ‖z‖ ∧ ‖z‖ < 1}
  have hBw_meas : MeasurableSet Bw := measurableSet_ball
  have hAnn_meas : MeasurableSet Ann :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hsphere_w : ∀ᵐ z : X ∂volume, ‖z‖ ≠ w := by
    have : {z : X | ¬‖z‖ ≠ w} = sphere (0 : X) w := by ext z; simp
    rw [ae_iff, this, Measure.addHaar_sphere]
  have hnr_split : (∫ z : X, TF082.nr 1 h z) =
      (∫ z : X, Bw.indicator (TF082.nr 1 h) z) + (∫ z : X, Ann.indicator (TF082.nr 1 h) z) := by
    rw [← integral_add (hnr_int.indicator hBw_meas) (hnr_int.indicator hAnn_meas)]
    refine integral_congr_ae ?_
    filter_upwards [hsphere_w] with z hzw
    by_cases h1 : 0 < ‖z‖ ∧ ‖z‖ < 1
    · rcases lt_or_gt_of_ne hzw with hlt | hgt
      · have hmemB : z ∈ Bw := mem_ball_zero_iff.mpr hlt
        have hnotA : z ∉ Ann := fun hm => by linarith [hm.1]
        rw [Set.indicator_of_mem hmemB, Set.indicator_of_notMem hnotA, add_zero]
      · have hnotB : z ∉ Bw := fun hm => by linarith [mem_ball_zero_iff.mp hm]
        have hmemA : z ∈ Ann := ⟨hgt, h1.2⟩
        rw [Set.indicator_of_notMem hnotB, Set.indicator_of_mem hmemA, zero_add]
    · have hzero : TF082.nr 1 h z = 0 := by
        unfold TF082.nr
        rw [if_neg h1]
      rw [hzero]
      by_cases hB : z ∈ Bw <;> by_cases hA : z ∈ Ann <;>
        simp [Set.indicator, hB, hA, hzero]
  -- Piece A: 0 < ‖z‖ < w
  have hPieceA : (∫ z : X, Bw.indicator (TF082.nr 1 h) z) ≤ (26244 * 32 * I₁) * area h := by
    let S' : Set X := ball (0 : X) (r_a + w) \ ball (0 : X) (r_b - w)
    have hS'_meas : MeasurableSet S' := measurableSet_ball.diff measurableSet_ball
    have hS'_fin : volume S' ≠ ⊤ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono diff_subset)
    have hS'_vol : volume.real S' ≤ (81 / R) * w := by
      have hrbw : 0 ≤ r_b - w := by linarith
      have hraw : r_a + w ≤ 3 * R := by linarith
      have hle : r_b - w ≤ r_a + w := by linarith
      have heq : volume.real S' = volume.real (ball (0 : X) (r_a + w)) -
          volume.real (ball (0 : X) (r_b - w)) := by
        unfold Measure.real S'
        rw [measure_diff (Metric.ball_subset_ball hle) measurableSet_ball.nullMeasurableSet
          measure_ball_lt_top.ne, ENNReal.toReal_sub_of_le
          (measure_mono (Metric.ball_subset_ball hle)) measure_ball_lt_top.ne]
      rw [heq, Tf095.volume_real_ball_eq (r_a + w) (by linarith),
        Tf095.volume_real_ball_eq (r_b - w) hrbw]
      have hfac : ((r_a + w) / R) ^ 3 - ((r_b - w) / R) ^ 3 =
          (((r_a + w) / R) ^ 2 + ((r_a + w) / R) * ((r_b - w) / R) + ((r_b - w) / R) ^ 2) *
            ((3 * w) / R) := by dsimp [w]; ring
      rw [hfac]
      have h1 : (r_a + w) / R ≤ 3 := (div_le_iff₀ hRpos).mpr (by linarith)
      have h2 : (r_b - w) / R ≤ 3 := (div_le_iff₀ hRpos).mpr (by linarith)
      have h01 : 0 ≤ (r_a + w) / R := div_nonneg (by linarith) hRpos.le
      have h02 : 0 ≤ (r_b - w) / R := div_nonneg hrbw hRpos.le
      have hsum : ((r_a + w) / R) ^ 2 + ((r_a + w) / R) * ((r_b - w) / R) +
          ((r_b - w) / R) ^ 2 ≤ 27 := by nlinarith
      have hm := mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ (3 * w) / R)
      linarith [show 27 * ((3 * w) / R) = (81 / R) * w by ring]
    have hinc_z : ∀ z : X, ‖z‖ < w →
        (∫ x : X, (h (x + z) - h x) ^ 2) ≤ (26244 / R) * (‖z‖ ^ 2 / w) := by
      intro z hz
      have hdom : Integrable (S'.indicator (fun _ : X => ((18 / w) * ‖z‖) ^ 2)) volume :=
        (integrableOn_const hS'_fin).integrable_indicator hS'_meas
      have hpt_x : ∀ x : X, (h (x + z) - h x) ^ 2 ≤
          S'.indicator (fun _ : X => ((18 / w) * ‖z‖) ^ 2) x := by
        intro x
        by_cases hxS' : x ∈ S'
        · rw [Set.indicator_of_mem hxS']
          have h1 := hlip.dist_le_mul (x + z) x
          rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left,
            Real.coe_toNNReal _ (by positivity)] at h1
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        · rw [Set.indicator_of_notMem hxS']
          have hnot1 : x ∉ S := fun hm => hxS' ⟨mem_ball_zero_iff.mpr (by linarith [hm.2]),
            by simp [mem_ball_zero_iff]; linarith [hm.1]⟩
          have hnot2 : x + z ∉ S := by
            intro hm
            apply hxS'
            have htri1 : ‖x‖ ≤ ‖x + z‖ + ‖z‖ := by
              have := norm_sub_le (x + z) z; rwa [add_sub_cancel_right] at this
            have htri2 : ‖x + z‖ ≤ ‖x‖ + ‖z‖ := norm_add_le x z
            exact ⟨mem_ball_zero_iff.mpr (by linarith [hm.2]),
              by simp [mem_ball_zero_iff]; linarith [hm.1]⟩
          rw [hsupp (x + z) hnot2, hsupp x hnot1, sub_zero, zero_pow (by decide : 2 ≠ 0)]
      calc
        (∫ x : X, (h (x + z) - h x) ^ 2)
          ≤ ∫ x : X, S'.indicator (fun _ : X => ((18 / w) * ‖z‖) ^ 2) x :=
            integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hdom (.of_forall hpt_x)
        _ = volume.real S' * ((18 / w) * ‖z‖) ^ 2 := by
            rw [integral_indicator hS'_meas, setIntegral_const, smul_eq_mul]
        _ ≤ (81 / R) * w * ((18 / w) * ‖z‖) ^ 2 :=
            mul_le_mul_of_nonneg_right hS'_vol (sq_nonneg _)
        _ = (26244 / R) * (‖z‖ ^ 2 / w) := by field_simp [hw_pos.ne', hRpos.ne']; ring
    have hball_scale : Integrable (Bw.indicator (fun z : X => ‖z‖⁻¹)) volume ∧
        (∫ z : X, Bw.indicator (fun z : X => ‖z‖⁻¹) z) = w ^ 2 * I₁ := by
      have hcomp : Bw.indicator (fun z : X => ‖z‖⁻¹) =
          fun z : X => w⁻¹ * (ball (0 : X) 1).indicator (fun u => ‖u‖⁻¹) (w⁻¹ • z) := by
        funext z
        by_cases hz : z ∈ Bw
        · have hz1 : w⁻¹ • z ∈ ball (0 : X) 1 := by
            rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le)]
            rw [mem_ball_zero_iff] at hz
            rw [inv_mul_lt_iff₀ hw_pos]; linarith
          rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz1, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), mul_inv, inv_inv]
          field_simp [hw_pos.ne']
        · have hz1 : w⁻¹ • z ∉ ball (0 : X) 1 := by
            rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le)]
            rw [mem_ball_zero_iff] at hz
            rw [inv_mul_lt_iff₀ hw_pos]; simpa using hz
          rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz1, mul_zero]
      rw [hcomp]
      refine ⟨(Smooth082.inv_ball_integrable.comp_smul (inv_ne_zero hw_pos.ne')).const_mul w⁻¹, ?_⟩
      rw [integral_const_mul, TF082.swap_scale (inv_pos.mpr hw_pos)]
      dsimp [I₁]
      field_simp [hw_pos.ne']
    have hleA : (∫ z : X, Bw.indicator (TF082.nr 1 h) z) ≤
        (26244 / (R * w)) * (∫ z : X, Bw.indicator (fun z : X => ‖z‖⁻¹) z) := by
      rw [← integral_const_mul]
      refine integral_mono (hnr_int.indicator hBw_meas) (hball_scale.1.const_mul _) fun z => ?_
      by_cases hz : z ∈ Bw
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
        unfold TF082.nr TF082.kernel TF082.inc
        split_ifs with h01
        ·
          have h1 := hinc_z z (mem_ball_zero_iff.mp hz)
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ‖z‖ ^ (-(3 : ℝ)))
          have hsimp : ‖z‖ ^ (-(3 : ℝ)) * ((26244 / R) * (‖z‖ ^ 2 / w)) =
              26244 / (R * w) * ‖z‖⁻¹ := by
            rw [Real.rpow_neg h01.1.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            field_simp [h01.1.ne', hw_pos.ne', hRpos.ne']
          linarith
        · positivity
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero]
    rw [hball_scale.2] at hleA
    have hsimp : (26244 / (R * w)) * (w ^ 2 * I₁) = (26244 * 32 * I₁) * ((1 / (32 * R)) * w) := by
      field_simp [hw_pos.ne', hRpos.ne']
    rw [hsimp] at hleA
    exact hleA.trans (mul_le_mul_of_nonneg_left harea_ge (by positivity))
  -- Piece B: w < ‖z‖ < 1
  have hPieceB : (∫ z : X, Ann.indicator (TF082.nr 1 h) z) ≤
      2 * σ * Real.log (1 / w) * area h + 2 * C_shell * area h := by
    have hAnn_ker := Tf093.annulus_kernel_integral hw_pos (by linarith : w < 1)
    have hB_exp : ∀ z : X, z ∈ Ann →
        TF082.nr 1 h z ≤ 2 * area h * Tf093E.kernel z +
          Tf093E.kernel z * (∫ x : X, (S.indicator (fun _ => (1 : ℝ)) (x + z) * (h x) ^ 2 +
            S.indicator (fun _ => (1 : ℝ)) x * (h (x + z)) ^ 2)) := by
      intro z hz
      have hz01 : 0 < ‖z‖ ∧ ‖z‖ < 1 := ⟨lt_trans hw_pos hz.1, hz.2⟩
      unfold TF082.nr TF082.kernel TF082.inc Tf093E.kernel
      rw [if_pos hz01]
      have hshift : MemLp (fun x : X => h (x + z)) 2 volume :=
        hmem.comp_measurePreserving (measurePreserving_add_right volume z)
      have h1_int : Integrable (fun x : X => S.indicator (fun _ => (1 : ℝ)) (x + z) * (h x) ^ 2) volume := by
        refine hmem.integrable_sq.mono'
          ((measurable_const.indicator hS_meas).comp (measurable_id.add measurable_const)
            |>.aestronglyMeasurable.mul hmem.integrable_sq.aestronglyMeasurable) (.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          (sq_nonneg _))]
        exact mul_le_of_le_one_left (sq_nonneg _) (by
          by_cases hm : x + z ∈ S <;> simp [Set.indicator, hm])
      have h2_int : Integrable (fun x : X => S.indicator (fun _ => (1 : ℝ)) x * (h (x + z)) ^ 2) volume := by
        refine hshift.integrable_sq.mono'
          ((measurable_const.indicator hS_meas).aestronglyMeasurable.mul
            hshift.integrable_sq.aestronglyMeasurable) (.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          (sq_nonneg _))]
        exact mul_le_of_le_one_left (sq_nonneg _) (by
          by_cases hm : x ∈ S <;> simp [Set.indicator, hm])
      have hpt_x : ∀ x : X, (h (x + z) - h x) ^ 2 ≤
          ((h (x + z)) ^ 2 + (h x) ^ 2) +
            (S.indicator (fun _ => (1 : ℝ)) (x + z) * (h x) ^ 2 +
             S.indicator (fun _ => (1 : ℝ)) x * (h (x + z)) ^ 2) := by
        intro x
        by_cases hx1 : x ∈ S
        · by_cases hx2 : x + z ∈ S
          · rw [Set.indicator_of_mem hx1, Set.indicator_of_mem hx2, one_mul, one_mul]
            nlinarith [sq_nonneg (h (x + z) + h x)]
          · rw [hsupp (x + z) hx2, Set.indicator_of_mem hx1, Set.indicator_of_notMem hx2]
            nlinarith [sq_nonneg (h x)]
        · rw [hsupp x hx1, Set.indicator_of_notMem hx1]
          have hnn : 0 ≤ S.indicator (fun _ => (1 : ℝ)) (x + z) :=
            Set.indicator_nonneg (fun _ _ => zero_le_one) _
          nlinarith [sq_nonneg (h (x + z))]
      have hLHS_int : Integrable (fun x : X => (h (x + z) - h x) ^ 2) volume :=
        (hshift.sub hmem).integrable_sq
      have hR1_int : Integrable (fun x : X => (h (x + z)) ^ 2 + (h x) ^ 2) volume :=
        hshift.integrable_sq.add hmem.integrable_sq
      have hR2_int : Integrable (fun x : X =>
          S.indicator (fun _ => (1 : ℝ)) (x + z) * (h x) ^ 2 +
          S.indicator (fun _ => (1 : ℝ)) x * (h (x + z)) ^ 2) volume :=
        h1_int.add h2_int
      have hR12_int : Integrable (fun x : X =>
          ((h (x + z)) ^ 2 + (h x) ^ 2) +
            (S.indicator (fun _ => (1 : ℝ)) (x + z) * (h x) ^ 2 +
             S.indicator (fun _ => (1 : ℝ)) x * (h (x + z)) ^ 2)) volume :=
        hR1_int.add hR2_int
      have hint_x := integral_mono hLHS_int hR12_int hpt_x
      rw [integral_add hR1_int hR2_int,
        integral_add hshift.integrable_sq hmem.integrable_sq,
        integral_add_right_eq_self (fun x => (h x) ^ 2) z] at hint_x
      have hmul := mul_le_mul_of_nonneg_left hint_x (by positivity : 0 ≤ ‖z‖ ^ (-(3 : ℝ)))
      have harea_eq : (∫ x : X, (h x) ^ 2) = area h := rfl
      rw [harea_eq] at hmul
      linarith
    -- Define the Fubini cross term G(z) = 1_Ann(z) * ‖z‖^(-3) * ∫ x, 1_S(x+z) * (h x)^2
    let fCross : X × X → ℝ := fun p =>
      Ann.indicator Tf093E.kernel p.2 * (S.indicator (fun _ => (1 : ℝ)) (p.1 + p.2) * (h p.1) ^ 2)
    have hfCross_meas : AEStronglyMeasurable fCross (volume.prod volume) := by
      have h1 : AEStronglyMeasurable (fun p : X × X => Ann.indicator Tf093E.kernel p.2)
          (volume.prod volume) :=
        ((measurable_norm.pow_const _).indicator hAnn_meas).aestronglyMeasurable.comp_snd
      have h2 : AEStronglyMeasurable (fun p : X × X => S.indicator (fun _ => (1 : ℝ)) (p.1 + p.2))
          (volume.prod volume) :=
        ((measurable_const.indicator hS_meas).comp (measurable_fst.add measurable_snd)).aestronglyMeasurable
      have h3 : AEStronglyMeasurable (fun p : X × X => (h p.1) ^ 2) (volume.prod volume) :=
        hmem.integrable_sq.aestronglyMeasurable.comp_fst
      exact h1.mul (h2.mul h3)
    have hfCross_int : Integrable fCross (volume.prod volume) := by
      have hdom : Integrable (fun p : X × X => (h p.1) ^ 2 * Ann.indicator Tf093E.kernel p.2)
          (volume.prod volume) := hmem.integrable_sq.mul_prod hAnn_ker.1
      refine hdom.mono' hfCross_meas (.of_forall fun p => ?_)
      dsimp [fCross]
      have hnn : 0 ≤ Ann.indicator Tf093E.kernel p.2 *
          (S.indicator (fun _ => (1 : ℝ)) (p.1 + p.2) * (h p.1) ^ 2) :=
        mul_nonneg (Set.indicator_nonneg (fun _ _ => by unfold Tf093E.kernel; positivity) _)
          (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _))
      rw [abs_of_nonneg hnn]
      have h1 : S.indicator (fun _ => (1 : ℝ)) (p.1 + p.2) ≤ 1 := by
        by_cases hm : p.1 + p.2 ∈ S <;> simp [Set.indicator, hm]
      have hk_nn : 0 ≤ Ann.indicator Tf093E.kernel p.2 :=
        Set.indicator_nonneg (fun _ _ => by unfold Tf093E.kernel; positivity) p.2
      have h2 : S.indicator (fun _ => (1 : ℝ)) (p.1 + p.2) * (h p.1) ^ 2 ≤ (h p.1) ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) h1
      have h3 := mul_le_mul_of_nonneg_left h2 hk_nn
      linarith [show Ann.indicator Tf093E.kernel p.2 * (h p.1) ^ 2 =
        (h p.1) ^ 2 * Ann.indicator Tf093E.kernel p.2 by ring]
    have hfCross_le : (∫ p : X × X, fCross p ∂(volume.prod volume)) ≤ C_shell * area h := by
      rw [integral_prod _ hfCross_int]
      have hinner : ∀ x : X, (∫ z : X, fCross (x, z)) ≤ C_shell * (h x) ^ 2 := by
        intro x
        dsimp [fCross]
        by_cases hxS : x ∈ S
        · have heq : (fun z : X => Ann.indicator Tf093E.kernel z *
              (S.indicator (fun _ => (1 : ℝ)) (x + z) * (h x) ^ 2)) =
              fun z : X => (h x) ^ 2 *
                ({y : X | y ∈ S ∧ w < ‖y - x‖ ∧ ‖y - x‖ < 1}.indicator
                  (fun y => ‖y - x‖ ^ (-(3 : ℝ))) (x + z)) := by
            funext z
            by_cases hzA : z ∈ Ann
            · by_cases hxz : x + z ∈ S
              · have hm : x + z ∈ {y : X | y ∈ S ∧ w < ‖y - x‖ ∧ ‖y - x‖ < 1} :=
                  ⟨hxz, by simpa [add_sub_cancel_left] using hzA.1,
                    by simpa [add_sub_cancel_left] using hzA.2⟩
                rw [Set.indicator_of_mem hzA, Set.indicator_of_mem hxz, Set.indicator_of_mem hm]
                unfold Tf093E.kernel; simp [add_sub_cancel_left]; ring
              · have hnm : x + z ∉ {y : X | y ∈ S ∧ w < ‖y - x‖ ∧ ‖y - x‖ < 1} :=
                  fun hm => hxz hm.1
                rw [Set.indicator_of_notMem hxz, Set.indicator_of_notMem hnm]; ring
            · have hnm : x + z ∉ {y : X | y ∈ S ∧ w < ‖y - x‖ ∧ ‖y - x‖ < 1} := by
                intro hm; exact hzA ⟨by simpa [add_sub_cancel_left] using hm.2.1,
                  by simpa [add_sub_cancel_left] using hm.2.2⟩
              rw [Set.indicator_of_notMem hzA, Set.indicator_of_notMem hnm]; ring
          rw [heq, integral_const_mul, integral_add_left_eq_self]
          have hsh := shell_kernel_integral_le hrb hrba hra hw_R16 hxS
          have hC_ge : 1024 + (16 / R) ^ 3 * (12 / R) * w ≤ C_shell := by
            dsimp [C_shell]
            have hm := mul_le_mul_of_nonneg_left hw_R16.le
              (by positivity : 0 ≤ (16 / R) ^ 3 * (12 / R))
            linarith
          have hm := mul_le_mul_of_nonneg_left (hsh.trans hC_ge) (sq_nonneg (h x))
          linarith
        · rw [hsupp x hxS]
          simp
      have hint_inner : Integrable (fun x : X => ∫ z : X, fCross (x, z)) volume :=
        hfCross_int.integral_prod_left
      calc
        (∫ x : X, ∫ z : X, fCross (x, z)) ≤ ∫ x : X, C_shell * (h x) ^ 2 :=
          integral_mono hint_inner (hmem.integrable_sq.const_mul C_shell) hinner
        _ = C_shell * area h := integral_const_mul _ _
    have hsymm : (∫ z : X, Ann.indicator Tf093E.kernel z *
        (∫ x : X, S.indicator (fun _ => (1 : ℝ)) x * (h (x + z)) ^ 2)) =
        ∫ z : X, Ann.indicator Tf093E.kernel z *
          (∫ x : X, S.indicator (fun _ => (1 : ℝ)) (x + z) * (h x) ^ 2) := by
      have h1 : ∀ z : X, (∫ x : X, S.indicator (fun _ => (1 : ℝ)) x * (h (x + z)) ^ 2) =
          ∫ y : X, S.indicator (fun _ => (1 : ℝ)) (y + (-z)) * (h y) ^ 2 := by
        intro z
        rw [← integral_add_right_eq_self
          (fun x : X => S.indicator (fun _ => (1 : ℝ)) x * (h (x + z)) ^ 2) (-z)]
        congr 1; funext y; simp
      simp_rw [h1]
      rw [← integral_neg_eq_self (fun z : X => Ann.indicator Tf093E.kernel z *
        (∫ y : X, S.indicator (fun _ => (1 : ℝ)) (y + (-z)) * (h y) ^ 2))]
      congr 1; funext z
      have hAnn_neg : (-z ∈ Ann) ↔ (z ∈ Ann) := by simp [Ann]
      have hker_neg : Tf093E.kernel (-z) = Tf093E.kernel z := by simp [Tf093E.kernel]
      simp only [neg_neg]
      by_cases hz : z ∈ Ann
      · rw [Set.indicator_of_mem (hAnn_neg.mpr hz), Set.indicator_of_mem hz, hker_neg]
      · rw [Set.indicator_of_notMem (mt hAnn_neg.mp hz), Set.indicator_of_notMem hz]
    have hRHS_int1 : Integrable (fun z : X => Ann.indicator Tf093E.kernel z *
        (∫ x : X, S.indicator (fun _ => (1 : ℝ)) (x + z) * (h x) ^ 2)) volume := by
      have := hfCross_int.integral_prod_right
      refine this.congr (.of_forall fun z => ?_)
      dsimp [fCross]; rw [integral_const_mul]
    have hRHS_int2 : Integrable (fun z : X => Ann.indicator Tf093E.kernel z *
        (∫ x : X, S.indicator (fun _ => (1 : ℝ)) x * (h (x + z)) ^ 2)) volume := by
      have h1 : (fun z : X => Ann.indicator Tf093E.kernel z *
          (∫ x : X, S.indicator (fun _ => (1 : ℝ)) x * (h (x + z)) ^ 2)) =
          fun z : X => (fun u : X => Ann.indicator Tf093E.kernel u *
            (∫ x : X, S.indicator (fun _ => (1 : ℝ)) (x + u) * (h x) ^ 2)) (-z) := by
        funext z
        have hAnn_neg : (-z ∈ Ann) ↔ (z ∈ Ann) := by simp [Ann]
        have hker_neg : Tf093E.kernel (-z) = Tf093E.kernel z := by simp [Tf093E.kernel]
        have hshift_x : (∫ x : X, S.indicator (fun _ => (1 : ℝ)) x * (h (x + z)) ^ 2) =
            ∫ y : X, S.indicator (fun _ => (1 : ℝ)) (y + -z) * (h y) ^ 2 := by
          rw [← integral_add_right_eq_self
            (fun x : X => S.indicator (fun _ => (1 : ℝ)) x * (h (x + z)) ^ 2) (-z)]
          congr 1; funext y; simp
        rw [hshift_x]
        dsimp only
        by_cases hz : z ∈ Ann
        · rw [Set.indicator_of_mem (hAnn_neg.mpr hz), Set.indicator_of_mem hz, hker_neg]
        · rw [Set.indicator_of_notMem (mt hAnn_neg.mp hz), Set.indicator_of_notMem hz]
      rw [h1]
      exact hRHS_int1.comp_neg
    have hAnn_ker_mul : Integrable (fun z : X => 2 * area h * Ann.indicator Tf093E.kernel z) volume :=
      hAnn_ker.1.const_mul (2 * area h)
    have hRHS_sum : Integrable (fun z : X =>
        Ann.indicator Tf093E.kernel z *
          (∫ x : X, S.indicator (fun _ => (1 : ℝ)) (x + z) * (h x) ^ 2) +
        Ann.indicator Tf093E.kernel z *
          (∫ x : X, S.indicator (fun _ => (1 : ℝ)) x * (h (x + z)) ^ 2)) volume :=
      hRHS_int1.add hRHS_int2
    have hleB : (∫ z : X, Ann.indicator (TF082.nr 1 h) z) ≤
        (∫ z : X, (2 * area h * Ann.indicator Tf093E.kernel z +
          (Ann.indicator Tf093E.kernel z *
            (∫ x : X, S.indicator (fun _ => (1 : ℝ)) (x + z) * (h x) ^ 2) +
           Ann.indicator Tf093E.kernel z *
            (∫ x : X, S.indicator (fun _ => (1 : ℝ)) x * (h (x + z)) ^ 2)))) := by
      refine integral_mono (hnr_int.indicator hAnn_meas)
        (hAnn_ker_mul.add hRHS_sum) fun z => ?_
      by_cases hz : z ∈ Ann
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
        have h1 := hB_exp z hz
        have hshift : MemLp (fun x : X => h (x + z)) 2 volume :=
          hmem.comp_measurePreserving (measurePreserving_add_right volume z)
        have hi1 : Integrable (fun x : X => S.indicator (fun _ => (1 : ℝ)) (x + z) * (h x) ^ 2) volume := by
          refine hmem.integrable_sq.mono'
            (((measurable_const.indicator hS_meas).comp (measurable_id.add measurable_const)).aestronglyMeasurable.mul
              hmem.integrable_sq.aestronglyMeasurable) (.of_forall fun x => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
            (sq_nonneg _))]
          exact mul_le_of_le_one_left (sq_nonneg _) (by by_cases hm : x + z ∈ S <;> simp [Set.indicator, hm])
        have hi2 : Integrable (fun x : X => S.indicator (fun _ => (1 : ℝ)) x * (h (x + z)) ^ 2) volume := by
          refine hshift.integrable_sq.mono'
            ((measurable_const.indicator hS_meas).aestronglyMeasurable.mul
              hshift.integrable_sq.aestronglyMeasurable) (.of_forall fun x => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
            (sq_nonneg _))]
          exact mul_le_of_le_one_left (sq_nonneg _) (by by_cases hm : x ∈ S <;> simp [Set.indicator, hm])
        rw [integral_add hi1 hi2, mul_add] at h1
        exact h1
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]; ring_nf; exact le_rfl
    rw [integral_add hAnn_ker_mul hRHS_sum,
      integral_add hRHS_int1 hRHS_int2, integral_const_mul, hAnn_ker.2, hsymm] at hleB
    have hFub : (∫ z : X, Ann.indicator Tf093E.kernel z *
        (∫ x : X, S.indicator (fun _ => (1 : ℝ)) (x + z) * (h x) ^ 2)) =
        ∫ p : X × X, fCross p ∂(volume.prod volume) := by
      rw [integral_prod_symm _ hfCross_int]
      congr 1; funext z; dsimp [fCross]; rw [integral_const_mul]
    rw [hFub] at hleB
    linarith
  -- Far term: |(∫ z, fr 1 h z) / σ| ≤ C_far * area h
  have hFar : |∫ z : X, if 1 < ‖z‖ then ‖z‖ ^ (-(3 : ℝ)) * (∫ x : X, h x * h (x + z)) else 0| ≤
      volume.real (ball (0 : X) (max 1 (4 * R))) * area h := by
    let BigB : Set X := ball (0 : X) (max 1 (4 * R))
    have hdom : Integrable (BigB.indicator (fun _ : X => area h)) volume :=
      (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
    have hfr_int : Integrable (fun z : X =>
        if 1 < ‖z‖ then ‖z‖ ^ (-(3 : ℝ)) * (∫ x : X, h x * h (x + z)) else 0) volume := by
      exact TF082.fr_all (f := h) hE
    have hpt_far : ∀ z : X,
        |if 1 < ‖z‖ then ‖z‖ ^ (-(3 : ℝ)) * (∫ x : X, h x * h (x + z)) else 0| ≤
          BigB.indicator (fun _ : X => area h) z := by
      intro z
      by_cases hz1 : 1 < ‖z‖
      · rw [if_pos hz1]
        by_cases hzB : z ∈ BigB
        · rw [Set.indicator_of_mem hzB, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖z‖ ^ (-(3 : ℝ)))]
          have hk1 : ‖z‖ ^ (-(3 : ℝ)) ≤ 1 := by
            rw [Real.rpow_neg (by linarith), inv_le_one₀ (by positivity)]
            exact Real.one_le_rpow hz1.le (by norm_num)
          have hshift : MemLp (fun x : X => h (x + z)) 2 volume :=
            hmem.comp_measurePreserving (measurePreserving_add_right volume z)
          have hCS := Tf095.integral_mul_le_sqrt_mul_sqrt hmem hshift
          rw [integral_add_right_eq_self (fun x => (h x) ^ 2) z,
            Real.mul_self_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hCS
          have hab := le_trans abs_integral_le_integral_abs hCS
          calc
            ‖z‖ ^ (-(3 : ℝ)) * |∫ x : X, h x * h (x + z)|
              ≤ 1 * area h := mul_le_mul hk1 hab (abs_nonneg _) zero_le_one
            _ = area h := one_mul _
        · rw [Set.indicator_of_notMem hzB]
          have hz_ge : 4 * R ≤ ‖z‖ := le_trans (le_max_right 1 (4 * R))
            (not_lt.mp (mt mem_ball_zero_iff.mpr hzB))
          have hzero : (∫ x : X, h x * h (x + z)) = 0 := by
            have hpt0 : ∀ x : X, h x * h (x + z) = 0 := by
              intro x
              by_cases hxS : x ∈ S
              · have hxz : x + z ∉ S := by
                  intro hm
                  have htri : ‖z‖ ≤ ‖x + z‖ + ‖x‖ := by
                    have := norm_sub_le (x + z) x; rwa [add_sub_cancel_left] at this
                  linarith [hxS.2, hm.2]
                rw [hsupp (x + z) hxz, mul_zero]
              · rw [hsupp x hxS, zero_mul]
            simp_rw [hpt0, integral_zero]
          rw [hzero, mul_zero, abs_zero]
      · rw [if_neg hz1, abs_zero]
        exact Set.indicator_nonneg (fun _ _ => harea_pos.le) z
    calc
      |∫ z : X, if 1 < ‖z‖ then ‖z‖ ^ (-(3 : ℝ)) * (∫ x : X, h x * h (x + z)) else 0|
        ≤ ∫ z : X, |if 1 < ‖z‖ then ‖z‖ ^ (-(3 : ℝ)) * (∫ x : X, h x * h (x + z)) else 0| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z : X, BigB.indicator (fun _ : X => area h) z :=
          integral_mono hfr_int.abs hdom hpt_far
      _ = volume.real BigB * area h := by
          rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul]
  -- Assemble -J h
  have hH_le : (H h).toReal / (2 * σ) ≤ area h * (Real.log (1 / w) + C_nearA + C_nearB) := by
    rw [hH_val, hnr_split]
    have hsum : (∫ z : X, Bw.indicator (TF082.nr 1 h) z) + (∫ z : X, Ann.indicator (TF082.nr 1 h) z) ≤
        (26244 * 32 * I₁) * area h + (2 * σ * Real.log (1 / w) * area h + 2 * C_shell * area h) :=
      by linarith [hPieceA, hPieceB]
    have hdiv := div_le_div_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ 2 * σ)
    have hsimp : ((26244 * 32 * I₁) * area h +
        (2 * σ * Real.log (1 / w) * area h + 2 * C_shell * area h)) / (2 * σ) =
        area h * (Real.log (1 / w) + C_nearA + C_nearB) := by
      dsimp [C_nearA, C_nearB]
      field_simp [hσpos.ne']
      ring
    linarith
  have hJ_unfold : -J h = -κ * area h + (H h).toReal / (2 * σ) -
      (∫ z : X, if 1 < ‖z‖ then ‖z‖ ^ (-(3 : ℝ)) * (∫ x : X, h x * h (x + z)) else 0) / σ := by
    unfold J Tf095.J Tf093.J; ring
  change -J h ≤ area h * (Real.log (1 / w) + C_J)
  rw [hJ_unfold]
  have hκ_le : -κ * area h ≤ |κ| * area h :=
    mul_le_mul_of_nonneg_right (neg_le_abs κ) harea_pos.le
  have hfar_le : -(∫ z : X, if 1 < ‖z‖ then ‖z‖ ^ (-(3 : ℝ)) * (∫ x : X, h x * h (x + z)) else 0) / σ ≤
      C_far * area h := by
    have h1 := neg_le_abs (∫ z : X, if 1 < ‖z‖ then ‖z‖ ^ (-(3 : ℝ)) * (∫ x : X, h x * h (x + z)) else 0)
    have h2 := div_le_div_of_nonneg_right (h1.trans hFar) hσpos.le
    dsimp [C_far]; linarith [show (volume.real (ball (0 : X) (max 1 (4 * R))) * area h) / σ =
      volume.real (ball (0 : X) (max 1 (4 * R))) / σ * area h by ring]
  have hneg_div : -((∫ z : X, if 1 < ‖z‖ then ‖z‖ ^ (-(3 : ℝ)) * (∫ x : X, h x * h (x + z)) else 0) / σ) =
      -(∫ z : X, if 1 < ‖z‖ then ‖z‖ ^ (-(3 : ℝ)) * (∫ x : X, h x * h (x + z)) else 0) / σ :=
    (neg_div _ _).symm
  dsimp [C_J]
  nlinarith [hneg_div, harea_pos, hH_le, hκ_le, hfar_le]


end Tf098

end
