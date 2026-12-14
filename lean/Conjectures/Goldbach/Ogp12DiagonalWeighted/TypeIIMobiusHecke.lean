import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYSignedUniform
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMIdealConvolution

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open NumberField Complex Filter Topology Finset
open CMGold MaynardIdealAnalytic MaynardRiesz MaynardHeckeBoundary MaynardFiniteRay MaynardClassChar
open OAI.LargePrimeGaps
open scoped Classical nonZeroDivisors

noncomputable section

/-! ### Section 1: Inverse-L Riesz bounds -/

def invRiesz (f : ℂ → ℂ) (s : ℂ) : ℂ := (f s)⁻¹ / (s * (s + 1))

def principalInvRiesz (K : Type) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  ((s - 1) / poleRemoved K s) / (s * (s + 1))

private lemma invRiesz_local {f : ℂ → ℂ} {z : ℂ} {r m M : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1 / 4) (hm : 0 < m) (hM : 0 ≤ M) (hz : 1 ≤ z.re)
    (hf : ∀ w ∈ Metric.closedBall z r, AnalyticAt ℂ f w)
    (hb : ∀ w ∈ Metric.closedBall z r, ‖deriv f w‖ ≤ M)
    (hl : m ≤ ‖f z‖) (hMr : M * r ≤ m / 2) :
    (∀ w ∈ Metric.closedBall z r, f w ≠ 0) ∧
      DiffContOnCl ℂ (invRiesz f) (Metric.ball z r) ∧
      ∀ w ∈ Metric.closedBall z r, ‖invRiesz f w‖ ≤ (32 / m) / (|z.im| + 2) ^ 2 := by
  have hmem : z ∈ Metric.closedBall z r := Metric.mem_closedBall_self hr.le
  have hlo (w : ℂ) (hw : w ∈ Metric.closedBall z r) : m / 2 ≤ ‖f w‖ := by
    have hd := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hf w hw).differentiableAt) hb (convex_closedBall z r) hw hmem
    have hdist : ‖z - w‖ ≤ r := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hw
    have hd' := hd.trans (mul_le_mul_of_nonneg_left hdist hM)
    have ht := norm_add_le (f z - f w) (f w)
    rw [sub_add_cancel] at ht
    linarith
  have hne (w : ℂ) (hw : w ∈ Metric.closedBall z r) : f w ≠ 0 :=
    norm_pos_iff.mp ((by positivity : 0 < m / 2).trans_le (hlo w hw))
  refine ⟨hne, ?_, ?_⟩
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    intro w hw
    obtain ⟨hw0, hw1, _⟩ := near_line_denominator hz hr1 hw
    exact (((hf w hw).inv (hne w hw)).div
      (analyticAt_id.mul (analyticAt_id.add analyticAt_const))
      (mul_ne_zero hw0 hw1)).differentiableWithinAt
  · intro w hw
    obtain ⟨hw0, hw1, hden⟩ := near_line_denominator hz hr1 hw
    have hnorm : 0 < ‖w‖ * ‖w + 1‖ := mul_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hw1)
    have hb0 : ‖f w‖⁻¹ ≤ 2 / m := by
      rw [inv_eq_one_div]
      exact (div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < m / 2) (hlo w hw)).trans_eq
        (by field_simp)
    have hb1 : 1 / (‖w‖ * ‖w + 1‖) ≤ 16 / (|z.im| + 2) ^ 2 := by
      apply (div_le_div_iff₀ hnorm (by positivity)).mpr
      nlinarith
    simp only [invRiesz, norm_div, norm_inv, norm_mul]
    calc
      _ = ‖f w‖⁻¹ * (1 / (‖w‖ * ‖w + 1‖)) := by ring
      _ ≤ (2 / m) * (16 / (|z.im| + 2) ^ 2) := mul_le_mul hb0 hb1 (by positivity) (by positivity)
      _ = _ := by ring

private lemma invRiesz_power_bound {f : ℂ → ℂ} {z : ℂ} {P c K d : ℝ} (n : ℕ)
    (hP : 1 ≤ P) (hc : 0 < c) (hK : 0 < K) (hd : 0 < d)
    (hd1 : d ≤ 1 / 4) (hKd : K * d ≤ c / 2) (hz : 1 ≤ z.re)
    (hf : ∀ w ∈ Metric.closedBall z (d / P ^ 2), AnalyticAt ℂ f w)
    (hb : ∀ w ∈ Metric.closedBall z (d / P ^ 2), ‖deriv f w‖ ≤ K * P)
    (hl : c / P ≤ ‖f z‖) :
    ‖iteratedDeriv n (invRiesz f) z‖ ≤
      ((n.factorial : ℝ) * (32 / c) / d ^ n) * P ^ (2 * n + 2) / (|z.im| + 2) ^ 2 := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hr : 0 < d / P ^ 2 := by positivity
  have hr1 : d / P ^ 2 ≤ 1 / 4 := (div_le_self hd.le (one_le_pow₀ hP)).trans hd1
  have hMr : (K * P) * (d / P ^ 2) ≤ (c / P) / 2 := by
    have he : (K * P) * (d / P ^ 2) = (K * d) / P := by field_simp
    rw [he, div_div, mul_comm P 2, ← div_div]
    exact div_le_div_of_nonneg_right hKd hP0.le
  have hh := invRiesz_local hr hr1 (by positivity : 0 < c / P) (by positivity : 0 ≤ K * P)
    hz hf hb hl hMr
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hh.2.1
    (fun w hw => hh.2.2 w (Metric.sphere_subset_closedBall hw))
  refine hcauchy.trans ?_
  have heq : (n.factorial : ℝ) * (32 / (c / P) / (|z.im| + 2) ^ 2) / (d / P ^ 2) ^ n =
      ((n.factorial : ℝ) * (32 / c) / d ^ n) * P ^ (2 * n + 1) / (|z.im| + 2) ^ 2 := by
    rw [div_pow, ← pow_mul, mul_comm 2 n, pow_succ]
    field_simp; ring
  rw [heq]
  have hPpow : P ^ (2 * n + 1) ≤ P ^ (2 * n + 2) :=
    pow_le_pow_right₀ hP (by omega)
  gcongr

private theorem invRiesz_power_budget (n : ℕ) {E D T : ℝ} (hE : 0 < E) (hD : 1 ≤ D) (hT : 1 ≤ T) :
    let ε := min E (1 / 2) / ((2 * n + 2 : ℕ) : ℝ)
    0 < ε ∧ ε ≤ 1 ∧ ((D * T) ^ ε) ^ (2 * n + 2) / T ^ 2 ≤ D ^ E * T ^ (-(3 / 2 : ℝ)) := by
  intro ε
  have hd : 0 < D := zero_lt_one.trans_le hD
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hε : 0 < ε := by unfold ε; positivity
  have hv : ε ≤ 1 := by
    unfold ε
    rw [div_le_one (by positivity)]
    exact (min_le_right ..).trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
  refine ⟨hε, hv, ?_⟩
  rw [← Real.rpow_mul_natCast (mul_pos hd ht).le,
    show ε * ((2 * n + 2 : ℕ) : ℝ) = min E (1 / 2) by unfold ε; field_simp,
    Real.mul_rpow hd.le ht.le, mul_div_assoc]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hD (min_le_left ..))
    ((div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hT (min_le_right ..))
      (sq_nonneg _)).trans_eq (by rw [← Real.rpow_natCast T 2, ← Real.rpow_sub ht]; norm_num))
    (by positivity) (by positivity)

theorem invRiesz_of_uniform_strip (K : Type) [Field K] [NumberField K] {δ : ℝ}
    (hδ : 0 < δ) (hu : δ ≤ 1 / 2)
    {P : ℝ → (Ideal (𝓞 K) →*₀ ℂ) → Prop} (H : UniformStrip δ P)
    {E : ℝ} (hE : 0 < E) (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (D : ℝ) (ξ : Ideal (𝓞 K) →*₀ ℂ), P D ξ →
      ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      ‖iteratedDeriv n (invRiesz (qLFunction ξ)) ((σ : ℂ) + I * t)‖ ≤
        A * D ^ E * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
  let ε := min E (1 / 2) / ((2 * n + 2 : ℕ) : ℝ)
  obtain ⟨hε, hε', _⟩ := invRiesz_power_budget n hE le_rfl le_rfl
  obtain ⟨c, hc, hlo⟩ := H.lower ε hε hε'
  obtain ⟨U, v, hU, hv, hup⟩ := deriv_qLFunction_norm_small_power K hδ hu hε hε'
  let B := U * (3 : ℝ) ^ ε
  have hB : 0 < B := by unfold B; positivity
  let r := min (min (1 / 4 : ℝ) (min δ v / 4)) (c / (2 * B))
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 / 4 := (min_le_left ..).trans (min_le_left ..)
  have hr2 : r ≤ min δ v / 4 := (min_le_left ..).trans (min_le_right ..)
  have hBr : B * r ≤ c / 2 := by
    have hr' : r ≤ c / (2 * B) := min_le_right ..
    exact (mul_le_mul_of_nonneg_left hr' hB.le).trans_eq (by field_simp)
  let A := (n.factorial : ℝ) * (32 / c) / r ^ n
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A, hA, fun D ξ h σ t hσ huσ => ?_⟩
  let T := |t| + 2
  let Q := (D * T) ^ ε
  have hT : 1 ≤ T := by unfold T; linarith [abs_nonneg t]
  obtain ⟨hD, hξ, hb⟩ := H.bounds D ξ h
  have hD0 := zero_lt_one.trans_le hD
  have hDT := one_le_mul_of_one_le_of_one_le hD hT
  have hQ : 1 ≤ Q := Real.one_le_rpow hDT hε.le
  have hg (w : ℂ) (hw : w ∈ Metric.closedBall ((σ : ℂ) + I * t) (r / Q ^ 2)) :
      AnalyticAt ℂ (qLFunction ξ) w ∧ ‖deriv (qLFunction ξ) w‖ ≤ B * Q := by
    obtain ⟨hre, hw'⟩ := near_strip_geometry hσ huσ hQ hr.le hr1 hr2 hw
    refine ⟨qLFunction_analyticAt hδ hu hD hb (by linarith only [hre, hδ, min_le_left δ v]), ?_⟩
    have hbase : D * (‖w‖ + 2) ≤ 3 * (D * T) :=
      (mul_le_mul_of_nonneg_left hw' hD0.le).trans_eq (by unfold T; ring)
    have hvw : 1 - v ≤ w.re := by linarith only [hre, hv, min_le_right δ v]
    apply (hup ξ hξ hD hb w hvw).2.trans
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase hε.le) hU.le).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (zero_le_one.trans hDT), ← mul_assoc]
  have hlow : c / Q ≤ ‖qLFunction ξ ((σ : ℂ) + I * t)‖ := hlo _ _ h σ t hσ huσ
  have hbound := invRiesz_power_bound n hQ hc hB hr hr1 hBr
    (by simpa using hσ : 1 ≤ ((σ : ℂ) + I * t).re)
    (fun w hw => (hg w hw).1) (fun w hw => (hg w hw).2) hlow
  rw [show ((σ : ℂ) + I * t).im = t by simp] at hbound
  apply hbound.trans
  rw [mul_div_assoc, mul_assoc A]
  exact mul_le_mul_of_nonneg_left (invRiesz_power_budget n hE hD hT).2.2 hA.le

theorem principalInvRiesz_strip_decay (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      ‖iteratedDeriv n (principalInvRiesz K) ((σ : ℂ) + I * t)‖ ≤
        A * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
  let ε : ℝ := 1 / (2 * ((2 * n + 2 : ℕ) : ℝ))
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : ε ≤ 1 := by
    unfold ε
    rw [div_le_one (by positivity)]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨B, η, hB, hη, hg⟩ := pole_strip_growth K hε hε'
  obtain ⟨c, hc, hlo⟩ := pole_strip_lower K hε hε'
  let r := min (min (1 / 4 : ℝ) (η / 4)) (c / (2 * B))
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 / 4 := (min_le_left ..).trans (min_le_left ..)
  have hr2 : r ≤ η / 4 := (min_le_left ..).trans (min_le_right ..)
  have hBr : B * r ≤ c / 2 := by
    have hr' : r ≤ c / (2 * B) := min_le_right ..
    exact (mul_le_mul_of_nonneg_left hr' hB.le).trans_eq (by field_simp)
  let A := (n.factorial : ℝ) * (96 / c) / r ^ n
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A, hA, fun σ t hσ huσ => ?_⟩
  let z : ℂ := (σ : ℂ) + I * t
  let T : ℝ := |t| + 2
  let Q : ℝ := T ^ ε
  have hT : 1 ≤ T := by unfold T; linarith [abs_nonneg t]
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hQ : 1 ≤ Q := Real.one_le_rpow hT hε.le
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have hrad : 0 < r / Q ^ 2 := by positivity
  have hrad1 : r / Q ^ 2 ≤ 1 / 4 := (div_le_self hr.le (one_le_pow₀ hQ)).trans hr1
  have hzre : 1 ≤ z.re := by simpa [z] using hσ
  have hzim : z.im = t := by simp [z]
  have hgeom (w : ℂ) (hw : w ∈ Metric.closedBall z (r / Q ^ 2)) :
      1 - η ≤ w.re ∧ ‖w‖ + 2 ≤ 3 * T := by
    have h := near_strip_geometry hσ huσ hQ hr.le hr1 hr2 hw
    exact ⟨by linarith only [h.1, hη], h.2⟩
  have hana (w : ℂ) (hw : w ∈ Metric.closedBall z (r / Q ^ 2)) :
      AnalyticAt ℂ (poleRemoved K) w := (hg w (hgeom w hw).1).1
  have hder (w : ℂ) (hw : w ∈ Metric.closedBall z (r / Q ^ 2)) :
      ‖deriv (poleRemoved K) w‖ ≤ B * T * Q := by
    have hw4 : ‖w‖ + 2 ≤ 4 * T := (hgeom w hw).2.trans (by linarith)
    exact ((hg w (hgeom w hw).1).2 t hw4).1
  have hlow_w (w : ℂ) (hw : w ∈ Metric.closedBall z (r / Q ^ 2)) :
      c * T / (2 * Q) ≤ ‖poleRemoved K w‖ := by
    have hmem : z ∈ Metric.closedBall z (r / Q ^ 2) := Metric.mem_closedBall_self hrad.le
    have hd := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hana w hw).differentiableAt) hder (convex_closedBall z (r / Q ^ 2)) hw hmem
    have hdist : ‖z - w‖ ≤ r / Q ^ 2 := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hw
    have hd' : ‖poleRemoved K z - poleRemoved K w‖ ≤ (B * T * Q) * (r / Q ^ 2) :=
      hd.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
    have hbd : (B * T * Q) * (r / Q ^ 2) ≤ c * T / (2 * Q) := by
      have he : (B * T * Q) * (r / Q ^ 2) = (B * r) * (T / Q) := by field_simp
      rw [he]
      have hhe : c * T / (2 * Q) = (c / 2) * (T / Q) := by ring
      rw [hhe]
      exact mul_le_mul_of_nonneg_right hBr (by positivity)
    have ht := norm_add_le (poleRemoved K z - poleRemoved K w) (poleRemoved K w)
    rw [sub_add_cancel] at ht
    have hzlo := hlo σ t hσ huσ
    change c * T / Q ≤ ‖poleRemoved K z‖ at hzlo
    have hhalf : c * T / Q = c * T / (2 * Q) + c * T / (2 * Q) := by ring
    linarith only [hd', hbd, ht, hzlo, hhalf]
  have hne (w : ℂ) (hw : w ∈ Metric.closedBall z (r / Q ^ 2)) : poleRemoved K w ≠ 0 :=
    norm_pos_iff.mp ((by positivity : 0 < c * T / (2 * Q)).trans_le (hlow_w w hw))
  have hdiff : DiffContOnCl ℂ (principalInvRiesz K) (Metric.ball z (r / Q ^ 2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hrad.ne']
    intro w hw
    obtain ⟨hw0, hw1, _⟩ := near_line_denominator hzre hrad1 hw
    exact ((((analyticAt_id.sub analyticAt_const).div (hana w hw) (hne w hw)).div
      (analyticAt_id.mul (analyticAt_id.add analyticAt_const))
      (mul_ne_zero hw0 hw1)).differentiableWithinAt)
  have hball (w : ℂ) (hw : w ∈ Metric.closedBall z (r / Q ^ 2)) :
      ‖principalInvRiesz K w‖ ≤ (96 / c) * Q / T ^ 2 := by
    obtain ⟨hw0, hw1, hden⟩ := near_line_denominator hzre hrad1 hw
    rw [hzim] at hden
    have hwsub : ‖w - 1‖ ≤ 3 * T := by
      have h1 := norm_sub_le w (1 : ℂ)
      rw [norm_one] at h1
      linarith [(hgeom w hw).2]
    have hnorm : 0 < ‖w‖ * ‖w + 1‖ := mul_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hw1)
    have hq1 : ‖w - 1‖ / ‖poleRemoved K w‖ ≤ (6 / c) * Q := by
      refine (div_le_div₀ (by positivity) hwsub (by positivity) (hlow_w w hw)).trans_eq ?_
      field_simp; ring
    have hq2 : 1 / (‖w‖ * ‖w + 1‖) ≤ 16 / T ^ 2 := by
      apply (div_le_div_iff₀ hnorm (by positivity)).mpr
      nlinarith
    simp only [principalInvRiesz, norm_div, norm_mul]
    calc
      _ = (‖w - 1‖ / ‖poleRemoved K w‖) * (1 / (‖w‖ * ‖w + 1‖)) := by ring
      _ ≤ ((6 / c) * Q) * (16 / T ^ 2) := mul_le_mul hq1 hq2 (by positivity) (by positivity)
      _ = _ := by ring
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hrad hdiff
    (fun w hw => hball w (Metric.sphere_subset_closedBall hw))
  refine hcauchy.trans ?_
  have heq : (n.factorial : ℝ) * ((96 / c) * Q / T ^ 2) / (r / Q ^ 2) ^ n =
      A * (Q ^ (2 * n + 1) / T ^ 2) := by
    unfold A
    rw [div_pow, ← pow_mul, mul_comm 2 n, pow_succ]
    field_simp; ring
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ hA.le
  have hQpow : Q ^ (2 * n + 1) ≤ Q ^ (2 * n + 2) := pow_le_pow_right₀ hQ (by omega)
  calc
    Q ^ (2 * n + 1) / T ^ 2 ≤ Q ^ (2 * n + 2) / T ^ 2 := by gcongr
    _ = T ^ (-(3 / 2 : ℝ)) := by
      unfold Q
      rw [← Real.rpow_mul_natCast hT0.le,
        show ε * ((2 * n + 2 : ℕ) : ℝ) = 1 / 2 by unfold ε; field_simp,
        ← Real.rpow_natCast T 2, ← Real.rpow_sub hT0]
      norm_num

/-! ### Section 2: Unsmoothing for coefficients bounded by qRepCount -/

private lemma ideal_rep_unsmooth (K : Type) [Field K] [NumberField K]
    {a : ℕ → ℂ} {G : ℂ → ℂ} {C : ℕ → ℝ} {W A : ℝ}
    (hC : ∀ n, 0 < C n) (hW : 1 ≤ W)
    (hana : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ G s)
    (hb : StripDecay G C W)
    (hsum : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s)
    (hid : PolarSeries a 0 G)
    (ha : ∀ n, ‖a n‖ ≤ (qRepCount K n : ℝ))
    (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop,
      ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n‖ ≤ B * W * x / (Real.log x) ^ A := by
  obtain ⟨δ, C₀, hδ, hδ', hC₀, hcount⟩ := MaynardIdealDesmooth.ideal_count_power_saving K
  let R := dedekindZeta_residue K
  have hR : 0 < R := dedekindZeta_residue_pos K
  let P := prefixConstant C (2 * A)
  have hP : 0 < P := prefixConstant_pos hC (2 * A)
  let B := 8 * (P + 1) + 2 * R + 1
  have hB : 0 < B := by unfold B; positivity
  have hpow_tail : ∀ᶠ x : ℝ in atTop,
      2 * C₀ * (2 * x) ^ (1 - δ) ≤ x / (Real.log x) ^ A := by
    have h0 := (isLittleO_log_rpow_rpow_atTop A hδ).bound
      (show (0 : ℝ) < 1 / (2 * C₀ * (2 : ℝ) ^ (1 - δ)) by positivity)
    filter_upwards [h0, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hx0 : 0 < x := zero_lt_one.trans hx1
    have hl0 : 0 < Real.log x := Real.log_pos hx1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hx
    rw [le_div_iff₀ (by positivity)]
    have h2 : (2 * x) ^ (1 - δ) = (2 : ℝ) ^ (1 - δ) * x ^ (1 - δ) :=
      Real.mul_rpow (by norm_num) hx0.le
    rw [h2]
    have hx' : (2 * C₀ * (2 : ℝ) ^ (1 - δ)) * (Real.log x) ^ A ≤ x ^ δ := by
      have hdiv := (le_div_iff₀ (show (0 : ℝ) < 2 * C₀ * (2 : ℝ) ^ (1 - δ) by positivity)).mp
        (by simpa only [one_div_mul_eq_div] using hx)
      linarith
    calc
      2 * C₀ * ((2 : ℝ) ^ (1 - δ) * x ^ (1 - δ)) * Real.log x ^ A
          = ((2 * C₀ * (2 : ℝ) ^ (1 - δ)) * Real.log x ^ A) * x ^ (1 - δ) := by ring
      _ ≤ x ^ δ * x ^ (1 - δ) := mul_le_mul_of_nonneg_right hx' (by positivity)
      _ = x := by rw [← Real.rpow_add hx0, add_sub_cancel, Real.rpow_one]
  refine ⟨B, hB, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_log_rpow_le_rpow (2 * A) zero_lt_one, hpow_tail] with x hx hL hpow htail
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hL0 : 0 < Real.log x := zero_lt_one.trans_le hL
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  let L := Real.log x
  let h := x / L ^ A
  have hh : 0 < h := by unfold h; positivity
  have hle : h ≤ x := div_le_self hx0.le (Real.one_le_rpow hL hA.le)
  have h1 : 1 ≤ h := by
    rw [show h = x / L ^ A from rfl, le_div_iff₀ (by positivity), one_mul]
    have hA2 : A ≤ 2 * A := by linarith
    exact (Real.rpow_le_rpow_of_exponent_le hL hA2).trans (by simpa only [Real.rpow_one] using hpow)
  have hy_bound (y : ℝ) (hxy : x ≤ y) (hy2 : y ≤ 2 * x) :
      ‖weightedPrefix a y‖ ≤ 4 * (P + 1) * W * x ^ 2 * L ^ (-(2 * A)) := by
    have hly := Real.log_le_log hx0 hxy
    have hy1 := hx1.trans_le hxy
    have hw := weighted_error hC hW hana hb hsum hid (by simp) (2 * A) hy1 (hL.trans hly)
    rw [zero_mul, zero_div, sub_zero] at hw
    have hX : y ≤ 4 * W * x ^ 2 * L ^ (-(2 * A)) := by
      rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv]
      apply (le_div_iff₀ (by positivity)).mpr
      have hp' : L ^ (2 * A) ≤ x := by simpa only [Real.rpow_one] using hpow
      calc
        y * L ^ (2 * A) ≤ (2 * x) * x := mul_le_mul hy2 hp' (by positivity) (by positivity)
        _ ≤ 4 * W * x ^ 2 := by nlinarith [sq_nonneg x]
    have h1' : P * W * y ^ 2 * (Real.log y) ^ (-(2 * A)) ≤
        4 * P * W * x ^ 2 * L ^ (-(2 * A)) := by
      have hlog : (Real.log y) ^ (-(2 * A)) ≤ L ^ (-(2 * A)) :=
        Real.rpow_le_rpow_of_nonpos hL0 hly (by linarith)
      have hy0 : 0 ≤ y := hx0.le.trans hxy
      calc
        P * W * y ^ 2 * (Real.log y) ^ (-(2 * A))
            ≤ P * W * (2 * x) ^ 2 * L ^ (-(2 * A)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hy2 2) (by positivity))
            hlog (Real.rpow_nonneg (hL0.le.trans hly) _) (by positivity)
        _ = 4 * P * W * x ^ 2 * L ^ (-(2 * A)) := by ring
    linarith only [hw, hX, h1']
  have hdiff := weightedPrefix_difference (x := x) hh.le a
  set T := ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ((x + h - (n : ℝ) : ℝ) : ℂ) * a n
  have hT_le : ‖T‖ ≤ h * (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, (qRepCount K n : ℝ)) := by
    calc
      ‖T‖ ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ‖((x + h - (n : ℝ) : ℝ) : ℂ) * a n‖ :=
        norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, h * (qRepCount K n : ℝ) := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
        have hn_gt : x < (n : ℝ) := by
          have : (⌊x⌋₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn1
          linarith [Nat.lt_floor_add_one x]
        have hn_le : (n : ℝ) ≤ x + h := (Nat.le_floor_iff (by linarith)).mp hn2
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        exact mul_le_mul (by linarith) (ha n) (norm_nonneg _) hh.le
      _ = _ := by rw [← mul_sum]
  have hcard_diff : (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, (qRepCount K n : ℝ)) ≤
      2 * R * h + x / L ^ A := by
    have hfl : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_mono (by linarith)
    have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hfl2 : 1 ≤ ⌊x + h⌋₊ := hfl1.trans hfl
    have hsum_eq : (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, (qRepCount K n : ℝ)) =
        ((idealBall K ⌊x + h⌋₊).card : ℝ) - ((idealBall K ⌊x⌋₊).card : ℝ) := by
      have h1_ball : ((idealBall K ⌊x⌋₊).card : ℝ) = ∑ n ∈ Icc 1 ⌊x⌋₊, (qRepCount K n : ℝ) := by
        rw [card_idealBall_eq_sum_qRepCount, Nat.cast_sum]
      have h2_ball : ((idealBall K ⌊x + h⌋₊).card : ℝ) =
          ∑ n ∈ Icc 1 ⌊x + h⌋₊, (qRepCount K n : ℝ) := by
        rw [card_idealBall_eq_sum_qRepCount, Nat.cast_sum]
      rw [h1_ball, h2_ball, show Icc 1 ⌊x + h⌋₊ = Ioc 0 ⌊x + h⌋₊ from Icc_succ_left_eq_Ioc _ _,
        show Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ from Icc_succ_left_eq_Ioc _ _]
      have hunion : Ioc 0 ⌊x + h⌋₊ = Ioc 0 ⌊x⌋₊ ∪ Ioc ⌊x⌋₊ ⌊x + h⌋₊ := by
        ext n; simp only [mem_Ioc, mem_union]; omega
      have hdisj : Disjoint (Ioc 0 ⌊x⌋₊) (Ioc ⌊x⌋₊ ⌊x + h⌋₊) := by
        rw [disjoint_left]; intro n h1' h2'; simp only [mem_Ioc] at h1' h2'; omega
      rw [hunion, sum_union hdisj, add_sub_cancel_left]
    rw [hsum_eq]
    have hc1 := (abs_le.mp (hcount ⌊x⌋₊ hfl1)).1
    have hc2 := (abs_le.mp (hcount ⌊x + h⌋₊ hfl2)).2
    have hfl_diff : (⌊x + h⌋₊ : ℝ) - (⌊x⌋₊ : ℝ) ≤ h + 1 := by
      linarith [Nat.floor_le (by linarith : 0 ≤ x + h), Nat.lt_floor_add_one x]
    have hfl_le1 : ((⌊x⌋₊ : ℝ)) ^ (1 - δ) ≤ (2 * x) ^ (1 - δ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) ((Nat.floor_le hx0.le).trans (by linarith)) (by linarith)
    have hfl_le2 : ((⌊x + h⌋₊ : ℝ)) ^ (1 - δ) ≤ (2 * x) ^ (1 - δ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) ((Nat.floor_le (by linarith)).trans (by linarith))
        (by linarith)
    have hC0_nn : 0 ≤ C₀ := zero_le_one.trans hC₀
    have hmain_step : ((idealBall K ⌊x + h⌋₊).card : ℝ) - ((idealBall K ⌊x⌋₊).card : ℝ) ≤
        R * (h + 1) + 2 * C₀ * (2 * x) ^ (1 - δ) := by
      have hRstep : ((⌊x + h⌋₊ : ℝ) - (⌊x⌋₊ : ℝ)) * R ≤ R * (h + 1) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hfl_diff hR.le
      nlinarith only [hc1, hc2, hfl_le1, hfl_le2, hC0_nn, hRstep]
    linarith only [hmain_step, htail, mul_le_mul_of_nonneg_left h1 hR.le]
  have hmul_bound : h * ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n‖ ≤
      (‖weightedPrefix a (x + h)‖ + ‖weightedPrefix a x‖) + ‖T‖ := by
    have heq : (h : ℂ) * (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n) =
        (weightedPrefix a (x + h) - weightedPrefix a x) - T := by linear_combination -hdiff
    calc
      h * ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n‖ = ‖(h : ℂ) * (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
      _ = ‖(weightedPrefix a (x + h) - weightedPrefix a x) - T‖ := congrArg norm heq
      _ ≤ ‖weightedPrefix a (x + h) - weightedPrefix a x‖ + ‖T‖ := norm_sub_le _ _
      _ ≤ (‖weightedPrefix a (x + h)‖ + ‖weightedPrefix a x‖) + ‖T‖ := by
        exact add_le_add (norm_sub_le _ _) le_rfl
  have hdiv : ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n‖ ≤
      ((‖weightedPrefix a (x + h)‖ + ‖weightedPrefix a x‖) + ‖T‖) / h :=
    (le_div_iff₀ hh).mpr (by linarith only [hmul_bound])
  rw [add_div] at hdiv
  have hterm1 : (‖weightedPrefix a (x + h)‖ + ‖weightedPrefix a x‖) / h ≤
      8 * (P + 1) * W * x / L ^ A := by
    have hw1 := hy_bound (x + h) (by linarith) (by linarith)
    have hw2 := hy_bound x le_rfl (by linarith)
    calc
      (‖weightedPrefix a (x + h)‖ + ‖weightedPrefix a x‖) / h
          ≤ (4 * (P + 1) * W * x ^ 2 * L ^ (-(2 * A)) +
            4 * (P + 1) * W * x ^ 2 * L ^ (-(2 * A))) / h :=
        div_le_div_of_nonneg_right (add_le_add hw1 hw2) hh.le
      _ = 8 * (P + 1) * W * x / L ^ A := by
        unfold h L
        rw [Real.rpow_neg hL0.le, show (2 : ℝ) * A = A + A by ring, Real.rpow_add hL0]
        field_simp; ring
  have hterm2 : ‖T‖ / h ≤ (2 * R + 1) * W * x / L ^ A := by
    have ht1 : ‖T‖ / h ≤ 2 * R * h + x / L ^ A :=
      ((div_le_iff₀ hh).mpr (by rw [mul_comm]; exact hT_le)).trans hcard_diff
    have ht2 : 2 * R * h + x / L ^ A = (2 * R + 1) * x / L ^ A := by unfold h; ring
    rw [ht2] at ht1
    refine ht1.trans ?_
    have hW1 : (2 * R + 1) * x ≤ (2 * R + 1) * W * x := by
      have : 0 ≤ (2 * R + 1) * x := by positivity
      nlinarith
    exact div_le_div_of_nonneg_right hW1 (by positivity)
  refine hdiv.trans ((add_le_add hterm1 hterm2).trans_eq ?_)
  unfold B L
  ring

/-! ### Section 3: Ideal Mobius saving for uniform strips, principal, and class twists -/

lemma norm_qMuCoeff_le {K : Type} [Field K] [NumberField K] {ξ : Ideal (𝓞 K) →*₀ ℂ}
    (hξ : ∀ J, ‖ξ J‖ ≤ 1) (n : ℕ) : ‖qMuCoeff ξ n‖ ≤ (qRepCount K n : ℝ) := by
  unfold qMuCoeff qRepCount
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ J ∈ idealLayer K n, ‖(idealMu J : ℂ) * ξ J‖ ≤ ∑ _J ∈ idealLayer K n, (1 : ℝ) := by
      refine sum_le_sum fun J _ => ?_
      rw [norm_mul, Complex.norm_intCast]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (by exact_mod_cast idealMu_abs_le_one J)).trans (hξ J)
    _ = ((idealLayer K n).card : ℝ) := by simp

lemma LSeries_qMuCoeff_eq_inv {K : Type} [Field K] [NumberField K] {ξ : Ideal (𝓞 K) →*₀ ℂ}
    (hξ : ∀ J, ‖ξ J‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeries (qMuCoeff ξ) s = (qLFunction ξ s)⁻¹ := by
  have h1 := LSeriesSummable_qMuCoeff hξ hs
  have h2 := LSeriesSummable_qDirCoeff hξ hs
  have hmul : LSeries (qMuCoeff ξ) s * LSeries (qDirCoeff ξ) s = 1 := by
    rw [← LSeries_convolution' h1 h2, qMuCoeff_conv_qDirCoeff ξ, LSeries_delta]
    rfl
  rw [qLFunction_eq_LSeries hξ hs]
  exact eq_inv_of_mul_eq_one_left hmul

lemma sum_idealBall_idealMu {K : Type} [Field K] [NumberField K] (ξ : Ideal (𝓞 K) →*₀ ℂ) (N : ℕ) :
    ∑ J ∈ idealBall K N, (idealMu J : ℂ) * ξ J = ∑ n ∈ Finset.Ioc 0 N, qMuCoeff ξ n := by
  rw [sum_idealBall_eq_sum_norm, show Icc 1 N = Ioc 0 N from Icc_succ_left_eq_Ioc _ _]
  rfl

theorem idealMu_saving_of_uniform_strip (K : Type) [Field K] [NumberField K] {δ : ℝ}
    (hδ : 0 < δ) (hu : δ ≤ 1 / 2)
    {P : ℝ → (Ideal (𝓞 K) →*₀ ℂ) → Prop} (H : UniformStrip δ P)
    (E : ℝ) (hE : 0 < E) (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop, ∀ (D : ℝ) (ξ : Ideal (𝓞 K) →*₀ ℂ),
      P D ξ →
      ‖∑ J ∈ idealBall K ⌊x⌋₊, (idealMu J : ℂ) * ξ J‖ ≤ B * D ^ E * x / (Real.log x) ^ A := by
  choose C hC hc using invRiesz_of_uniform_strip K hδ hu H hE
  obtain ⟨δ₀, C₀, hδ₀, hδ₀', hC₀, hcount⟩ := MaynardIdealDesmooth.ideal_count_power_saving K
  let R := dedekindZeta_residue K
  have hR : 0 < R := dedekindZeta_residue_pos K
  let Pconst := prefixConstant C (2 * A)
  have hPconst : 0 < Pconst := prefixConstant_pos hC (2 * A)
  let B := 8 * (Pconst + 1) + 2 * R + 1
  have hB : 0 < B := by unfold B; positivity
  have hpow_tail : ∀ᶠ x : ℝ in atTop,
      2 * C₀ * (2 * x) ^ (1 - δ₀) ≤ x / (Real.log x) ^ A := by
    have h0 := (isLittleO_log_rpow_rpow_atTop A hδ₀).bound
      (show (0 : ℝ) < 1 / (2 * C₀ * (2 : ℝ) ^ (1 - δ₀)) by positivity)
    filter_upwards [h0, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hx0 : 0 < x := zero_lt_one.trans hx1
    have hl0 : 0 < Real.log x := Real.log_pos hx1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hx
    rw [le_div_iff₀ (by positivity)]
    have h2 : (2 * x) ^ (1 - δ₀) = (2 : ℝ) ^ (1 - δ₀) * x ^ (1 - δ₀) :=
      Real.mul_rpow (by norm_num) hx0.le
    rw [h2]
    have hx' : (2 * C₀ * (2 : ℝ) ^ (1 - δ₀)) * (Real.log x) ^ A ≤ x ^ δ₀ := by
      have hdiv := (le_div_iff₀ (show (0 : ℝ) < 2 * C₀ * (2 : ℝ) ^ (1 - δ₀) by positivity)).mp
        (by simpa only [one_div_mul_eq_div] using hx)
      linarith
    calc
      2 * C₀ * ((2 : ℝ) ^ (1 - δ₀) * x ^ (1 - δ₀)) * Real.log x ^ A
          = ((2 * C₀ * (2 : ℝ) ^ (1 - δ₀)) * Real.log x ^ A) * x ^ (1 - δ₀) := by ring
      _ ≤ x ^ δ₀ * x ^ (1 - δ₀) := mul_le_mul_of_nonneg_right hx' (by positivity)
      _ = x := by rw [← Real.rpow_add hx0, add_sub_cancel, Real.rpow_one]
  refine ⟨B, hB, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_log_rpow_le_rpow (2 * A) zero_lt_one, hpow_tail] with x hx hL hpow htail
  intro D ξ hP
  obtain ⟨hD, hξ, hb⟩ := H.bounds D ξ hP
  have hW : 1 ≤ D ^ E := Real.one_le_rpow hD hE.le
  have hline (s : ℂ) (hs : 1 ≤ s.re) : qLFunction ξ s ≠ 0 := by
    obtain ⟨c, hc0, hlo⟩ := H.lower 1 zero_lt_one le_rfl
    have hD0 := zero_lt_one.trans_le hD
    have hpos : 0 < c / (D * (|s.im| + 2)) ^ (1 : ℝ) := by positivity
    rcases le_or_gt s.re 2 with hs2 | hs2
    · have hrep : (s.re : ℂ) + I * s.im = s := by apply Complex.ext <;> simp
      have hl := hlo D ξ hP s.re s.im hs hs2
      rw [hrep] at hl
      exact norm_pos_iff.mp (hpos.trans_le hl)
    · have hs1 : 1 < s.re := by linarith
      intro hz
      have hmul : LSeries (qMuCoeff ξ) s * qLFunction ξ s = 1 := by
        rw [qLFunction_eq_LSeries hξ hs1, ← LSeries_convolution' (LSeriesSummable_qMuCoeff hξ hs1)
          (LSeriesSummable_qDirCoeff hξ hs1), qMuCoeff_conv_qDirCoeff ξ, LSeries_delta]
        rfl
      rw [hz, mul_zero] at hmul
      exact zero_ne_one hmul
  have hana (s : ℂ) (hs : 1 ≤ s.re) : AnalyticAt ℂ (invRiesz (qLFunction ξ)) s := by
    have hs0 := Complex.ne_zero_of_re_pos (zero_lt_one.trans_le hs)
    have hs1 : s + 1 ≠ 0 := Complex.ne_zero_of_re_pos (by rw [add_re, one_re]; linarith)
    exact ((qLFunction_analyticAt hδ hu hD hb (by linarith)).inv (hline s hs)).div
      (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hs0 hs1)
  have hdecay : StripDecay (invRiesz (qLFunction ξ)) C (D ^ E) :=
    fun n σ t hs hs' => hc n D ξ hP σ t hs hs'
  have hpolar : PolarSeries (qMuCoeff ξ) 0 (invRiesz (qLFunction ξ)) := by
    intro s hs
    rw [zero_mul, add_zero, invRiesz, LSeries_qMuCoeff_eq_inv hξ hs]
  rw [sum_idealBall_idealMu]
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hL0 : 0 < Real.log x := zero_lt_one.trans_le hL
  let L := Real.log x
  let h := x / L ^ A
  have hh : 0 < h := by unfold h; positivity
  have hle : h ≤ x := div_le_self hx0.le (Real.one_le_rpow hL hA.le)
  have h1 : 1 ≤ h := by
    rw [show h = x / L ^ A from rfl, le_div_iff₀ (by positivity), one_mul]
    exact (Real.rpow_le_rpow_of_exponent_le hL (by linarith : A ≤ 2 * A)).trans
      (by simpa only [Real.rpow_one] using hpow)
  have hy_bound (y : ℝ) (hxy : x ≤ y) (hy2 : y ≤ 2 * x) :
      ‖weightedPrefix (qMuCoeff ξ) y‖ ≤ 4 * (Pconst + 1) * D ^ E * x ^ 2 * L ^ (-(2 * A)) := by
    have hly := Real.log_le_log hx0 hxy
    have hy1 := hx1.trans_le hxy
    have hw := weighted_error hC hW hana hdecay (fun _ hs => LSeriesSummable_qMuCoeff hξ hs)
      hpolar (by simp) (2 * A) hy1 (hL.trans hly)
    rw [zero_mul, zero_div, sub_zero] at hw
    have hX : y ≤ 4 * D ^ E * x ^ 2 * L ^ (-(2 * A)) := by
      rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv]
      apply (le_div_iff₀ (by positivity)).mpr
      have hp' : L ^ (2 * A) ≤ x := by simpa only [Real.rpow_one] using hpow
      calc
        y * L ^ (2 * A) ≤ (2 * x) * x := mul_le_mul hy2 hp' (by positivity) (by positivity)
        _ ≤ 4 * D ^ E * x ^ 2 := by nlinarith [sq_nonneg x]
    have h1' : Pconst * D ^ E * y ^ 2 * (Real.log y) ^ (-(2 * A)) ≤
        4 * Pconst * D ^ E * x ^ 2 * L ^ (-(2 * A)) := by
      have hlog : (Real.log y) ^ (-(2 * A)) ≤ L ^ (-(2 * A)) :=
        Real.rpow_le_rpow_of_nonpos hL0 hly (by linarith)
      have hy0 : 0 ≤ y := hx0.le.trans hxy
      calc
        Pconst * D ^ E * y ^ 2 * (Real.log y) ^ (-(2 * A))
            ≤ Pconst * D ^ E * (2 * x) ^ 2 * L ^ (-(2 * A)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hy2 2) (by positivity))
            hlog (Real.rpow_nonneg (hL0.le.trans hly) _) (by positivity)
        _ = 4 * Pconst * D ^ E * x ^ 2 * L ^ (-(2 * A)) := by ring
    linarith only [hw, hX, h1']
  have hdiff := weightedPrefix_difference (x := x) hh.le (qMuCoeff ξ)
  set T := ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ((x + h - (n : ℝ) : ℝ) : ℂ) * qMuCoeff ξ n
  have hT_le : ‖T‖ ≤ h * (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, (qRepCount K n : ℝ)) := by
    calc
      ‖T‖ ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ‖((x + h - (n : ℝ) : ℝ) : ℂ) * qMuCoeff ξ n‖ :=
        norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, h * (qRepCount K n : ℝ) := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
        have hn_gt : x < (n : ℝ) := by
          have : (⌊x⌋₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn1
          linarith [Nat.lt_floor_add_one x]
        have hn_le : (n : ℝ) ≤ x + h := (Nat.le_floor_iff (by linarith)).mp hn2
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        exact mul_le_mul (by linarith) (norm_qMuCoeff_le hξ n) (norm_nonneg _) hh.le
      _ = _ := by rw [← mul_sum]
  have hcard_diff : (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, (qRepCount K n : ℝ)) ≤
      2 * R * h + x / L ^ A := by
    have hfl : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_mono (by linarith)
    have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hfl2 : 1 ≤ ⌊x + h⌋₊ := hfl1.trans hfl
    have hsum_eq : (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, (qRepCount K n : ℝ)) =
        ((idealBall K ⌊x + h⌋₊).card : ℝ) - ((idealBall K ⌊x⌋₊).card : ℝ) := by
      have h1_ball : ((idealBall K ⌊x⌋₊).card : ℝ) = ∑ n ∈ Icc 1 ⌊x⌋₊, (qRepCount K n : ℝ) := by
        rw [card_idealBall_eq_sum_qRepCount, Nat.cast_sum]
      have h2_ball : ((idealBall K ⌊x + h⌋₊).card : ℝ) =
          ∑ n ∈ Icc 1 ⌊x + h⌋₊, (qRepCount K n : ℝ) := by
        rw [card_idealBall_eq_sum_qRepCount, Nat.cast_sum]
      rw [h1_ball, h2_ball, show Icc 1 ⌊x + h⌋₊ = Ioc 0 ⌊x + h⌋₊ from Icc_succ_left_eq_Ioc _ _,
        show Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ from Icc_succ_left_eq_Ioc _ _]
      have hunion : Ioc 0 ⌊x + h⌋₊ = Ioc 0 ⌊x⌋₊ ∪ Ioc ⌊x⌋₊ ⌊x + h⌋₊ := by
        ext n; simp only [mem_Ioc, mem_union]; omega
      have hdisj : Disjoint (Ioc 0 ⌊x⌋₊) (Ioc ⌊x⌋₊ ⌊x + h⌋₊) := by
        rw [disjoint_left]; intro n h1' h2'; simp only [mem_Ioc] at h1' h2'; omega
      rw [hunion, sum_union hdisj, add_sub_cancel_left]
    rw [hsum_eq]
    have hc1 := (abs_le.mp (hcount ⌊x⌋₊ hfl1)).1
    have hc2 := (abs_le.mp (hcount ⌊x + h⌋₊ hfl2)).2
    have hfl_diff : (⌊x + h⌋₊ : ℝ) - (⌊x⌋₊ : ℝ) ≤ h + 1 := by
      linarith [Nat.floor_le (by linarith : 0 ≤ x + h), Nat.lt_floor_add_one x]
    have hfl_le1 : ((⌊x⌋₊ : ℝ)) ^ (1 - δ₀) ≤ (2 * x) ^ (1 - δ₀) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) ((Nat.floor_le hx0.le).trans (by linarith))
        (by linarith)
    have hfl_le2 : ((⌊x + h⌋₊ : ℝ)) ^ (1 - δ₀) ≤ (2 * x) ^ (1 - δ₀) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) ((Nat.floor_le (by linarith)).trans (by linarith))
        (by linarith)
    have hC0_nn : 0 ≤ C₀ := zero_le_one.trans hC₀
    have hmain_step : ((idealBall K ⌊x + h⌋₊).card : ℝ) - ((idealBall K ⌊x⌋₊).card : ℝ) ≤
        R * (h + 1) + 2 * C₀ * (2 * x) ^ (1 - δ₀) := by
      have hRstep : ((⌊x + h⌋₊ : ℝ) - (⌊x⌋₊ : ℝ)) * R ≤ R * (h + 1) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hfl_diff hR.le
      nlinarith only [hc1, hc2, hfl_le1, hfl_le2, hC0_nn, hRstep]
    linarith only [hmain_step, htail, mul_le_mul_of_nonneg_left h1 hR.le]
  have hmul_bound : h * ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, qMuCoeff ξ n‖ ≤
      (‖weightedPrefix (qMuCoeff ξ) (x + h)‖ + ‖weightedPrefix (qMuCoeff ξ) x‖) + ‖T‖ := by
    have heq : (h : ℂ) * (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, qMuCoeff ξ n) =
        (weightedPrefix (qMuCoeff ξ) (x + h) - weightedPrefix (qMuCoeff ξ) x) - T := by
      linear_combination -hdiff
    calc
      h * ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, qMuCoeff ξ n‖ =
          ‖(h : ℂ) * (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, qMuCoeff ξ n)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
      _ = ‖(weightedPrefix (qMuCoeff ξ) (x + h) - weightedPrefix (qMuCoeff ξ) x) - T‖ :=
        congrArg norm heq
      _ ≤ ‖weightedPrefix (qMuCoeff ξ) (x + h) - weightedPrefix (qMuCoeff ξ) x‖ + ‖T‖ :=
        norm_sub_le _ _
      _ ≤ (‖weightedPrefix (qMuCoeff ξ) (x + h)‖ + ‖weightedPrefix (qMuCoeff ξ) x‖) + ‖T‖ := by
        exact add_le_add (norm_sub_le _ _) le_rfl
  have hdiv : ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, qMuCoeff ξ n‖ ≤
      ((‖weightedPrefix (qMuCoeff ξ) (x + h)‖ + ‖weightedPrefix (qMuCoeff ξ) x‖) + ‖T‖) / h :=
    (le_div_iff₀ hh).mpr (by linarith only [hmul_bound])
  rw [add_div] at hdiv
  have hterm1 : (‖weightedPrefix (qMuCoeff ξ) (x + h)‖ + ‖weightedPrefix (qMuCoeff ξ) x‖) / h ≤
      8 * (Pconst + 1) * D ^ E * x / L ^ A := by
    have hw1 := hy_bound (x + h) (by linarith) (by linarith)
    have hw2 := hy_bound x le_rfl (by linarith)
    calc
      (‖weightedPrefix (qMuCoeff ξ) (x + h)‖ + ‖weightedPrefix (qMuCoeff ξ) x‖) / h
          ≤ (4 * (Pconst + 1) * D ^ E * x ^ 2 * L ^ (-(2 * A)) +
            4 * (Pconst + 1) * D ^ E * x ^ 2 * L ^ (-(2 * A))) / h :=
        div_le_div_of_nonneg_right (add_le_add hw1 hw2) hh.le
      _ = 8 * (Pconst + 1) * D ^ E * x / L ^ A := by
        unfold h L
        rw [Real.rpow_neg hL0.le, show (2 : ℝ) * A = A + A by ring, Real.rpow_add hL0]
        field_simp; ring
  have hterm2 : ‖T‖ / h ≤ (2 * R + 1) * D ^ E * x / L ^ A := by
    have ht1 : ‖T‖ / h ≤ 2 * R * h + x / L ^ A :=
      ((div_le_iff₀ hh).mpr (by rw [mul_comm]; exact hT_le)).trans hcard_diff
    have ht2 : 2 * R * h + x / L ^ A = (2 * R + 1) * x / L ^ A := by unfold h; ring
    rw [ht2] at ht1
    refine ht1.trans ?_
    have hW1 : (2 * R + 1) * x ≤ (2 * R + 1) * D ^ E * x := by
      have : 0 ≤ (2 * R + 1) * x := by positivity
      nlinarith
    exact div_le_div_of_nonneg_right hW1 (by positivity)
  refine hdiv.trans ((add_le_add hterm1 hterm2).trans_eq ?_)
  unfold B L
  ring

theorem idealMu_saving_principal (K : Type) [Field K] [NumberField K] (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop,
      ‖∑ J ∈ idealBall K ⌊x⌋₊, (idealMu J : ℂ) * idealOne K J‖ ≤ B * x / (Real.log x) ^ A := by
  choose C hC hc using principalInvRiesz_strip_decay K
  have hana (s : ℂ) (hs : 1 ≤ s.re) : AnalyticAt ℂ (principalInvRiesz K) s := by
    have hs0 := Complex.ne_zero_of_re_pos (zero_lt_one.trans_le hs)
    have hs1 : s + 1 ≠ 0 := Complex.ne_zero_of_re_pos (by rw [add_re, one_re]; linarith)
    exact (((analyticAt_id.sub analyticAt_const).div (poleRemoved_analytic K hs)
      (poleRemoved_nonzero K hs)).div
      (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hs0 hs1))
  have hdecay : StripDecay (principalInvRiesz K) C 1 := fun n σ t hs hu => by
    simpa only [mul_one] using hc n σ t hs hu
  have hpolar : PolarSeries (qMuCoeff (idealOne K)) 0 (principalInvRiesz K) := by
    intro s hs
    rw [zero_mul, add_zero, principalInvRiesz, LSeries_qMuCoeff_eq_inv (norm_idealOne_le_one (K := K)) hs,
      qLFunction_eq_LSeries (norm_idealOne_le_one (K := K)) hs, qDirCoeff_idealOne,
      LSeries_qRepCount_eq_dedekindZeta, poleRemoved_eq K hs]
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (fun h => by simp [h] at hs)
    have hζ : dedekindZeta K s ≠ 0 := dedekindZeta_ne_zero_right K hs
    field_simp
  obtain ⟨B, hB, hsave⟩ := ideal_rep_unsmooth K hC le_rfl hana hdecay
    (fun _ hs => LSeriesSummable_qMuCoeff (norm_idealOne_le_one (K := K)) hs)
    hpolar (norm_qMuCoeff_le (norm_idealOne_le_one (K := K))) hA
  refine ⟨B, hB, ?_⟩
  filter_upwards [hsave] with x hx
  simpa only [sum_idealBall_idealMu, mul_one] using hx

theorem idealMu_saving_class_twist (K : Type) [Field K] [NumberField K]
    (ρ : MaynardClassChar.Character K) (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop,
      ‖∑ J ∈ idealBall K ⌊x⌋₊, (idealMu J : ℂ) * MaynardClassChar.idealTwist ρ J‖ ≤
        B * x / (Real.log x) ^ A := by
  by_cases hρ : ρ = 1
  · subst hρ
    obtain ⟨B, hB, hsave⟩ := idealMu_saving_principal K A hA
    refine ⟨B, hB, ?_⟩
    filter_upwards [hsave] with x hx
    refine (le_of_eq (congrArg norm (sum_congr rfl fun J hJ => ?_))).trans hx
    have hJ0 := (mem_idealBall.mp hJ).1
    rw [MaynardClassChar.idealTwist_apply _ hJ0, MonoidHom.one_apply, idealOne_apply hJ0]
  · obtain ⟨D, hD, hb⟩ := MaynardClassChar.class_dir_bound K
    obtain ⟨hδ, hu⟩ := saving_bounds K
    have hl := fixed_twist_lower (MaynardClassChar.norm_idealTwist ρ) hD (hb ρ hρ)
      (class_square_control ρ) (fun _ hs => nonprincipal_class_nonzero hρ hs)
    let P : ℝ → (Ideal (𝓞 K) →*₀ ℂ) → Prop :=
      fun D' ξ => D' = D ∧ ξ = MaynardClassChar.idealTwist ρ
    have hU : UniformStrip (saving K) P := {
      bounds := by rintro _ _ ⟨rfl, rfl⟩; exact ⟨hD, MaynardClassChar.norm_idealTwist ρ, hb ρ hρ⟩
      lower := by
        intro ε hε hε'
        obtain ⟨c, hc, hlo⟩ := hl ε hε hε'
        refine ⟨c, hc, ?_⟩
        rintro D' ξ ⟨hD', hξ'⟩ σ t hσ hσ'
        rw [hD', hξ']
        have h1 : (|t| + 2) ^ ε ≤ (D * (|t| + 2)) ^ ε :=
          Real.rpow_le_rpow (by positivity) (le_mul_of_one_le_left (by positivity) hD) hε.le
        exact (div_le_div_of_nonneg_left hc.le (by positivity) h1).trans (hlo σ t hσ hσ')
    }
    obtain ⟨B, hB, hsave⟩ := idealMu_saving_of_uniform_strip K hδ hu hU 1 zero_lt_one A hA
    refine ⟨B * D, by positivity, ?_⟩
    filter_upwards [hsave] with x hx
    have h := hx D (MaynardClassChar.idealTwist ρ) ⟨rfl, rfl⟩
    simpa only [Real.rpow_one] using h

/-! ### Section 4: Dirichlet convolution bridge from idealMu to moebius(absNorm) -/

def qNatMuCoeff {K : Type} [Field K] [NumberField K] (ξ : Ideal (𝓞 K) →*₀ ℂ) (n : ℕ) : ℂ :=
  (ArithmeticFunction.moebius n : ℂ) * qDirCoeff ξ n

def qConvBridge {K : Type} [Field K] [NumberField K] (ξ η : Ideal (𝓞 K) →*₀ ℂ) (n : ℕ) : ℂ :=
  LSeries.convolution (qNatMuCoeff ξ) (qDirCoeff η) n

lemma sum_idealBall_natMu {K : Type} [Field K] [NumberField K] (ξ : Ideal (𝓞 K) →*₀ ℂ) (N : ℕ) :
    ∑ J ∈ idealBall K N, (ArithmeticFunction.moebius J.absNorm : ℂ) * ξ J =
      ∑ n ∈ Icc 1 N, qNatMuCoeff ξ n := by
  rw [sum_idealBall_eq_sum_norm]
  refine sum_congr rfl fun n _ => ?_
  unfold qNatMuCoeff qDirCoeff
  rw [mul_sum]
  refine sum_congr rfl fun J hJ => ?_
  rw [(mem_idealLayer.mp hJ).2]

private lemma LSeries_convolution_comm (f g : ℕ → ℂ) :
    LSeries.convolution f g = LSeries.convolution g f := by
  funext n
  rw [LSeries.convolution_def, LSeries.convolution_def]
  refine sum_bij' (fun p _ => (p.2, p.1)) (fun p _ => (p.2, p.1)) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    (fun p _ => mul_comm _ _)
  · intro p hp; simp only [Nat.mem_divisorsAntidiagonal] at hp ⊢; exact ⟨by rw [mul_comm]; exact hp.1, hp.2⟩
  · intro p hp; simp only [Nat.mem_divisorsAntidiagonal] at hp ⊢; exact ⟨by rw [mul_comm]; exact hp.1, hp.2⟩

private lemma LSeries_convolution_assoc (f g h : ℕ → ℂ) :
    LSeries.convolution (LSeries.convolution f g) h =
      LSeries.convolution f (LSeries.convolution g h) := by
  funext n
  simp only [LSeries.convolution_def, sum_mul, mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij'
    (fun p _ => ⟨(p.2.1, p.2.2 * p.1.2), (p.2.2, p.1.2)⟩)
    (fun q _ => ⟨(q.1.1 * q.2.1, q.2.2), (q.1.1, q.2.1)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨ab, c⟩, ⟨a, b⟩⟩ hp
    simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at hp ⊢
    obtain ⟨⟨habc, hn0⟩, ⟨hab, hab0⟩⟩ := hp
    have hc0 : c ≠ 0 := right_ne_zero_of_mul (habc.symm ▸ hn0)
    have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab.symm ▸ hab0)
    exact ⟨⟨by rw [← mul_assoc, hab, habc], hn0⟩, trivial, mul_ne_zero hb0 hc0⟩
  · rintro ⟨⟨a, bc⟩, ⟨b, c⟩⟩ hq
    simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at hq ⊢
    obtain ⟨⟨habc, hn0⟩, ⟨hbc, hbc0⟩⟩ := hq
    have ha0 : a ≠ 0 := left_ne_zero_of_mul (habc.symm ▸ hn0)
    have hb0 : b ≠ 0 := left_ne_zero_of_mul (hbc.symm ▸ hbc0)
    exact ⟨⟨by rw [mul_assoc, hbc, habc], hn0⟩, trivial, mul_ne_zero ha0 hb0⟩
  · rintro ⟨⟨ab, c⟩, ⟨a, b⟩⟩ hp
    simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at hp
    ext <;> simp [hp.2.1]
  · rintro ⟨⟨a, bc⟩, ⟨b, c⟩⟩ hq
    simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at hq
    ext <;> simp [hq.2.1]
  · intro _ _; ring

private lemma LSeries_delta_convolution (f : ℕ → ℂ) (hf0 : f 0 = 0) :
    LSeries.convolution LSeries.delta f = f := by
  funext n
  rw [LSeries.convolution_def]
  dsimp only
  by_cases hn : n = 0
  · subst hn; simp [hf0]
  · rw [sum_eq_single (1, n)]
    · simp [LSeries.delta]
    · rintro ⟨a, b⟩ hab hne
      by_cases ha : a = 1
      · subst ha
        simp only [Nat.mem_divisorsAntidiagonal, one_mul] at hab
        exact False.elim (hne (Prod.ext rfl hab.1))
      · simp [LSeries.delta, ha]
    · intro h
      exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul n, hn⟩) h

lemma qMuCoeff_conv_qConvBridge {K : Type} [Field K] [NumberField K]
    (ξ η : Ideal (𝓞 K) →*₀ ℂ) (n : ℕ) :
    LSeries.convolution (qMuCoeff η) (qConvBridge ξ η) n = qNatMuCoeff ξ n := by
  have h1 : LSeries.convolution (qMuCoeff η) (LSeries.convolution (qNatMuCoeff ξ) (qDirCoeff η)) =
      qNatMuCoeff ξ := by
    rw [LSeries_convolution_comm (qNatMuCoeff ξ) (qDirCoeff η),
      ← LSeries_convolution_assoc, qMuCoeff_conv_qDirCoeff η,
      LSeries_delta_convolution _ (by simp [qNatMuCoeff])]
  exact congrFun h1 n

lemma sum_Icc_qNatMuCoeff_eq_conv {K : Type} [Field K] [NumberField K]
    (ξ η : Ideal (𝓞 K) →*₀ ℂ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, qNatMuCoeff ξ n =
      ∑ k ∈ Icc 1 N, qConvBridge ξ η k * ∑ m ∈ Icc 1 (N / k), qMuCoeff η m := by
  have h1 : ∑ n ∈ Icc 1 N, qNatMuCoeff ξ n =
      ∑ n ∈ Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal, qMuCoeff η p.1 * qConvBridge ξ η p.2 := by
    refine sum_congr rfl fun n _ => ?_
    rw [← qMuCoeff_conv_qConvBridge ξ η n, LSeries.convolution_def]
  rw [h1, sum_sigma']
  have h2 : (∑ k ∈ Icc 1 N, qConvBridge ξ η k * ∑ m ∈ Icc 1 (N / k), qMuCoeff η m) =
      ∑ x ∈ (Icc 1 N).sigma (fun k => Icc 1 (N / k)), qMuCoeff η x.2 * qConvBridge ξ η x.1 := by
    rw [sum_sigma]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun m _ => mul_comm _ _
  rw [h2]
  refine sum_bij' (fun p _ => ⟨p.2.2, p.2.1⟩) (fun x _ => ⟨x.2 * x.1, (x.2, x.1)⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, m, k⟩ hp
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at hp ⊢
    obtain ⟨⟨hn1, hnN⟩, hmk, hn0⟩ := hp
    have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => by simp [h] at hmk; omega)
    have hk0 : 0 < k := Nat.pos_of_ne_zero (fun h => by simp [h] at hmk; omega)
    refine ⟨⟨hk0, ?_⟩, hm0, (Nat.le_div_iff_mul_le hk0).mpr (hmk.le.trans hnN)⟩
    calc k = 1 * k := (one_mul k).symm
      _ ≤ m * k := Nat.mul_le_mul_right k hm0
      _ = n := hmk
      _ ≤ N := hnN
  · rintro ⟨k, m⟩ hx
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at hx ⊢
    obtain ⟨⟨hk1, _⟩, hm1, hmdiv⟩ := hx
    have hprod : m * k ≤ N := (Nat.le_div_iff_mul_le hk1).mp hmdiv
    have hpos : 0 < m * k := Nat.mul_pos (by omega) (by omega)
    refine ⟨⟨hpos, hprod⟩, trivial, hpos.ne'⟩
  · rintro ⟨n, m, k⟩ hp
    simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at hp
    ext <;> simp [hp.2.1]
  · rintro ⟨k, m⟩ _
    rfl
  · rintro ⟨n, m, k⟩ _
    rfl

private lemma absNorm_prime_dvd_of_dvd {K : Type} [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} (_hP : Prime P) {n : ℕ} (hdvd : P.absNorm ∣ n) :
    P ∣ Ideal.span {(n : 𝓞 K)} := by
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  have hmem : (P.absNorm : 𝓞 K) ∈ P := Ideal.absNorm_mem P
  obtain ⟨k, hk⟩ := hdvd
  rw [hk, Nat.cast_mul]
  exact P.mul_mem_right _ hmem

lemma ideal_isRelPrime_iff_isCoprime {K : Type} [Field K] [NumberField K]
    {I J : Ideal (𝓞 K)} : IsRelPrime I J ↔ IsCoprime I J := by
  rw [Ideal.isCoprime_iff_sup_eq]
  constructor
  · intro h
    obtain ⟨u, hu⟩ := h (Ideal.dvd_iff_le.mpr le_sup_left) (Ideal.dvd_iff_le.mpr le_sup_right)
    have hle : (⊤ : Ideal (𝓞 K)) ≤ I ⊔ J := by
      rw [← Ideal.one_eq_top]
      calc (1 : Ideal (𝓞 K)) = (u : Ideal (𝓞 K)) * (u⁻¹ : (Ideal (𝓞 K))ˣ) := (Units.mul_inv u).symm
        _ = (I ⊔ J) * (u⁻¹ : (Ideal (𝓞 K))ˣ) := by rw [hu]
        _ ≤ I ⊔ J := Ideal.mul_le_left
    exact top_unique hle
  · intro h D hDI hDJ
    have hle : I ⊔ J ≤ D := sup_le (Ideal.dvd_iff_le.mp hDI) (Ideal.dvd_iff_le.mp hDJ)
    rw [h] at hle
    rw [top_unique hle, ← Ideal.one_eq_top]
    exact isUnit_one

lemma ideal_mul_eq_inf_of_isCoprime {K : Type} [Field K] [NumberField K]
    {I J : Ideal (𝓞 K)} (h : IsCoprime I J) : I * J = I ⊓ J := by
  apply le_antisymm (le_inf Ideal.mul_le_left Ideal.mul_le_right)
  calc I ⊓ J = (I ⊓ J) * ⊤ := (Ideal.mul_top _).symm
    _ = (I ⊓ J) * (I ⊔ J) := by rw [Ideal.isCoprime_iff_sup_eq.mp h]
    _ = (I ⊓ J) * I ⊔ (I ⊓ J) * J := Ideal.mul_sup _ _ _
    _ ≤ J * I ⊔ I * J := sup_le (le_sup_of_le_left (Ideal.mul_mono inf_le_right le_rfl))
      (le_sup_of_le_right (Ideal.mul_mono inf_le_left le_rfl))
    _ = I * J := by rw [mul_comm J I, sup_idem]

lemma isRelPrime_of_coprime_absNorm {K : Type} [Field K] [NumberField K]
    {I J : Ideal (𝓞 K)} (hI : I ≠ 0) (_hJ : J ≠ 0) (hc : I.absNorm.Coprime J.absNorm) :
    IsRelPrime I J := by
  rw [ideal_isRelPrime_iff_isCoprime, Ideal.isCoprime_iff_sup_eq]
  by_contra hne
  obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal (I ⊔ J) hne
  have hMprime : M.IsPrime := hMmax.isPrime
  have hMI : M ∣ I := Ideal.dvd_iff_le.mpr (le_sup_left.trans hle)
  have hMJ : M ∣ J := Ideal.dvd_iff_le.mpr (le_sup_right.trans hle)
  have hM0 : M ≠ 0 := ne_zero_of_dvd_ne_zero hI hMI
  have hMgt : 1 < M.absNorm := by
    have hne1 : M.absNorm ≠ 1 := by
      intro h1
      exact hMmax.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
    have hpos := CMGold.absNorm_pos hM0
    omega
  have hd1 : M.absNorm ∣ I.absNorm := map_dvd Ideal.absNorm hMI
  have hd2 : M.absNorm ∣ J.absNorm := map_dvd Ideal.absNorm hMJ
  have h1 := hc.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2
  exact hMgt.ne' (Nat.eq_one_of_dvd_one h1)

private lemma idealLayer_mul_coprime {K : Type} [Field K] [NumberField K]
    {m n : ℕ} (hc : m.Coprime n) :
    ∀ f : Ideal (𝓞 K) → ℂ, (∀ I J, I ≠ 0 → J ≠ 0 → IsRelPrime I J → f (I * J) = f I * f J) →
    (∑ L ∈ idealLayer K (m * n), f L) =
      (∑ I ∈ idealLayer K m, f I) * (∑ J ∈ idealLayer K n, f J) := by
  intro f hf
  by_cases hm : m = 0
  · subst hm; simp [idealLayer_zero]
  by_cases hn : n = 0
  · subst hn; simp [idealLayer_zero]
  rw [sum_mul_sum, ← sum_product']
  symm
  refine sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · rintro ⟨I, J⟩ hp
    obtain ⟨hI, hJ⟩ := mem_product.mp hp
    obtain ⟨hI0, hIm⟩ := mem_idealLayer.mp hI
    obtain ⟨hJ0, hJn⟩ := mem_idealLayer.mp hJ
    exact mem_idealLayer.mpr ⟨mul_ne_zero hI0 hJ0, by rw [map_mul, hIm, hJn]⟩
  · rintro ⟨I₁, J₁⟩ hp₁ ⟨I₂, J₂⟩ hp₂ heq
    obtain ⟨hI₁, hJ₁⟩ := mem_product.mp hp₁
    obtain ⟨hI₂, hJ₂⟩ := mem_product.mp hp₂
    obtain ⟨hI₁0, hI₁m⟩ := mem_idealLayer.mp hI₁
    obtain ⟨hJ₁0, hJ₁n⟩ := mem_idealLayer.mp hJ₁
    obtain ⟨hI₂0, hI₂m⟩ := mem_idealLayer.mp hI₂
    obtain ⟨hJ₂0, hJ₂n⟩ := mem_idealLayer.mp hJ₂
    have hrel1 : IsRelPrime I₁ J₂ := isRelPrime_of_coprime_absNorm hI₁0 hJ₂0 (by rw [hI₁m, hJ₂n]; exact hc)
    have hrel2 : IsRelPrime I₂ J₁ := isRelPrime_of_coprime_absNorm hI₂0 hJ₁0 (by rw [hI₂m, hJ₁n]; exact hc)
    have hIeq : I₁ = I₂ := dvd_antisymm
      (hrel1.dvd_of_dvd_mul_right (by rw [← heq]; exact dvd_mul_right _ _))
      (hrel2.dvd_of_dvd_mul_right (by rw [heq]; exact dvd_mul_right _ _))
    subst hIeq
    exact Prod.ext rfl (mul_left_cancel₀ hI₁0 heq)
  · intro L hL
    obtain ⟨hL0, hLmn⟩ := mem_idealLayer.mp hL
    let I := L ⊔ Ideal.span {(m : 𝓞 K)}
    let J := L ⊔ Ideal.span {(n : 𝓞 K)}
    have hcop_mn : IsCoprime (Ideal.span {(m : 𝓞 K)}) (Ideal.span {(n : 𝓞 K)}) := by
      rw [Ideal.isCoprime_iff_sup_eq]
      obtain ⟨u, v, huv⟩ := hc.isCoprime
      rw [Ideal.eq_top_iff_one]
      have h1 : (1 : 𝓞 K) = ((u : ℤ) : 𝓞 K) * (m : 𝓞 K) + ((v : ℤ) : 𝓞 K) * (n : 𝓞 K) := by
        exact_mod_cast huv.symm
      rw [h1]
      exact Ideal.add_mem _
        (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))
        (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))
    have hcop_IJ : IsCoprime I J := by
      rw [Ideal.isCoprime_iff_sup_eq] at hcop_mn ⊢
      calc I ⊔ J = L ⊔ (Ideal.span {(m : 𝓞 K)} ⊔ Ideal.span {(n : 𝓞 K)}) := by
            simp only [I, J]; ac_rfl
        _ = L ⊔ ⊤ := by rw [hcop_mn]
        _ = ⊤ := sup_top_eq _
    have hIJ_eq : I * J = L := by
      rw [ideal_mul_eq_inf_of_isCoprime hcop_IJ]
      have hL_le : L ≤ I ⊓ J := le_inf le_sup_left le_sup_left
      have hle_L : I ⊓ J ≤ L := by
        rw [← ideal_mul_eq_inf_of_isCoprime hcop_IJ]
        have h1 : I * J ≤ L ⊔ Ideal.span {(m : 𝓞 K)} * Ideal.span {(n : 𝓞 K)} := by
          simp only [I, J, Ideal.sup_mul, Ideal.mul_sup]
          refine sup_le (sup_le (le_sup_of_le_left Ideal.mul_le_left)
            (le_sup_of_le_left Ideal.mul_le_right))
            (sup_le (le_sup_of_le_left Ideal.mul_le_left) le_sup_right)
        refine h1.trans (sup_le le_rfl ?_)
        rw [Ideal.span_singleton_mul_span_singleton, ← Nat.cast_mul, ← hLmn,
          Ideal.span_singleton_le_iff_mem]
        exact Ideal.absNorm_mem L
      exact le_antisymm hle_L hL_le
    have hI0 : I ≠ 0 := left_ne_zero_of_mul (hIJ_eq.symm ▸ hL0)
    have hJ0 : J ≠ 0 := right_ne_zero_of_mul (hIJ_eq.symm ▸ hL0)
    have hIm_dvd : I.absNorm ∣ m ^ deg K := by
      have hd : I ∣ Ideal.span {(m : 𝓞 K)} := Ideal.dvd_iff_le.mpr le_sup_right
      have h := map_dvd Ideal.absNorm hd
      rwa [show Ideal.span {(m : 𝓞 K)} = spanI (m : 𝓞 K) from rfl, absNorm_spanI, nrm_natCast] at h
    have hJn_dvd : J.absNorm ∣ n ^ deg K := by
      have hd : J ∣ Ideal.span {(n : 𝓞 K)} := Ideal.dvd_iff_le.mpr le_sup_right
      have h := map_dvd Ideal.absNorm hd
      rwa [show Ideal.span {(n : 𝓞 K)} = spanI (n : 𝓞 K) from rfl, absNorm_spanI, nrm_natCast] at h
    have hprod : I.absNorm * J.absNorm = m * n := by rw [← map_mul, hIJ_eq, hLmn]
    have hI_cop_n : I.absNorm.Coprime n := (hc.pow_left (deg K)).of_dvd_left hIm_dvd
    have hJ_cop_m : J.absNorm.Coprime m := (hc.symm.pow_left (deg K)).of_dvd_left hJn_dvd
    have hIm : I.absNorm = m := Nat.dvd_antisymm
      (hI_cop_n.dvd_of_dvd_mul_right (hprod ▸ dvd_mul_right _ _))
      (hJ_cop_m.symm.dvd_of_dvd_mul_right (hprod.symm ▸ dvd_mul_right _ _))
    have hJn : J.absNorm = n := Nat.mul_left_cancel (Nat.pos_of_ne_zero hm) (hIm ▸ hprod)
    exact ⟨(I, J), mem_product.mpr ⟨mem_idealLayer.mpr ⟨hI0, hIm⟩, mem_idealLayer.mpr ⟨hJ0, hJn⟩⟩,
      hIJ_eq⟩
  · rintro ⟨I, J⟩ hp
    obtain ⟨hI, hJ⟩ := mem_product.mp hp
    obtain ⟨hI0, hIm⟩ := mem_idealLayer.mp hI
    obtain ⟨hJ0, hJn⟩ := mem_idealLayer.mp hJ
    exact (hf I J hI0 hJ0 (isRelPrime_of_coprime_absNorm hI0 hJ0 (by rw [hIm, hJn]; exact hc))).symm

lemma qDirCoeff_mul_coprime {K : Type} [Field K] [NumberField K] (ξ : Ideal (𝓞 K) →*₀ ℂ)
    {m n : ℕ} (hc : m.Coprime n) :
    qDirCoeff ξ (m * n) = qDirCoeff ξ m * qDirCoeff ξ n :=
  idealLayer_mul_coprime hc (fun I => ξ I) (fun I J _ _ _ => map_mul ξ I J)

lemma qNatMuCoeff_mul_coprime {K : Type} [Field K] [NumberField K] (ξ : Ideal (𝓞 K) →*₀ ℂ)
    {m n : ℕ} (hc : m.Coprime n) :
    qNatMuCoeff ξ (m * n) = qNatMuCoeff ξ m * qNatMuCoeff ξ n := by
  unfold qNatMuCoeff
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc, Int.cast_mul,
    qDirCoeff_mul_coprime ξ hc]
  ring

lemma qConvBridge_one {K : Type} [Field K] [NumberField K] (ξ η : Ideal (𝓞 K) →*₀ ℂ) :
    qConvBridge ξ η 1 = 1 := by
  have h1 : qDirCoeff ξ 1 = 1 := by
    unfold qDirCoeff
    have hmem : (1 : Ideal (𝓞 K)) ∈ idealLayer K 1 :=
      mem_idealLayer.mpr ⟨one_ne_zero, by rw [Ideal.one_eq_top, Ideal.absNorm_top]⟩
    rw [sum_eq_single 1]
    · exact map_one ξ
    · intro I hI hne
      exfalso
      have htop := Ideal.absNorm_eq_one_iff.mp (mem_idealLayer.mp hI).2
      exact hne (htop.trans Ideal.one_eq_top.symm)
    · intro h; exact absurd hmem h
  have h2 : qDirCoeff η 1 = 1 := by
    unfold qDirCoeff
    have hmem : (1 : Ideal (𝓞 K)) ∈ idealLayer K 1 :=
      mem_idealLayer.mpr ⟨one_ne_zero, by rw [Ideal.one_eq_top, Ideal.absNorm_top]⟩
    rw [sum_eq_single 1]
    · exact map_one η
    · intro I hI hne
      exfalso
      have htop := Ideal.absNorm_eq_one_iff.mp (mem_idealLayer.mp hI).2
      exact hne (htop.trans Ideal.one_eq_top.symm)
    · intro h; exact absurd hmem h
  simp [qConvBridge, LSeries.convolution_def, qNatMuCoeff, h1, h2]

lemma qConvBridge_mul_coprime {K : Type} [Field K] [NumberField K] (ξ η : Ideal (𝓞 K) →*₀ ℂ)
    {m n : ℕ} (hc : m.Coprime n) :
    qConvBridge ξ η (m * n) = qConvBridge ξ η m * qConvBridge ξ η n := by
  unfold qConvBridge
  simp only [LSeries.convolution_def]
  rw [sum_mul_sum, ← sum_product']
  symm
  refine sum_bij (fun x _ => (x.1.1 * x.2.1, x.1.2 * x.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
    simp only [mem_product, Nat.mem_divisorsAntidiagonal] at hx ⊢
    obtain ⟨⟨hab, hm0⟩, ⟨hcd, hn0⟩⟩ := hx
    exact ⟨by linear_combination c * d * hab + m * hcd, mul_ne_zero hm0 hn0⟩
  · rintro ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩ hx₁ ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩ hx₂ heq
    simp only [mem_product, Nat.mem_divisorsAntidiagonal] at hx₁ hx₂
    simp only [Prod.mk.injEq] at heq
    have ha_cop : a₁.Coprime c₂ := (hc.of_dvd_left ⟨b₁, hx₁.1.1.symm⟩).of_dvd_right ⟨d₂, hx₂.2.1.symm⟩
    have ha_cop2 : a₂.Coprime c₁ := (hc.of_dvd_left ⟨b₂, hx₂.1.1.symm⟩).of_dvd_right ⟨d₁, hx₁.2.1.symm⟩
    have ha_eq : a₁ = a₂ := Nat.dvd_antisymm
      (ha_cop.dvd_of_dvd_mul_right (heq.1 ▸ dvd_mul_right _ _))
      (ha_cop2.dvd_of_dvd_mul_right (heq.1.symm ▸ dvd_mul_right _ _))
    have ha0 : 0 < a₁ := Nat.pos_of_ne_zero (fun h => by simp [h] at hx₁; omega)
    have hc_eq : c₁ = c₂ := Nat.mul_left_cancel ha0 (ha_eq ▸ heq.1)
    have hb_cop : b₁.Coprime d₂ := (hc.of_dvd_left ⟨a₁, hx₁.1.1.symm.trans (mul_comm _ _)⟩).of_dvd_right
      ⟨c₂, hx₂.2.1.symm.trans (mul_comm _ _)⟩
    have hb_cop2 : b₂.Coprime d₁ := (hc.of_dvd_left ⟨a₂, hx₂.1.1.symm.trans (mul_comm _ _)⟩).of_dvd_right
      ⟨c₁, hx₁.2.1.symm.trans (mul_comm _ _)⟩
    have hb_eq : b₁ = b₂ := Nat.dvd_antisymm
      (hb_cop.dvd_of_dvd_mul_right (heq.2 ▸ dvd_mul_right _ _))
      (hb_cop2.dvd_of_dvd_mul_right (heq.2.symm ▸ dvd_mul_right _ _))
    have hb0 : 0 < b₁ := Nat.pos_of_ne_zero (fun h => by simp [h] at hx₁; omega)
    have hd_eq : d₁ = d₂ := Nat.mul_left_cancel hb0 (hb_eq ▸ heq.2)
    subst ha_eq; subst hb_eq; subst hc_eq; subst hd_eq; rfl
  · rintro ⟨u, v⟩ huv
    simp only [Nat.mem_divisorsAntidiagonal] at huv
    obtain ⟨huv_eq, hmn0⟩ := huv
    have hm0 : m ≠ 0 := left_ne_zero_of_mul hmn0
    have hn0 : n ≠ 0 := right_ne_zero_of_mul hmn0
    let a := Nat.gcd u m
    let c := Nat.gcd u n
    let b := Nat.gcd v m
    let d := Nat.gcd v n
    have hu_eq : a * c = u := by
      have hd1 : a ∣ u := Nat.gcd_dvd_left u m
      have hd2 : c ∣ u := Nat.gcd_dvd_left u n
      have hcop_ac : a.Coprime c := (hc.of_dvd_left (Nat.gcd_dvd_right u m)).of_dvd_right (Nat.gcd_dvd_right u n)
      refine Nat.dvd_antisymm (hcop_ac.mul_dvd_of_dvd_of_dvd hd1 hd2) ?_
      have h1 : u ∣ m * n := ⟨v, huv_eq.symm⟩
      have h2 : u ∣ Nat.gcd u m * Nat.gcd u n := by
        rw [← hc.gcd_mul u, Nat.gcd_eq_left h1]
      exact h2
    have hv_eq : b * d = v := by
      have hd1 : b ∣ v := Nat.gcd_dvd_left v m
      have hd2 : d ∣ v := Nat.gcd_dvd_left v n
      have hcop_bd : b.Coprime d := (hc.of_dvd_left (Nat.gcd_dvd_right v m)).of_dvd_right (Nat.gcd_dvd_right v n)
      refine Nat.dvd_antisymm (hcop_bd.mul_dvd_of_dvd_of_dvd hd1 hd2) ?_
      have h1 : v ∣ m * n := ⟨u, huv_eq.symm.trans (mul_comm _ _)⟩
      dsimp only [b, d]
      rw [← hc.gcd_mul v, Nat.gcd_eq_left h1]
    have hab : a * b = m := by
      have hprod : (a * b) * (c * d) = m * n := by
        calc (a * b) * (c * d) = (a * c) * (b * d) := by ring
          _ = u * v := by rw [hu_eq, hv_eq]
          _ = m * n := huv_eq
      have hcop1 : (a * b).Coprime n :=
        (hc.of_dvd_left (Nat.gcd_dvd_right u m)).mul_left (hc.of_dvd_left (Nat.gcd_dvd_right v m))
      have hcop2 : (c * d).Coprime m :=
        (hc.symm.of_dvd_left (Nat.gcd_dvd_right u n)).mul_left (hc.symm.of_dvd_left (Nat.gcd_dvd_right v n))
      exact Nat.dvd_antisymm
        (hcop1.dvd_of_dvd_mul_right (hprod ▸ dvd_mul_right _ _))
        (hcop2.symm.dvd_of_dvd_mul_right (hprod.symm ▸ dvd_mul_right _ _))
    have hcd : c * d = n := by
      have hprod : (a * b) * (c * d) = m * n := by
        calc (a * b) * (c * d) = (a * c) * (b * d) := by ring
          _ = u * v := by rw [hu_eq, hv_eq]
          _ = m * n := huv_eq
      exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hm0) (hab ▸ hprod)
    exact ⟨((a, b), (c, d)), mem_product.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨hab, hm0⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨hcd, hn0⟩⟩, Prod.ext hu_eq hv_eq⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
    simp only [mem_product, Nat.mem_divisorsAntidiagonal] at hx
    have hac : a.Coprime c := (hc.of_dvd_left ⟨b, hx.1.1.symm⟩).of_dvd_right ⟨d, hx.2.1.symm⟩
    have hbd : b.Coprime d := (hc.of_dvd_left ⟨a, hx.1.1.symm.trans (mul_comm _ _)⟩).of_dvd_right
      ⟨c, hx.2.1.symm.trans (mul_comm _ _)⟩
    rw [qNatMuCoeff_mul_coprime ξ hac, qDirCoeff_mul_coprime η hbd]
    ring

lemma qConvBridge_prime {K : Type} [Field K] [NumberField K] (ξ η : Ideal (𝓞 K) →*₀ ℂ)
    {p : ℕ} (hp : p.Prime) :
    qConvBridge ξ η p = qDirCoeff η p - qDirCoeff ξ p := by
  have h1 : qDirCoeff η 1 = 1 := by
    unfold qDirCoeff
    have hmem : (1 : Ideal (𝓞 K)) ∈ idealLayer K 1 :=
      mem_idealLayer.mpr ⟨one_ne_zero, by rw [Ideal.one_eq_top, Ideal.absNorm_top]⟩
    rw [sum_eq_single 1]
    · exact map_one η
    · intro I hI hne
      exfalso
      exact hne ((Ideal.absNorm_eq_one_iff.mp (mem_idealLayer.mp hI).2).trans Ideal.one_eq_top.symm)
    · intro h; exact absurd hmem h
  have h2 : qDirCoeff ξ 1 = 1 := by
    unfold qDirCoeff
    have hmem : (1 : Ideal (𝓞 K)) ∈ idealLayer K 1 :=
      mem_idealLayer.mpr ⟨one_ne_zero, by rw [Ideal.one_eq_top, Ideal.absNorm_top]⟩
    rw [sum_eq_single 1]
    · exact map_one ξ
    · intro I hI hne
      exfalso
      exact hne ((Ideal.absNorm_eq_one_iff.mp (mem_idealLayer.mp hI).2).trans Ideal.one_eq_top.symm)
    · intro h; exact absurd hmem h
  have hanti : p.divisorsAntidiagonal = {(1, p), (p, 1)} := by
    ext ⟨a, b⟩
    simp only [Nat.mem_divisorsAntidiagonal, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hab, _⟩
      rcases hp.eq_one_or_self_of_dvd a ⟨b, hab.symm⟩ with ha | ha
      · left; exact ⟨ha, by rw [ha, one_mul] at hab; exact hab⟩
      · right; exact ⟨ha, Nat.mul_left_cancel hp.pos (by rw [ha] at hab; simpa using hab)⟩
    · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
      · rw [ha, hb]; exact ⟨one_mul p, hp.ne_zero⟩
      · rw [ha, hb]; exact ⟨mul_one p, hp.ne_zero⟩
  dsimp only [qConvBridge]
  rw [LSeries.convolution_def]
  dsimp only
  rw [hanti, sum_pair (by intro h; exact hp.ne_one (congrArg Prod.fst h).symm)]
  simp only [qNatMuCoeff, ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul,
    ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg, h1, h2, mul_one, neg_mul]
  ring

lemma qConvBridge_prime_pow {K : Type} [Field K] [NumberField K] (ξ η : Ideal (𝓞 K) →*₀ ℂ)
    {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 2 ≤ k) :
    qConvBridge ξ η (p ^ k) = qDirCoeff η (p ^ k) - qDirCoeff ξ p * qDirCoeff η (p ^ (k - 1)) := by
  have h1 : qDirCoeff ξ 1 = 1 := by
    unfold qDirCoeff
    have hmem : (1 : Ideal (𝓞 K)) ∈ idealLayer K 1 :=
      mem_idealLayer.mpr ⟨one_ne_zero, by rw [Ideal.one_eq_top, Ideal.absNorm_top]⟩
    rw [sum_eq_single 1]
    · exact map_one ξ
    · intro I hI hne
      exfalso
      exact hne ((Ideal.absNorm_eq_one_iff.mp (mem_idealLayer.mp hI).2).trans Ideal.one_eq_top.symm)
    · intro h; exact absurd hmem h
  dsimp only [qConvBridge]
  rw [LSeries.convolution_def]
  dsimp only
  have hanti : (p ^ k).divisorsAntidiagonal = (range (k + 1)).map
      ⟨fun i => (p ^ i, p ^ (k - i)), fun i j h => by
        have h1 : p ^ i = p ^ j := congrArg Prod.fst h
        exact Nat.pow_right_injective hp.two_le h1⟩ := by
    ext ⟨a, b⟩
    simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_map, mem_range]
    constructor
    · rintro ⟨hab, _⟩
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp ⟨b, hab.symm⟩
      refine ⟨i, Nat.lt_succ_of_le hi, Prod.ext rfl ?_⟩
      change p ^ (k - i) = b
      exact Nat.mul_left_cancel (pow_pos hp.pos i)
        (by rw [← pow_add, Nat.add_sub_of_le hi]; exact hab.symm)
    · rintro ⟨i, hi, h⟩
      have ha : p ^ i = a := congrArg Prod.fst h
      have hb : p ^ (k - i) = b := congrArg Prod.snd h
      subst ha; subst hb
      exact ⟨by rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp hi)], (pow_pos hp.pos k).ne'⟩
  rw [hanti, Finset.sum_map]
  change ∑ i ∈ range (k + 1), qNatMuCoeff ξ (p ^ i) * qDirCoeff η (p ^ (k - i)) = _
  have hsum : ∑ i ∈ range (k + 1), qNatMuCoeff ξ (p ^ i) * qDirCoeff η (p ^ (k - i)) =
      qNatMuCoeff ξ (p ^ 0) * qDirCoeff η (p ^ (k - 0)) +
      qNatMuCoeff ξ (p ^ 1) * qDirCoeff η (p ^ (k - 1)) := by
    have hsub : ({0, 1} : Finset ℕ) ⊆ range (k + 1) := by
      intro i hi; simp only [mem_insert, mem_singleton] at hi; rw [mem_range]; omega
    rw [← sum_subset hsub]
    · rw [sum_pair (by decide : (0 : ℕ) ≠ 1)]
    · intro i hi hnot
      have hi2 : 2 ≤ i := by
        simp only [mem_insert, mem_singleton, not_or] at hnot
        omega
      have hnsq : ¬ Squarefree (p ^ i) := by
        intro hsf
        exact hp.not_isUnit (hsf p (by rw [← sq]; exact pow_dvd_pow p hi2))
      simp [qNatMuCoeff, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
  rw [hsum]
  simp only [pow_zero, Nat.sub_zero, pow_one, qNatMuCoeff, ArithmeticFunction.moebius_apply_one,
    Int.cast_one, h1, one_mul, ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg, neg_mul]
  ring

private lemma qRepCount_prime_pow_le (K : Type) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    qRepCount K (p ^ k) ≤ (k + 1) ^ Module.finrank ℚ K := by
  let S := (idealDivisors (Ideal.span {(p : 𝓞 K)})).filter (fun P => Prime P)
  have hp0 : (Ideal.span {(p : 𝓞 K)}) ≠ 0 := by
    intro h
    have h1 : (p : 𝓞 K) = 0 := Ideal.span_singleton_eq_bot.mp h
    exact Nat.cast_ne_zero.mpr hp.ne_zero h1
  have hScard : S.card ≤ Module.finrank ℚ K := by
    have hprod_dvd : (∏ P ∈ S, P) ∣ Ideal.span {(p : 𝓞 K)} := by
      refine Finset.prod_dvd_of_coprime ?_ (fun P hP => (mem_idealDivisors hp0).mp (mem_filter.mp hP).1)
      intro P hP Q hQ hne
      have hPp := (mem_filter.mp hP).2
      have hQp := (mem_filter.mp hQ).2
      have hPmax := (Ideal.isPrime_of_prime hPp).isMaximal hPp.ne_zero
      have hQmax := (Ideal.isPrime_of_prime hQp).isMaximal hQp.ne_zero
      change IsCoprime P Q
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hnt
      have h1 : P = P ⊔ Q := hPmax.eq_of_le hnt le_sup_left
      have h2 : Q = P ⊔ Q := hQmax.eq_of_le hnt le_sup_right
      exact hne (h1.trans h2.symm)
    have hnorm := map_dvd Ideal.absNorm hprod_dvd
    rw [map_prod, show Ideal.span {(p : 𝓞 K)} = spanI (p : 𝓞 K) from rfl, absNorm_spanI,
      nrm_natCast, deg_eq] at hnorm
    have hle := Nat.le_of_dvd (pow_pos hp.pos _) hnorm
    have hge : p ^ S.card ≤ ∏ P ∈ S, P.absNorm := by
      calc p ^ S.card = ∏ _P ∈ S, p := by rw [prod_const]
        _ ≤ ∏ P ∈ S, P.absNorm := by
          refine Finset.prod_le_prod' fun P hP => ?_
          have hPp := (mem_filter.mp hP).2
          have hd := map_dvd Ideal.absNorm ((mem_idealDivisors hp0).mp (mem_filter.mp hP).1)
          rw [show Ideal.span {(p : 𝓞 K)} = spanI (p : 𝓞 K) from rfl, absNorm_spanI,
            nrm_natCast] at hd
          have hPgt : 2 ≤ P.absNorm := two_le_absNorm_of_prime hPp
          obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow hp).mp hd
          have he1 : 1 ≤ e := by
            by_contra h0
            have : e = 0 := by omega
            subst this; rw [pow_zero] at he; omega
          rw [he]
          exact Nat.le_self_pow (by omega) p
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp (hge.trans hle)
  let f : Ideal (𝓞 K) → (S → Fin (k + 1)) := fun I P =>
    ⟨min k ((UniqueFactorizationMonoid.normalizedFactors I).count P.1), by omega⟩
  have hinj : Set.InjOn f (idealLayer K (p ^ k)) := by
    intro I hI J hJ heq
    obtain ⟨hI0, hIn⟩ := mem_idealLayer.mp hI
    obtain ⟨hJ0, hJn⟩ := mem_idealLayer.mp hJ
    have hmem_S (A : Ideal (𝓞 K)) (hA0 : A ≠ 0) (hAn : A.absNorm = p ^ k)
        (P : Ideal (𝓞 K)) (hP : P ∈ UniqueFactorizationMonoid.normalizedFactors A) :
        P ∈ S ∧ (UniqueFactorizationMonoid.normalizedFactors A).count P ≤ k := by
      have hPp : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
      have hPA : P ∣ A := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
      have hPnorm : P.absNorm ∣ p ^ k := hAn ▸ map_dvd Ideal.absNorm hPA
      obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow hp).mp hPnorm
      have hPgt : 2 ≤ P.absNorm := two_le_absNorm_of_prime hPp
      have he1 : 1 ≤ e := by
        by_contra h0
        have : e = 0 := by omega
        subst this; rw [pow_zero] at he; omega
      have hPdvd : P ∣ Ideal.span {(p : 𝓞 K)} := by
        have hPmin : P ∣ Ideal.span {((p ^ e : ℕ) : 𝓞 K)} := by
          rw [← he]; exact absNorm_prime_dvd_of_dvd hPp (dvd_refl _)
        rw [Nat.cast_pow, ← Ideal.span_singleton_pow] at hPmin
        exact hPp.dvd_of_dvd_pow hPmin
      have hPS : P ∈ S := mem_filter.mpr ⟨(mem_idealDivisors hp0).mpr hPdvd, hPp⟩
      have hcnt : (UniqueFactorizationMonoid.normalizedFactors A).count P ≤ k := by
        have hpow_dvd : P ^ (UniqueFactorizationMonoid.normalizedFactors A).count P ∣ A := by
          have hsub : Multiset.replicate ((UniqueFactorizationMonoid.normalizedFactors A).count P) P ≤
              UniqueFactorizationMonoid.normalizedFactors A :=
            Multiset.le_iff_count.mpr fun Q => by
              by_cases hQ : Q = P
              · subst hQ; rw [Multiset.count_replicate_self]
              · rw [Multiset.count_replicate, if_neg (Ne.symm hQ)]; exact Nat.zero_le _
          have h1 := Multiset.prod_dvd_prod_of_le hsub
          rw [Multiset.prod_replicate] at h1
          exact h1.trans (UniqueFactorizationMonoid.prod_normalizedFactors hA0).dvd
        have hnd := map_dvd Ideal.absNorm hpow_dvd
        rw [map_pow, hAn] at hnd
        have hle := Nat.le_of_dvd (pow_pos hp.pos k) hnd
        have hpe : p ^ (UniqueFactorizationMonoid.normalizedFactors A).count P ≤
            P.absNorm ^ (UniqueFactorizationMonoid.normalizedFactors A).count P := by
          apply Nat.pow_le_pow_left
          rw [he]; exact Nat.le_self_pow (by omega) p
        exact (Nat.pow_le_pow_iff_right hp.one_lt).mp (hpe.trans hle)
      exact ⟨hPS, hcnt⟩
    have hnf_eq : UniqueFactorizationMonoid.normalizedFactors I =
        UniqueFactorizationMonoid.normalizedFactors J := by
      ext P
      by_cases hPS : P ∈ S
      · have hval := congrArg Fin.val (congrFun heq ⟨P, hPS⟩)
        dsimp only [f] at hval
        have hI_le : (UniqueFactorizationMonoid.normalizedFactors I).count P ≤ k := by
          by_cases hm : P ∈ UniqueFactorizationMonoid.normalizedFactors I
          · exact (hmem_S I hI0 hIn P hm).2
          · rw [Multiset.count_eq_zero.mpr hm]; omega
        have hJ_le : (UniqueFactorizationMonoid.normalizedFactors J).count P ≤ k := by
          by_cases hm : P ∈ UniqueFactorizationMonoid.normalizedFactors J
          · exact (hmem_S J hJ0 hJn P hm).2
          · rw [Multiset.count_eq_zero.mpr hm]; omega
        rwa [min_eq_right hI_le, min_eq_right hJ_le] at hval
      · have hI0' : P ∉ UniqueFactorizationMonoid.normalizedFactors I :=
          fun hm => hPS (hmem_S I hI0 hIn P hm).1
        have hJ0' : P ∉ UniqueFactorizationMonoid.normalizedFactors J :=
          fun hm => hPS (hmem_S J hJ0 hJn P hm).1
        rw [Multiset.count_eq_zero.mpr hI0', Multiset.count_eq_zero.mpr hJ0']
    have hassoc : Associated I J := by
      have h1 := UniqueFactorizationMonoid.prod_normalizedFactors hI0
      have h2 := UniqueFactorizationMonoid.prod_normalizedFactors hJ0
      rw [hnf_eq] at h1
      exact h1.symm.trans h2
    exact dvd_antisymm hassoc.dvd hassoc.symm.dvd
  unfold qRepCount
  calc
    (idealLayer K (p ^ k)).card ≤ Fintype.card (S → Fin (k + 1)) := by
      have := Finset.card_le_card_of_injOn f (fun _ _ => mem_univ _) hinj
      simpa using this
    _ = (k + 1) ^ S.card := by simp
    _ ≤ (k + 1) ^ Module.finrank ℚ K := Nat.pow_le_pow_right (by omega) hScard

private lemma mul_sum_le_euler_prod {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hf1 : f 1 = 1)
    (hfmul : ∀ m n, m.Coprime n → f (m * n) = f m * f n) (N : ℕ) :
    ∑ n ∈ Icc 1 N, f n ≤
      ∏ p ∈ (range (N + 1)).filter Nat.Prime, ∑ e ∈ range (N + 1), f (p ^ e) := by
  let S := (range (N + 1)).filter Nat.Prime
  rw [Finset.prod_sum]
  let g : ℕ → (∀ p ∈ S, ℕ) := fun n p _ => n.factorization p
  have hmaps : ∀ n ∈ Icc 1 N, g n ∈ S.pi (fun _ => range (N + 1)) := by
    intro n hn
    rw [Finset.mem_pi]
    intro p hp
    have hpp : p.Prime := (mem_filter.mp hp).2
    rw [mem_range]
    have hn0 : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hn).1
    have hle : p ^ (n.factorization p) ≤ n :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.ordProj_dvd n p)
    have hlt : n.factorization p < p ^ (n.factorization p) :=
      Nat.lt_pow_self hpp.one_lt
    have hnN : n ≤ N := (mem_Icc.mp hn).2
    exact Nat.lt_succ_of_le (hlt.le.trans (hle.trans hnN))
  have hinj : Set.InjOn g (Icc 1 N) := by
    intro a ha b hb hab
    have ha0 : a ≠ 0 := Nat.ne_of_gt (mem_Icc.mp ha).1
    have hb0 : b ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hb).1
    have hfa : a.factorization = b.factorization := by
      ext p
      by_cases hp : p ∈ S
      · exact congrFun (congrFun hab p) hp
      · have hap : a.factorization p = 0 := by
          by_contra hne
          have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne)
          have hple : p ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) (Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne))
          exact hp (mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp ha).2; omega), hpp⟩)
        have hbp : b.factorization p = 0 := by
          by_contra hne
          have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne)
          have hple : p ≤ b := Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) (Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne))
          exact hp (mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp hb).2; omega), hpp⟩)
        rw [hap, hbp]
    exact Nat.eq_of_factorization_eq ha0 hb0 (fun p => congrArg (fun F => F p) hfa)
  have hval (n : ℕ) (hn : n ∈ Icc 1 N) :
      f n = ∏ p ∈ S.attach, f (p.1 ^ g n p.1 p.2) := by
    have hn0 : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hn).1
    have hsub : n.primeFactors ⊆ S := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hple := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_primeFactors hp)
      exact mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp hn).2; omega), hpp⟩
    have hprod_eq : ∏ p ∈ S, p ^ n.factorization p = n := by
      rw [← Finset.prod_subset hsub]
      · exact (Nat.prod_primeFactors_pow_factorization hn0).symm
      · intro p _ hp
        have h0 : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
        rw [h0, pow_zero]
    have hmul_prod : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
        f (∏ p ∈ T, p ^ n.factorization p) = ∏ p ∈ T, f (p ^ n.factorization p) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp [hf1]
      | @insert q T hq ih =>
        intro hT
        rw [prod_insert hq, prod_insert hq]
        have hqp : q.Prime := hT q (mem_insert_self q T)
        have hcop : (q ^ n.factorization q).Coprime (∏ p ∈ T, p ^ n.factorization p) := by
          refine Nat.Coprime.prod_right fun p hp => ?_
          have hpp : p.Prime := hT p (mem_insert_of_mem hp)
          have hne : q ≠ p := fun h => hq (h ▸ hp)
          exact ((Nat.coprime_primes hqp hpp).mpr hne).pow _ _
        rw [hfmul _ _ hcop, ih (fun p hp => hT p (mem_insert_of_mem hp))]
    conv_lhs => rw [← hprod_eq, hmul_prod S (fun p hp => (mem_filter.mp hp).2)]
    exact (Finset.prod_attach S (fun p => f (p ^ n.factorization p))).symm
  calc
    ∑ n ∈ Icc 1 N, f n = ∑ n ∈ Icc 1 N, ∏ p ∈ S.attach, f (p.1 ^ g n p.1 p.2) :=
      sum_congr rfl hval
    _ = ∑ x ∈ (Icc 1 N).image g, ∏ p ∈ S.attach, f (p.1 ^ x p.1 p.2) := by
      symm
      exact Finset.sum_image (f := fun x => ∏ p ∈ S.attach, f (p.1 ^ x p.1 p.2))
        (fun a ha b hb h => hinj ha hb h)
    _ ≤ ∑ x ∈ S.pi (fun _ => range (N + 1)), ∏ p ∈ S.attach, f (p.1 ^ x p.1 p.2) := by
      refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmaps) ?_
      intro x _ _
      exact Finset.prod_nonneg fun _ _ => hf0 _

private lemma convBridge_rpow_sum_bound (K : Type) [Field K] [NumberField K]
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : Ideal (𝓞 K)), d ≠ 0 →
      ∀ (ξ η : Ideal (𝓞 K) →*₀ ℂ), (∀ J, ‖ξ J‖ ≤ 1) → (∀ J, ‖η J‖ ≤ 1) →
      (∀ J, J ≠ 0 → IsCoprime J d → ξ J = η J) →
      ∀ N : ℕ, ∑ k ∈ Icc 1 N, ‖qConvBridge ξ η k‖ * (k : ℝ) ^ (-(3 / 4 : ℝ)) ≤
        C * (d.absNorm : ℝ) ^ ε := by
  let degK := Module.finrank ℚ K
  let r : ℝ := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  have hr_pos : 0 < r := by unfold r; positivity
  have hr_lt : r < 1 := by
    unfold r
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  have hbase : Summable (fun k : ℕ => (k : ℝ) ^ degK * r ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one degK
      (by rw [Real.norm_of_nonneg hr_pos.le]; exact hr_lt)
  have hshift : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ degK * r ^ k) := by
    have h1 := (summable_nat_add_iff 1).mpr hbase
    refine (h1.mul_left r⁻¹).congr fun k => ?_
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp [hr_pos.ne']
  let S_tail : ℝ := 2 ^ (degK + 1) * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ degK * r ^ k) * r⁻¹ ^ 2
  have hS_tail_nn : 0 ≤ S_tail := by
    unfold S_tail
    exact mul_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)) (by positivity)
  have hp_tail (p : ℕ) (hp : p.Prime) (M : ℕ) :
      ∑ k ∈ Icc 2 M, (2 : ℝ) ^ (degK + 1) * ((k + 1 : ℕ) : ℝ) ^ degK *
        ((p ^ k : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) ≤ S_tail * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : (0 : ℝ) < p := by positivity
    have hterm (k : ℕ) (hk : k ∈ Icc 2 M) :
        (2 : ℝ) ^ (degK + 1) * ((k + 1 : ℕ) : ℝ) ^ degK * ((p ^ k : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) ≤
          (2 : ℝ) ^ (degK + 1) * (((k + 1 : ℕ) : ℝ) ^ degK * r ^ k) * r⁻¹ ^ 2 *
            (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
      have hpk : ((p ^ k : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) =
          (p : ℝ) ^ (-(3 / 2 : ℝ)) * (p : ℝ) ^ (-(3 / 4 : ℝ) * ((k - 2 : ℕ) : ℝ)) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul hp0.le,
          ← Real.rpow_add hp0]
        congr 1
        have : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub hk2]; norm_num
        rw [this]; ring
      have hrk : (p : ℝ) ^ (-(3 / 4 : ℝ) * ((k - 2 : ℕ) : ℝ)) ≤ r ^ k * r⁻¹ ^ 2 := by
        have h1 : (p : ℝ) ^ (-(3 / 4 : ℝ) * ((k - 2 : ℕ) : ℝ)) ≤
            (2 : ℝ) ^ (-(3 / 4 : ℝ) * ((k - 2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hp2
            (by nlinarith [Nat.cast_nonneg (α := ℝ) (k - 2)])
        refine h1.trans_eq ?_
        have h2 : (2 : ℝ) ^ (-(3 / 4 : ℝ) * ((k - 2 : ℕ) : ℝ)) = r ^ (k - 2) := by
          unfold r; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        rw [h2]
        have h3 : r ^ k = r ^ (k - 2) * r ^ 2 := by
          rw [← pow_add, Nat.sub_add_cancel hk2]
        rw [h3, mul_assoc, ← mul_pow, mul_inv_cancel₀ hr_pos.ne', one_pow, mul_one]
      rw [hpk]
      calc
        (2 : ℝ) ^ (degK + 1) * ((k + 1 : ℕ) : ℝ) ^ degK *
            ((p : ℝ) ^ (-(3 / 2 : ℝ)) * (p : ℝ) ^ (-(3 / 4 : ℝ) * ((k - 2 : ℕ) : ℝ)))
            ≤ (2 : ℝ) ^ (degK + 1) * ((k + 1 : ℕ) : ℝ) ^ degK *
              ((p : ℝ) ^ (-(3 / 2 : ℝ)) * (r ^ k * r⁻¹ ^ 2)) := by gcongr
        _ = _ := by ring
    calc
      ∑ k ∈ Icc 2 M, (2 : ℝ) ^ (degK + 1) * ((k + 1 : ℕ) : ℝ) ^ degK *
          ((p ^ k : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))
          ≤ ∑ k ∈ Icc 2 M, (2 : ℝ) ^ (degK + 1) * (((k + 1 : ℕ) : ℝ) ^ degK * r ^ k) *
            r⁻¹ ^ 2 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := sum_le_sum hterm
      _ = (2 : ℝ) ^ (degK + 1) * (∑ k ∈ Icc 2 M, ((k + 1 : ℕ) : ℝ) ^ degK * r ^ k) *
            r⁻¹ ^ 2 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [← sum_mul, ← sum_mul, ← mul_sum]
      _ ≤ S_tail * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
          unfold S_tail
          have hle := hshift.sum_le_tsum (Icc 2 M) (fun _ _ => by positivity)
          gcongr
  have hzeta32 : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    simpa only [Real.rpow_neg (Nat.cast_nonneg _), inv_eq_one_div] using
      Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)
  let Z32 : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))
  let C_bad : ℝ := 1 + 2 * (2 : ℝ) ^ degK + S_tail
  have hC_bad : 1 ≤ C_bad := by unfold C_bad; linarith [show 0 ≤ 2 * (2 : ℝ) ^ degK + S_tail by positivity]
  obtain ⟨A_om, hA_om, hsub_om⟩ := MaynardPrimePowerWindow.omega_subpower ⌈C_bad⌉₊ ε hε
  refine ⟨Real.exp (S_tail * Z32) * A_om, by positivity, ?_⟩
  intro d hd ξ η hξ hη hagree N
  let f : ℕ → ℝ := fun k => ‖qConvBridge ξ η k‖ * (k : ℝ) ^ (-(3 / 4 : ℝ))
  have hf0 : ∀ k, 0 ≤ f k := fun k => by unfold f; positivity
  have hf1 : f 1 = 1 := by simp [f, qConvBridge_one]
  have hfmul : ∀ m n, m.Coprime n → f (m * n) = f m * f n := by
    intro m n hc
    unfold f
    rw [qConvBridge_mul_coprime ξ η hc, norm_mul, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    ring
  have heuler := mul_sum_le_euler_prod hf0 hf1 hfmul N
  let S := (range (N + 1)).filter Nat.Prime
  have hfactor (p : ℕ) (hp : p ∈ S) :
      ∑ e ∈ range (N + 1), f (p ^ e) ≤
        if p ∣ d.absNorm then C_bad else Real.exp (S_tail * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
    have hpp : p.Prime := (mem_filter.mp hp).2
    have hsplit : ∑ e ∈ range (N + 1), f (p ^ e) =
        f 1 + (if 1 ≤ N then f p else 0) + ∑ e ∈ Icc 2 N, f (p ^ e) := by
      rcases N with _ | N'
      · simp
      · rcases N' with _ | N''
        · simp [sum_range_succ]
        · have h1 : range (N'' + 2 + 1) = {0, 1} ∪ Icc 2 (N'' + 2) := by
            ext e; simp only [mem_range, mem_union, mem_insert, mem_singleton, mem_Icc]; omega
          have hdisj : Disjoint ({0, 1} : Finset ℕ) (Icc 2 (N'' + 2)) := by
            rw [disjoint_left]; intro e he1 he2
            simp only [mem_insert, mem_singleton] at he1
            simp only [mem_Icc] at he2; omega
          rw [h1, sum_union hdisj, sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one,
            if_pos (by omega)]
    rw [hsplit, hf1]
    have htail_f : ∑ e ∈ Icc 2 N, f (p ^ e) ≤ S_tail * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
      refine (sum_le_sum fun e he => ?_).trans (hp_tail p hpp N)
      have he2 : 2 ≤ e := (mem_Icc.mp he).1
      have hcb : ‖qConvBridge ξ η (p ^ e)‖ ≤ (2 : ℝ) ^ (degK + 1) * ((e + 1 : ℕ) : ℝ) ^ degK := by
        rw [qConvBridge_prime_pow ξ η hpp he2]
        have h1 : ‖qDirCoeff η (p ^ e)‖ ≤ (qRepCount K (p ^ e) : ℝ) := by
          unfold qDirCoeff qRepCount
          exact (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 (fun J _ => hη J)).trans (by simp))
        have h2 : ‖qDirCoeff ξ p‖ ≤ (qRepCount K p : ℝ) := by
          unfold qDirCoeff qRepCount
          exact (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 (fun J _ => hξ J)).trans (by simp))
        have h3 : ‖qDirCoeff η (p ^ (e - 1))‖ ≤ (qRepCount K (p ^ (e - 1)) : ℝ) := by
          unfold qDirCoeff qRepCount
          exact (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 (fun J _ => hη J)).trans (by simp))
        have hr1 : (qRepCount K (p ^ e) : ℝ) ≤ ((e + 1 : ℕ) : ℝ) ^ degK := by
          exact_mod_cast qRepCount_prime_pow_le K hpp e
        have hr2 : (qRepCount K p : ℝ) ≤ (2 : ℝ) ^ degK := by
          have := qRepCount_prime_pow_le K hpp 1
          rw [pow_one] at this
          exact_mod_cast this
        have hr3 : (qRepCount K (p ^ (e - 1)) : ℝ) ≤ ((e + 1 : ℕ) : ℝ) ^ degK := by
          have := qRepCount_prime_pow_le K hpp (e - 1)
          have hsub : e - 1 + 1 ≤ e + 1 := by omega
          exact_mod_cast this.trans (Nat.pow_le_pow_left hsub degK)
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul]
        have hmul := mul_le_mul (h2.trans hr2) (h3.trans hr3) (norm_nonneg _) (by positivity)
        have h1' := h1.trans hr1
        have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ degK := one_le_pow₀ (by norm_num)
        rw [pow_succ]
        nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (e + 1)) degK]
      exact mul_le_mul_of_nonneg_right hcb (by positivity)
    by_cases hpd : p ∣ d.absNorm
    · rw [ite_eq_left hpd]
      have hfp : (if 1 ≤ N then f p else 0) ≤ 2 * (2 : ℝ) ^ degK := by
        by_cases h1N : 1 ≤ N
        · rw [if_pos h1N]
          unfold f
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_le
          have hpr : (p : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 := by
            rw [Real.rpow_neg (by positivity)]
            exact inv_le_one_of_one_le₀ (Real.one_le_rpow hp1 (by norm_num))
          refine (mul_le_of_le_one_right (norm_nonneg _) hpr).trans ?_
          rw [qConvBridge_prime ξ η hpp]
          have h1 : ‖qDirCoeff η p‖ ≤ (2 : ℝ) ^ degK := by
            have hq : ‖qDirCoeff η p‖ ≤ (qRepCount K p : ℝ) := by
              unfold qDirCoeff qRepCount
              exact (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 (fun J _ => hη J)).trans (by simp))
            have := qRepCount_prime_pow_le K hpp 1
            rw [pow_one] at this
            exact hq.trans (by exact_mod_cast this)
          have h2 : ‖qDirCoeff ξ p‖ ≤ (2 : ℝ) ^ degK := by
            have hq : ‖qDirCoeff ξ p‖ ≤ (qRepCount K p : ℝ) := by
              unfold qDirCoeff qRepCount
              exact (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 (fun J _ => hξ J)).trans (by simp))
            have := qRepCount_prime_pow_le K hpp 1
            rw [pow_one] at this
            exact hq.trans (by exact_mod_cast this)
          linarith [norm_sub_le (qDirCoeff η p) (qDirCoeff ξ p)]
        · rw [if_neg h1N]; positivity
      have hp32 : (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 := by
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_le
        rw [Real.rpow_neg (by positivity)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hp1 (by norm_num))
      have htail1 : S_tail * (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ S_tail :=
        mul_le_of_le_one_right hS_tail_nn hp32
      have htail_le : ∑ e ∈ Icc 2 N, f (p ^ e) ≤ S_tail := htail_f.trans htail1
      dsimp only [C_bad]
      linarith only [hfp, htail_le]
    · rw [ite_eq_right hpd]
      have hfp0 : f p = 0 := by
        unfold f
        have hqeq : qDirCoeff ξ p = qDirCoeff η p := by
          refine sum_congr rfl fun J hJ => ?_
          obtain ⟨hJ0, hJp⟩ := mem_idealLayer.mp hJ
          apply hagree J hJ0
          rw [← ideal_isRelPrime_iff_isCoprime]
          exact isRelPrime_of_coprime_absNorm hJ0 hd (by rw [hJp]; exact hpp.coprime_iff_not_dvd.mpr hpd)
        rw [qConvBridge_prime ξ η hpp, hqeq, sub_self, norm_zero, zero_mul]
      have hite0 : (if 1 ≤ N then f p else 0) = 0 := by rw [hfp0, ite_self]
      rw [hite0, add_zero]
      linarith only [htail_f, Real.add_one_le_exp (S_tail * (p : ℝ) ^ (-(3 / 2 : ℝ)))]
  refine heuler.trans ?_
  calc
    ∏ p ∈ S, ∑ e ∈ range (N + 1), f (p ^ e)
        ≤ ∏ p ∈ S, (if p ∣ d.absNorm then C_bad else Real.exp (S_tail * (p : ℝ) ^ (-(3 / 2 : ℝ)))) := by
      gcongr with p hp
      exact hfactor p hp
    _ = (∏ p ∈ S.filter (fun p => p ∣ d.absNorm), C_bad) *
          (∏ p ∈ S.filter (fun p => ¬ p ∣ d.absNorm), Real.exp (S_tail * (p : ℝ) ^ (-(3 / 2 : ℝ)))) := by
      rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => p ∣ d.absNorm)]
      congr 1
      · exact Finset.prod_congr rfl fun p hp => if_pos (mem_filter.mp hp).2
      · exact Finset.prod_congr rfl fun p hp => if_neg (mem_filter.mp hp).2
    _ ≤ (A_om * (d.absNorm : ℝ) ^ ε) * Real.exp (S_tail * Z32) := by
      refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)
      · rw [prod_const]
        have hsub : S.filter (fun p => p ∣ d.absNorm) ⊆ d.absNorm.primeFactors := by
          intro p hp
          have h1 := mem_filter.mp hp
          have hpp := (mem_filter.mp h1.1).2
          exact Nat.mem_primeFactors.mpr ⟨hpp, h1.2, (CMGold.absNorm_pos hd).ne'⟩
        have hcard := card_le_card hsub
        calc
          C_bad ^ (S.filter (fun p => p ∣ d.absNorm)).card
              ≤ C_bad ^ d.absNorm.primeFactors.card := pow_le_pow_right₀ hC_bad hcard
          _ ≤ ((⌈C_bad⌉₊ : ℕ) : ℝ) ^ d.absNorm.primeFactors.card :=
              pow_le_pow_left₀ (by linarith) (Nat.le_ceil C_bad) _
          _ ≤ A_om * (d.absNorm : ℝ) ^ ε := hsub_om d.absNorm (CMGold.absNorm_pos hd)
      · rw [← Real.exp_sum]
        apply Real.exp_le_exp.mpr
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (hzeta32.sum_le_tsum _ (fun _ _ => by positivity)) hS_tail_nn
    _ = Real.exp (S_tail * Z32) * A_om * (d.absNorm : ℝ) ^ ε := by ring

theorem natMu_saving_of_idealMu_saving (K : Type) [Field K] [NumberField K]
    {P : ℝ → (Ideal (𝓞 K) →*₀ ℂ) → Prop}
    {E A : ℝ} (hE : 0 < E) (hA : 0 < A)
    (hsave : ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop, ∀ (D : ℝ) (η : Ideal (𝓞 K) →*₀ ℂ),
      P D η →
      ‖∑ J ∈ idealBall K ⌊x⌋₊, (idealMu J : ℂ) * η J‖ ≤ B * D ^ E * x / (Real.log x) ^ A) :
    ∃ B' : ℝ, 0 < B' ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (D : ℝ) (d : Ideal (𝓞 K)), d ≠ 0 → 1 ≤ D →
      ∀ (ξ η : Ideal (𝓞 K) →*₀ ℂ), P D η → (∀ J, ‖ξ J‖ ≤ 1) → (∀ J, ‖η J‖ ≤ 1) →
      (∀ J, J ≠ 0 → IsCoprime J d → ξ J = η J) →
      ‖∑ J ∈ idealBall K ⌊x⌋₊, (ArithmeticFunction.moebius J.absNorm : ℂ) * ξ J‖ ≤
        B' * (d.absNorm : ℝ) ^ E * D ^ E * x / (Real.log x) ^ (A / 4) := by
  obtain ⟨B, hB, hS⟩ := hsave
  obtain ⟨C, hC, hconv⟩ := convBridge_rpow_sum_bound K E hE
  obtain ⟨δ₀, C₀, hδ₀, _, hC₀, hcount⟩ := MaynardIdealDesmooth.ideal_count_power_saving K
  let R := dedekindZeta_residue K
  have hR : 0 < R := dedekindZeta_residue_pos K
  have htriv (N : ℕ) : ((idealBall K N).card : ℝ) ≤ (R + C₀) * N := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have he : idealBall K 0 = ∅ := by
        ext I; simp only [mem_idealBall, notMem_empty, iff_false]
        exact fun h => (CMGold.absNorm_pos h.1).not_ge h.2
      simp [he]
    · have hc := (abs_le.mp (hcount N hN)).2
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hpow : (N : ℝ) ^ (1 - δ₀) ≤ N := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : 1 - δ₀ ≤ 1)
      have hC0_nn : 0 ≤ C₀ := zero_le_one.trans hC₀
      nlinarith
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hS
  let X₁ := max (max X₀ 2) (Real.exp 2)
  have hX₁_pos : 0 < X₁ := by
    have : (2 : ℝ) ≤ X₁ := (le_max_right X₀ 2).trans (le_max_left _ _)
    linarith
  have hcut_large : ∀ᶠ x : ℝ in atTop,
      X₁ ≤ x / (Real.log x) ^ A ∧ (Real.log x) ^ A ≤ Real.sqrt x := by
    have h1 := (isLittleO_log_rpow_rpow_atTop A (show (0 : ℝ) < 1 / 2 by norm_num)).bound
      (show (0 : ℝ) < min 1 (1 / X₁) by positivity)
    filter_upwards [h1, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hx0 : 0 < x := zero_lt_one.trans hx1
    have hl0 : 0 < Real.log x := Real.log_pos hx1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hx
    have hle1 : (Real.log x) ^ A ≤ x ^ (1 / 2 : ℝ) :=
      hx.trans (by
        have := mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) (1 / X₁)) (by positivity : 0 ≤ x ^ (1 / 2 : ℝ))
        simpa only [one_mul] using this)
    have hle2 : (Real.log x) ^ A ≤ (1 / X₁) * x ^ (1 / 2 : ℝ) :=
      hx.trans (mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (1 / X₁)) (by positivity))
    refine ⟨?_, by rwa [Real.sqrt_eq_rpow]⟩
    rw [le_div_iff₀ (by positivity)]
    have hsqrt_le : x ^ (1 / 2 : ℝ) ≤ x := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have h2 : X₁ * (Real.log x) ^ A ≤ x ^ (1 / 2 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hle2 hX₁_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hX₁_pos.ne', one_mul] at this
    exact h2.trans hsqrt_le
  refine ⟨C * (2 ^ A * B + (R + C₀)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℝ), hcut_large] with x hx4 ⟨hcut1, hcut2⟩
  intro D d hd hD ξ η hP hξ hη hagree
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hl0 : 0 < Real.log x := Real.log_pos hx1
  have hl1 : 1 ≤ Real.log x := by
    have : Real.exp 1 ≤ x := (Real.exp_one_lt_d9.le).trans (by linarith)
    exact (Real.log_le_log (Real.exp_pos 1) this).trans_eq' (Real.log_exp 1)
  have hd1 : (1 : ℝ) ≤ d.absNorm := by exact_mod_cast CMGold.absNorm_pos hd
  have hDE : 1 ≤ D ^ E := Real.one_le_rpow hD hE.le
  let H := ⌊(Real.log x) ^ A⌋₊
  rw [sum_idealBall_natMu, sum_Icc_qNatMuCoeff_eq_conv ξ η ⌊x⌋₊]
  refine (norm_sum_le _ _).trans ?_
  have hsplit : (∑ k ∈ Icc 1 ⌊x⌋₊, ‖qConvBridge ξ η k * ∑ m ∈ Icc 1 (⌊x⌋₊ / k), qMuCoeff η m‖) =
      (∑ k ∈ (Icc 1 ⌊x⌋₊).filter (fun k => k ≤ H), ‖qConvBridge ξ η k * ∑ m ∈ Icc 1 (⌊x⌋₊ / k), qMuCoeff η m‖) +
      (∑ k ∈ (Icc 1 ⌊x⌋₊).filter (fun k => ¬ k ≤ H), ‖qConvBridge ξ η k * ∑ m ∈ Icc 1 (⌊x⌋₊ / k), qMuCoeff η m‖) :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hlow : (∑ k ∈ (Icc 1 ⌊x⌋₊).filter (fun k => k ≤ H),
      ‖qConvBridge ξ η k * ∑ m ∈ Icc 1 (⌊x⌋₊ / k), qMuCoeff η m‖) ≤
      (2 ^ A * B * D ^ E * x / (Real.log x) ^ A) *
        (∑ k ∈ Icc 1 ⌊x⌋₊, ‖qConvBridge ξ η k‖ * (k : ℝ) ^ (-(3 / 4 : ℝ))) := by
    rw [mul_sum]
    refine (sum_le_sum fun k hk => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => by positivity))
    have hk1 : 1 ≤ k := (mem_Icc.mp (mem_filter.mp hk).1).1
    have hkH : k ≤ H := (mem_filter.mp hk).2
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hk_le : (k : ℝ) ≤ (Real.log x) ^ A :=
      (Nat.cast_le.mpr hkH).trans (Nat.floor_le (by positivity))
    have hxk : X₁ ≤ x / k :=
      hcut1.trans (div_le_div_of_nonneg_left hx0.le hk0 hk_le)
    have hxk_ge : X₀ ≤ x / k := ((le_max_left X₀ 2).trans (le_max_left _ _)).trans hxk
    have hlog_xk : Real.log x / 2 ≤ Real.log (x / k) := by
      have hk_sq : (k : ℝ) ≤ Real.sqrt x := hk_le.trans hcut2
      have h1 : Real.sqrt x ≤ x / k := by
        rw [le_div_iff₀ hk0]
        calc Real.sqrt x * k ≤ Real.sqrt x * Real.sqrt x := by gcongr
          _ = x := Real.mul_self_sqrt hx0.le
      have h2 := Real.log_le_log (Real.sqrt_pos.mpr hx0) h1
      rwa [Real.log_sqrt hx0.le] at h2
    have hlog_xk_pos : 0 < Real.log (x / k) := by linarith
    have hfl_eq : ⌊x / (k : ℝ)⌋₊ = ⌊x⌋₊ / k := by
      rw [Nat.floor_eq_iff (by positivity)]
      constructor
      · exact (Nat.cast_div_le).trans (div_le_div_of_nonneg_right (Nat.floor_le hx0.le) hk0.le)
      · rw [div_lt_iff₀ hk0]
        have h1 : (⌊x⌋₊ : ℝ) + 1 ≤ ((⌊x⌋₊ / k + 1 : ℕ) : ℝ) * k := by
          have : ⌊x⌋₊ + 1 ≤ (⌊x⌋₊ / k + 1) * k := by
            rw [add_mul, one_mul]
            exact Nat.lt_div_mul_add hk1
          exact_mod_cast this
        push_cast at h1
        linarith [Nat.lt_floor_add_one x]
    have hinner := hX₀ (x / k) hxk_ge D η hP
    rw [sum_idealBall_idealMu, ← Icc_succ_left_eq_Ioc, hfl_eq] at hinner
    have hnorm_in : ‖∑ m ∈ Icc 1 (⌊x⌋₊ / k), qMuCoeff η m‖ ≤
        2 ^ A * B * D ^ E * x / (Real.log x) ^ A * (k : ℝ) ^ (-(3 / 4 : ℝ)) := by
      refine hinner.trans ?_
      have hpow_log : (Real.log x / 2) ^ A ≤ (Real.log (x / k)) ^ A :=
        Real.rpow_le_rpow (by positivity) hlog_xk hA.le
      rw [Real.div_rpow hl0.le (by norm_num : (0 : ℝ) ≤ 2)] at hpow_log
      have hdiv_log : B * D ^ E * (x / k) / (Real.log (x / k)) ^ A ≤
          B * D ^ E * (x / k) / ((Real.log x) ^ A / (2 : ℝ) ^ A) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_log
      refine hdiv_log.trans ?_
      have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hkr : (k : ℝ)⁻¹ ≤ (k : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rw [Real.rpow_neg hk0.le]
        have : (k : ℝ) ^ (3 / 4 : ℝ) ≤ (k : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hk1' (by norm_num)
        rw [Real.rpow_one] at this
        exact inv_anti₀ (by positivity) this
      have heq1 : B * D ^ E * (x / k) / ((Real.log x) ^ A / (2 : ℝ) ^ A) =
          (2 ^ A * B * D ^ E * x / (Real.log x) ^ A) * (k : ℝ)⁻¹ := by
        field_simp
      rw [heq1]
      exact mul_le_mul_of_nonneg_left hkr (by positivity)
    rw [norm_mul]
    calc
      ‖qConvBridge ξ η k‖ * ‖∑ m ∈ Icc 1 (⌊x⌋₊ / k), qMuCoeff η m‖
          ≤ ‖qConvBridge ξ η k‖ * (2 ^ A * B * D ^ E * x / (Real.log x) ^ A * (k : ℝ) ^ (-(3 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left hnorm_in (norm_nonneg _)
      _ = _ := by ring
  have hhigh : (∑ k ∈ (Icc 1 ⌊x⌋₊).filter (fun k => ¬ k ≤ H),
      ‖qConvBridge ξ η k * ∑ m ∈ Icc 1 (⌊x⌋₊ / k), qMuCoeff η m‖) ≤
      ((R + C₀) * x / (Real.log x) ^ (A / 4)) *
        (∑ k ∈ Icc 1 ⌊x⌋₊, ‖qConvBridge ξ η k‖ * (k : ℝ) ^ (-(3 / 4 : ℝ))) := by
    rw [mul_sum]
    refine (sum_le_sum fun k hk => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => by positivity))
    have hk1 : 1 ≤ k := (mem_Icc.mp (mem_filter.mp hk).1).1
    have hkH : H < k := not_le.mp (mem_filter.mp hk).2
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hk_gt : (Real.log x) ^ A < k := by
      have h1 : (H : ℝ) + 1 ≤ k := by exact_mod_cast hkH
      linarith [Nat.lt_floor_add_one ((Real.log x) ^ A)]
    have hinner_triv : ‖∑ m ∈ Icc 1 (⌊x⌋₊ / k), qMuCoeff η m‖ ≤ (R + C₀) * (x / k) := by
      have h1 : ‖∑ m ∈ Icc 1 (⌊x⌋₊ / k), qMuCoeff η m‖ ≤ ∑ m ∈ Icc 1 (⌊x⌋₊ / k), (qRepCount K m : ℝ) :=
        (norm_sum_le _ _).trans (sum_le_sum fun m _ => norm_qMuCoeff_le hη m)
      rw [← Nat.cast_sum, ← card_idealBall_eq_sum_qRepCount] at h1
      refine h1.trans ((htriv (⌊x⌋₊ / k)).trans ?_)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hdiv_le : ((⌊x⌋₊ / k : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) / k := Nat.cast_div_le
      exact hdiv_le.trans (div_le_div_of_nonneg_right (Nat.floor_le hx0.le) hk0.le)
    have hpow_k : (k : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (Real.log x) ^ (-(A / 4)) := by
      rw [Real.rpow_neg hk0.le, Real.rpow_neg hl0.le]
      apply inv_anti₀ (by positivity)
      have h1 : ((Real.log x) ^ A) ^ (1 / 4 : ℝ) ≤ (k : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hk_gt.le (by norm_num)
      rwa [← Real.rpow_mul hl0.le, show A * (1 / 4 : ℝ) = A / 4 by ring] at h1
    rw [norm_mul]
    calc
      ‖qConvBridge ξ η k‖ * ‖∑ m ∈ Icc 1 (⌊x⌋₊ / k), qMuCoeff η m‖
          ≤ ‖qConvBridge ξ η k‖ * ((R + C₀) * (x / k)) :=
        mul_le_mul_of_nonneg_left hinner_triv (norm_nonneg _)
      _ = (R + C₀) * x * (‖qConvBridge ξ η k‖ * (k : ℝ) ^ (-(3 / 4 : ℝ))) * (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
        have hkeq : (k : ℝ) ^ (-(3 / 4 : ℝ)) * (k : ℝ) ^ (-(1 / 4 : ℝ)) = (k : ℝ)⁻¹ := by
          rw [← Real.rpow_add hk0, show -(3 / 4 : ℝ) + -(1 / 4 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
        rw [div_eq_mul_inv, ← hkeq]; ring
      _ ≤ (R + C₀) * x * (‖qConvBridge ξ η k‖ * (k : ℝ) ^ (-(3 / 4 : ℝ))) * (Real.log x) ^ (-(A / 4)) := by
        gcongr
      _ = _ := by rw [Real.rpow_neg hl0.le, ← div_eq_mul_inv]; ring
  have hsum_le := hconv d hd ξ η hξ hη hagree ⌊x⌋₊
  have hlog_cmp : (Real.log x) ^ (A / 4) ≤ (Real.log x) ^ A :=
    Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
  have hlow' : 2 ^ A * B * D ^ E * x / (Real.log x) ^ A ≤
      2 ^ A * B * D ^ E * x / (Real.log x) ^ (A / 4) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_cmp
  have hhigh' : (R + C₀) * x / (Real.log x) ^ (A / 4) ≤
      (R + C₀) * D ^ E * x / (Real.log x) ^ (A / 4) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : 0 ≤ (R + C₀) * x := by positivity
    nlinarith
  have hcomb : (2 ^ A * B * D ^ E * x / (Real.log x) ^ A + (R + C₀) * x / (Real.log x) ^ (A / 4)) *
      (∑ k ∈ Icc 1 ⌊x⌋₊, ‖qConvBridge ξ η k‖ * (k : ℝ) ^ (-(3 / 4 : ℝ))) ≤
      (C * (2 ^ A * B + (R + C₀))) * (d.absNorm : ℝ) ^ E * D ^ E * x / (Real.log x) ^ (A / 4) := by
    calc
      _ ≤ ((2 ^ A * B + (R + C₀)) * D ^ E * x / (Real.log x) ^ (A / 4)) * (C * (d.absNorm : ℝ) ^ E) := by
        refine mul_le_mul ?_ hsum_le (sum_nonneg fun _ _ => by positivity) (by positivity)
        have : 2 ^ A * B * D ^ E * x / (Real.log x) ^ (A / 4) +
            (R + C₀) * D ^ E * x / (Real.log x) ^ (A / 4) =
            (2 ^ A * B + (R + C₀)) * D ^ E * x / (Real.log x) ^ (A / 4) := by ring
        linarith
      _ = _ := by ring
  linarith

/-! ### Section 5: Unified angular nat-Mobius saving theorem for arbitrary number fields -/

theorem angular_natMu_uniform (K : Type) [Field K] [NumberField K]
    (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ d : Ideal (𝓞 K), d ≠ 0 → (d.absNorm : ℝ) ≤ (Real.log x) ^ B →
      ∀ χ : MulChar (𝓞 K ⧸ d) ℂ,
      ∀ {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L → L ≤ (Real.log x) ^ B →
      ((∃ a : 𝓞 K, a ≠ 0 ∧ ψ (emb a) ^ 2 ≠ 1) ∨ ψ = fun _ => 1) →
      ∀ ξ : Ideal (𝓞 K) →*₀ ℂ, AngularRealizes χ ψ ξ →
      ‖∑ J ∈ idealBall K ⌊x⌋₊, (ArithmeticFunction.moebius J.absNorm : ℂ) * ξ J‖ ≤
        C * x / (Real.log x) ^ A := by
  obtain ⟨hδ, hu⟩ := saving_bounds K
  -- Case 1: nonquadratic angular (PairBound)
  obtain ⟨C₁, D₁, hC₁, hpair⟩ := angular_pair_bound_of_mode K
  let E₁ : ℝ := 1 / ((D₁ + 1 : ℕ) : ℝ)
  have hE₁ : 0 < E₁ := by unfold E₁; positivity
  have hsave1 := idealMu_saving_of_uniform_strip K hδ hu (nonquadratic_uniform_strip K hδ hu)
    E₁ hE₁ (4 * (2 * B + A)) (by positivity)
  obtain ⟨B₁, hB₁, hnat1⟩ := natMu_saving_of_idealMu_saving K hE₁ (by positivity) hsave1
  -- Case 2: signed / finite ray (χ ≠ 1, ψ = 1)
  obtain ⟨C₂, M₂, hC₂, hstrip2⟩ := signed_uniform_strip K
  let E₂ : ℝ := 1 / ((M₂ + 1 : ℕ) : ℝ)
  have hE₂ : 0 < E₂ := by unfold E₂; positivity
  have hsave2 := idealMu_saving_of_uniform_strip K hδ hu hstrip2
    E₂ hE₂ (4 * (B + A)) (by positivity)
  obtain ⟨B₂, hB₂, hnat2⟩ := natMu_saving_of_idealMu_saving K hE₂ (by positivity) hsave2
  -- Case 3: principal mod d (χ = 1, ψ = 1), finitely many class characters ρ
  let : Finite (MaynardClassChar.Character K) :=
    Finite.of_equiv _ (MaynardClassChar.dual K).toEquiv
  let : Fintype (MaynardClassChar.Character K) := Fintype.ofFinite _
  have hclass (ρ : MaynardClassChar.Character K) :
      ∃ B₃ : ℝ, 0 < B₃ ∧ ∀ᶠ x : ℝ in atTop,
        ∀ d : Ideal (𝓞 K), d ≠ 0 →
        ∀ ξ : Ideal (𝓞 K) →*₀ ℂ, (∀ J, ‖ξ J‖ ≤ 1) →
        (∀ J, J ≠ 0 → IsCoprime J d → ξ J = MaynardClassChar.idealTwist ρ J) →
        ‖∑ J ∈ idealBall K ⌊x⌋₊, (ArithmeticFunction.moebius J.absNorm : ℂ) * ξ J‖ ≤
          B₃ * (d.absNorm : ℝ) ^ (1 : ℝ) * x / (Real.log x) ^ (B + A) := by
    let Pρ : ℝ → (Ideal (𝓞 K) →*₀ ℂ) → Prop :=
      fun D η => D = 1 ∧ η = MaynardClassChar.idealTwist ρ
    have hsρ : ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ᶠ x : ℝ in atTop, ∀ (D : ℝ) (η : Ideal (𝓞 K) →*₀ ℂ),
        Pρ D η → ‖∑ J ∈ idealBall K ⌊x⌋₊, (idealMu J : ℂ) * η J‖ ≤
          B₀ * D ^ (1 : ℝ) * x / (Real.log x) ^ (4 * (B + A)) := by
      obtain ⟨B₀, hB₀, hs⟩ := idealMu_saving_class_twist K ρ (4 * (B + A)) (by positivity)
      refine ⟨B₀, hB₀, ?_⟩
      filter_upwards [hs] with x hx
      rintro _ _ ⟨rfl, rfl⟩
      simpa only [Real.rpow_one, mul_one] using hx
    obtain ⟨B₃, hB₃, hnat3⟩ := natMu_saving_of_idealMu_saving K zero_lt_one (by positivity) hsρ
    refine ⟨B₃, hB₃, ?_⟩
    filter_upwards [hnat3] with x hx
    intro d hd ξ hξ hag
    have h := hx 1 d hd le_rfl ξ (MaynardClassChar.idealTwist ρ) ⟨rfl, rfl⟩ hξ
      (MaynardClassChar.norm_idealTwist ρ) hag
    simpa only [Real.one_rpow, mul_one, show 4 * (B + A) / 4 = B + A by ring] using h
  choose B₃ hB₃ hnat3 using hclass
  have hnat3_all : ∀ᶠ x : ℝ in atTop, ∀ ρ : MaynardClassChar.Character K,
      ∀ d : Ideal (𝓞 K), d ≠ 0 →
      ∀ ξ : Ideal (𝓞 K) →*₀ ℂ, (∀ J, ‖ξ J‖ ≤ 1) →
      (∀ J, J ≠ 0 → IsCoprime J d → ξ J = MaynardClassChar.idealTwist ρ J) →
      ‖∑ J ∈ idealBall K ⌊x⌋₊, (ArithmeticFunction.moebius J.absNorm : ℂ) * ξ J‖ ≤
        B₃ ρ * (d.absNorm : ℝ) ^ (1 : ℝ) * x / (Real.log x) ^ (B + A) :=
    Filter.eventually_all.mpr hnat3
  let M₃ : ℝ := ∑ ρ : MaynardClassChar.Character K, B₃ ρ
  have hM₃_pos : 0 < M₃ := by
    have : 0 < B₃ 1 := hB₃ 1
    exact this.trans_le (single_le_sum (fun ρ _ => (hB₃ ρ).le) (mem_univ 1))
  let Ctot : ℝ := max (max (B₁ * C₁ ^ E₁) (B₂ * C₂ ^ E₂)) M₃
  refine ⟨Ctot, by positivity, ?_⟩
  filter_upwards [hnat1, hnat2, hnat3_all, eventually_gt_atTop (1 : ℝ)] with x hx1 hx2 hx3 hgt1
  intro d hd hdB χ ψ L hψ hLB hmode ξ hξ
  have hx0 : 0 < x := zero_lt_one.trans hgt1
  have hl0 : 0 < Real.log x := Real.log_pos hgt1
  have hL1 : 1 ≤ L := hψ.one_le
  have hd1 : (1 : ℝ) ≤ d.absNorm := by exact_mod_cast CMGold.absNorm_pos hd
  have hξnorm := hξ.norm_le hd hψ
  rcases hmode with hpsi2 | hpsi1
  · -- Case 1: nonquadratic angular
    have hpb := hpair d hd χ hψ (Or.inr hpsi2) ξ hξ
    let D := C₁ * L * (d.absNorm : ℝ) ^ D₁
    have hD1 : 1 ≤ D := hpb.one_le
    have hstep := hx1 D (1 : Ideal (𝓞 K)) one_ne_zero hD1 ξ ξ ⟨ξ * ξ, hpb⟩ hξnorm hξnorm
      (fun _ _ _ => rfl)
    rw [Ideal.one_eq_top, Ideal.absNorm_top, Nat.cast_one, Real.one_rpow, mul_one,
      show 4 * (2 * B + A) / 4 = 2 * B + A by ring] at hstep
    have hD_le : D ^ E₁ ≤ C₁ ^ E₁ * (L * (d.absNorm : ℝ)) := by
      have h1 : D ≤ C₁ * (L * (d.absNorm : ℝ)) ^ (D₁ + 1) := by
        unfold D
        rw [mul_assoc, mul_pow]
        have hLpow : L ≤ L ^ (D₁ + 1) := by
          simpa only [pow_one] using pow_le_pow_right₀ hL1 (by omega : 1 ≤ D₁ + 1)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hLpow (pow_le_pow_right₀ hd1 (Nat.le_succ D₁)) (by positivity) (by positivity))
          (zero_le_one.trans hC₁)
      refine (Real.rpow_le_rpow (by positivity) h1 hE₁.le).trans_eq ?_
      rw [Real.mul_rpow (zero_le_one.trans hC₁) (by positivity),
        ← Real.rpow_natCast_mul (by positivity),
        show ((D₁ + 1 : ℕ) : ℝ) * E₁ = 1 by unfold E₁; field_simp, Real.rpow_one]
    have hLd : L * (d.absNorm : ℝ) ≤ (Real.log x) ^ (2 * B) := by
      rw [show (2 : ℝ) * B = B + B by ring, Real.rpow_add hl0]
      exact mul_le_mul hLB hdB (by positivity) (by positivity)
    refine hstep.trans ?_
    have hCtot : B₁ * C₁ ^ E₁ ≤ Ctot := (le_max_left _ _).trans (le_max_left _ _)
    rw [Real.rpow_add hl0]
    calc
      B₁ * D ^ E₁ * x / ((Real.log x) ^ (2 * B) * (Real.log x) ^ A)
          ≤ B₁ * (C₁ ^ E₁ * (Real.log x) ^ (2 * B)) * x /
            ((Real.log x) ^ (2 * B) * (Real.log x) ^ A) := by
        have h1 : D ^ E₁ ≤ C₁ ^ E₁ * (Real.log x) ^ (2 * B) :=
          hD_le.trans (mul_le_mul_of_nonneg_left hLd (by positivity))
        gcongr
      _ = (B₁ * C₁ ^ E₁) * x / (Real.log x) ^ A := by field_simp
      _ ≤ Ctot * x / (Real.log x) ^ A := by gcongr
  · -- Case 2 & 3: ψ = 1
    subst hpsi1
    have hsign_eq : (fun _ : Arch K => (1 : ℂ)) = signMode (1 : Signs K →* ℂ) := by
      funext y
      simp [signMode, signPlaces]
    rw [hsign_eq] at hξ
    by_cases hχ : χ = 1
    · -- Case 3: χ = 1, ψ = 1
      subst hχ
      have hreal : Realizes (1 : MulChar (𝓞 K ⧸ d) ℂ) ξ := sign_trivial_iff.mp hξ
      obtain ⟨ρ, hρ⟩ := principal_descent hd hreal
      have hag : ∀ J : Ideal (𝓞 K), J ≠ 0 → IsCoprime J d →
          ξ J = MaynardClassChar.idealTwist ρ J := by
        intro J hJ hcop
        exact (hρ J ((hreal.support hJ).mpr hcop)).symm
      have hstep := hx3 ρ d hd ξ hξnorm hag
      rw [Real.rpow_one, Real.rpow_add hl0] at hstep
      have hB3_le : B₃ ρ ≤ Ctot :=
        (single_le_sum (fun r _ => (hB₃ r).le) (mem_univ ρ)).trans (le_max_right _ _)
      refine hstep.trans ?_
      calc
        B₃ ρ * (d.absNorm : ℝ) * x / ((Real.log x) ^ B * (Real.log x) ^ A)
            ≤ Ctot * (Real.log x) ^ B * x / ((Real.log x) ^ B * (Real.log x) ^ A) := by gcongr
        _ = Ctot * x / (Real.log x) ^ A := by field_simp
    · -- Case 2: χ ≠ 1, ψ = 1
      let D := C₂ * (d.absNorm : ℝ) ^ (M₂ + 1)
      have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le hC₂ (one_le_pow₀ hd1)
      have hmem : signedRayFamily K C₂ M₂ D ξ := ⟨d, hd, χ, 1, Or.inl hχ, hξ, rfl⟩
      have hstep := hx2 D (1 : Ideal (𝓞 K)) one_ne_zero hD1 ξ ξ hmem hξnorm hξnorm
        (fun _ _ _ => rfl)
      rw [Ideal.one_eq_top, Ideal.absNorm_top, Nat.cast_one, Real.one_rpow, mul_one,
        show 4 * (B + A) / 4 = B + A by ring] at hstep
      have hD_le : D ^ E₂ = C₂ ^ E₂ * (d.absNorm : ℝ) := by
        unfold D
        rw [Real.mul_rpow (zero_le_one.trans hC₂) (by positivity),
          ← Real.rpow_natCast_mul (by positivity),
          show ((M₂ + 1 : ℕ) : ℝ) * E₂ = 1 by unfold E₂; field_simp, Real.rpow_one]
      rw [hD_le, Real.rpow_add hl0] at hstep
      have hCtot : B₂ * C₂ ^ E₂ ≤ Ctot := (le_max_right _ _).trans (le_max_left _ _)
      refine hstep.trans ?_
      calc
        B₂ * (C₂ ^ E₂ * (d.absNorm : ℝ)) * x / ((Real.log x) ^ B * (Real.log x) ^ A)
            ≤ (B₂ * C₂ ^ E₂) * (Real.log x) ^ B * x / ((Real.log x) ^ B * (Real.log x) ^ A) := by
          rw [← mul_assoc]; gcongr
        _ = (B₂ * C₂ ^ E₂) * x / (Real.log x) ^ A := by field_simp
        _ ≤ Ctot * x / (Real.log x) ^ A := by gcongr

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux