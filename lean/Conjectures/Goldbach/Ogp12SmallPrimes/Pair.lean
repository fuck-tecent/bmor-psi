import Conjectures.Goldbach.Ogp12SmallPrimes.Zeta
import Conjectures.Goldbach.Ogp12SmallPrimes.AngularTransfer

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform

open NumberField Complex Filter Topology Finset Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open CMGold MaynardIdealAnalytic MaynardRiesz MaynardHeckeBoundary MaynardFiniteRay MaynardClassChar
open OAI.LargePrimeGaps
open scoped Classical nonZeroDivisors
noncomputable section

variable {δ : ℝ}

theorem pair_lower (hδ : 0 < δ) (hu : δ ≤ 1/2) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
      ∀ D : ℝ, |(discr K : ℝ)| ≤ D → ∀ (ξ η : Ideal (𝓞 K) →*₀ ℂ), PairBound ξ η δ D →
      ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        c / (D*(|t|+2))^ε ≤ ‖qLFunction ξ ((σ:ℂ)+I*t)‖ := by
  obtain ⟨A,hA,hzeta⟩ := quad_zeta_bound (by positivity : 0 < ε/8) (by linarith)
  obtain ⟨B,v,hB,hv,hupper⟩ := quad_derivative hδ hu
    (by positivity : 0 < ε/8) (by linarith)
  let M := 1297+A+B*(4:ℝ)^(ε/8)
  have hMB : B*(4:ℝ)^(ε/8) ≤ M := le_add_of_nonneg_left (by positivity)
  have hMA : A ≤ M := by unfold M; linarith [show 0 < B*(4:ℝ)^(ε/8) by positivity]
  have hM : 1296 < M := by unfold M; linarith [show 0 < B*(4:ℝ)^(ε/8) by positivity]
  have hM0 : 0 < M := by linarith
  refine ⟨1/M^8,by positivity,?_⟩
  intro K _ _ hK D hdisc ξ η h σ t hσ hσ'
  let T := D*(|t|+2)
  let P := T^(ε/8)
  have hD := h.one_le
  have hD0 := zero_lt_one.trans_le hD
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le hD (by linarith [abs_nonneg t])
  have hT0 := zero_lt_one.trans_le hT
  have hP : 1 ≤ P := Real.one_le_rpow hT (by positivity)
  have hP0 := zero_lt_one.trans_le hP
  have hY := hM.trans_le (le_mul_of_one_le_right hM0.le hP)
  have hc (s : ℂ) (hs : ‖s‖+2 ≤ 4*(|t|+2)) : B*(D*(‖s‖+2))^(ε/8) ≤ M*P := by
    have ht : D*(‖s‖+2) ≤ 4*T :=
      (mul_le_mul_of_nonneg_left hs hD0.le).trans_eq (by unfold T; ring)
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ht (by positivity)) hB.le).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hT0.le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hMB hP0.le
  have hd (s : ℂ) (hs : 1 ≤ s.re) : DifferentiableAt ℂ (qLFunction ξ) s :=
    qLFunction_differentiableAt hδ hu hD h.bound (by linarith)
  have hder (s : ℂ) (hs : 1 ≤ s.re) (hl : ‖s‖+2 ≤ 4*(|t|+2)) :
      ‖deriv (qLFunction ξ) s‖ ≤ M*P :=
    (hupper K hK ξ h.norm hD h.bound s (by linarith)).2.trans (hc s hl)
  have sample (τ : ℝ) (hτ : 1+1/(M*P)^9 ≤ τ) (hu' : τ ≤ 2) :
      6/(M*P)^8 ≤ ‖qLFunction ξ (τ+I*t)‖ := by
    have hτ0 : 1 < τ := (lt_add_of_pos_right _ (by positivity)).trans_le hτ
    have hτ1 : 1/(M*P)^9 ≤ τ-1 := by linarith
    have hs : 1 < ((τ:ℂ)+2*I*t).re := by simpa using hτ0
    have hn : ‖(τ:ℂ)+2*I*t‖+2 ≤ 4*(|t|+2) := by
      apply (add_le_add_left (norm_le_abs_re_add_abs_im _) 2).trans
      norm_num [abs_mul,abs_of_nonneg (zero_le_one.trans hτ0.le)]
      linarith [abs_nonneg t]
    have hh := qLSeries_three_four_one h.norm h.square_norm h.square hτ0 t
    rw [LSeries_qRepCount_eq_dedekindZeta,←qLFunction_eq_LSeries h.square_norm hs,
      ←qLFunction_eq_LSeries h.norm (by simpa using hτ0 : 1 < ((τ:ℂ)+I*t).re)] at hh
    apply sample_root (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hY hh
    · exact (hzeta K hK D hD hdisc τ hτ0 hu').trans (div_le_div₀ (by positivity)
        (mul_le_mul hMA (Real.rpow_le_rpow hD0.le
          (le_mul_of_one_le_right hD0.le (by linarith [abs_nonneg t])) (by positivity))
          (by positivity) hM0.le) (by positivity) hτ1)
    exact (hupper K hK η h.square_norm hD h.square_bound _ (by linarith)).1.trans (hc _ hn)
  apply le_trans _ (shifted_lower hY hσ hσ' hd hder sample)
  have hp : P^8 = T^ε := by
    unfold P
    rw [← Real.rpow_mul_natCast hT0.le,show (ε/8)*((8:ℕ):ℝ)=ε by norm_num]
  rw [mul_pow,hp,← div_div]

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

theorem pair_decay (hδ : 0 < δ) (hu : δ ≤ 1 / 2) {E : ℝ} (hE : 0 < E) (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
      ∀ D : ℝ, |(discr K : ℝ)| ≤ D → ∀ (ξ η : Ideal (𝓞 K) →*₀ ℂ), PairBound ξ η δ D →
      ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      ‖iteratedDeriv n (invRiesz (qLFunction ξ)) ((σ : ℂ) + I * t)‖ ≤
        A * D ^ E * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
  let ε := min E (1 / 2) / ((2 * n + 2 : ℕ) : ℝ)
  obtain ⟨hε, hε', _⟩ := invRiesz_power_budget n hE le_rfl le_rfl
  obtain ⟨c, hc, hlo⟩ := pair_lower hδ hu ε hε hε'
  obtain ⟨U, v, hU, hv, hup⟩ := quad_derivative hδ hu hε hε'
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
  refine ⟨A, hA, ?_⟩
  intro K _ _ hK D hdisc ξ η h σ t hσ huσ
  let T := |t| + 2
  let Q := (D * T) ^ ε
  have hT : 1 ≤ T := by unfold T; linarith [abs_nonneg t]
  have hD := h.one_le
  have hξ := h.norm
  have hb := h.bound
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
    apply (hup K hK ξ hξ hD hb w hvw).2.trans
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase hε.le) hU.le).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (zero_le_one.trans hDT), ← mul_assoc]
  have hlow : c / Q ≤ ‖qLFunction ξ ((σ : ℂ) + I * t)‖ := hlo K hK D hdisc ξ η h σ t hσ huσ
  have hbound := invRiesz_power_bound n hQ hc hB hr hr1 hBr
    (by simpa using hσ : 1 ≤ ((σ : ℂ) + I * t).re)
    (fun w hw => (hg w hw).1) (fun w hw => (hg w hw).2) hlow
  rw [show ((σ : ℂ) + I * t).im = t by simp] at hbound
  apply hbound.trans
  rw [mul_div_assoc, mul_assoc A]
  exact mul_le_mul_of_nonneg_left (invRiesz_power_budget n hE hD hT).2.2 hA.le

theorem pair_inverse (hδ : 0 < δ) (hu : δ ≤ 1 / 2) :
    ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧ ∀ (K : Type) [Field K] [NumberField K],
      Module.finrank ℚ K = 2 → ∀ D : ℝ, |(discr K : ℝ)| ≤ D →
      ∀ (ξ η : Ideal (𝓞 K) →*₀ ℂ), PairBound ξ η δ D → InverseControl ξ C D := by
  choose C hC hc using pair_decay hδ hu (E := 1) zero_lt_one
  refine ⟨C, hC, ?_⟩
  intro K _ _ hK D hdisc ξ η hP
  have hD := hP.one_le
  have hξ := hP.norm
  have hb := hP.bound
  have hline (s : ℂ) (hs : 1 ≤ s.re) : qLFunction ξ s ≠ 0 := by
    obtain ⟨c, hc0, hlo⟩ := pair_lower hδ hu 1 zero_lt_one le_rfl
    have hD0 := zero_lt_one.trans_le hD
    have hpos : 0 < c / (D * (|s.im| + 2)) ^ (1 : ℝ) := by positivity
    rcases le_or_gt s.re 2 with hs2 | hs2
    · have hrep : (s.re : ℂ) + I * s.im = s := by apply Complex.ext <;> simp
      have hl := hlo K hK D hdisc ξ η hP s.re s.im hs hs2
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
  refine ⟨_, fun _ _ => rfl, hana, ?_⟩
  intro n σ t hs hs'
  simpa only [Real.rpow_one] using hc n K hK D hdisc ξ η hP σ t hs hs'

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform
