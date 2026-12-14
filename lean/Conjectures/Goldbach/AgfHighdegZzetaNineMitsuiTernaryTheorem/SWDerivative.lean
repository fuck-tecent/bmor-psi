import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.SWLine

/- Adapted from zc635, QGold5SiegelWalfisz1, Apache-2.0.
Cauchy estimates for the Riesz transform with a field-dependent radius. -/

open NumberField Complex Real
open scoped Classical
noncomputable section
namespace CMGoldNine

lemma qLFunction_ne_zero_of_one_le_re (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Fact p.Prime] [IsCyclotomicExtension {p ^ 2} ℚ K]
    {δ C : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hray : RayBound K δ C M) {D ξ} (h : LineReady (K := K) δ D ξ)
    {s : ℂ} (hs : 1 ≤ s.re) : qLFunction ξ s ≠ 0 := by
  rcases hs.eq_or_lt with hs | hs
  · obtain ⟨c, hc, hline⟩ := qLFunction_line_lower K p hδ hδ' hC hray zero_lt_one le_rfl
    have h0 := hline D ξ h s.im
    have heq : (1 : ℂ) + I * (s.im : ℂ) = s := by
      apply Complex.ext <;> simp [← hs]
    rw [heq] at h0
    have hDpos := zero_lt_one.trans_le h.one_le
    exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h0)
  · rw [qLFunction_eq_LSeries h.norm_le hs]
    exact LSeries_qDirCoeff_ne_zero h.norm_le hs

lemma qLogRiesz_analyticAt (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Fact p.Prime] [IsCyclotomicExtension {p ^ 2} ℚ K]
    {δ C : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hray : RayBound K δ C M) (D : ℝ) (ξ : Ideal (𝓞 K) →*₀ ℂ)
    (h : LineReady δ D ξ) (s : ℂ) (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) s := by
  have hf := qLFunction_analyticAt hδ hδ' h.one_le h.bound
    (s := s) (by linarith only [hδ, hs])
  have hne := qLFunction_ne_zero_of_one_le_re K p hδ hδ' hC hray h hs
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s + 1 ≠ 0 := fun he => by
    have := congrArg Complex.re he; simp at this; linarith only [this, hs]
  unfold OAI.LargePrimeGaps.logRiesz
  exact ((hf.deriv.neg.div hf hne).div (analyticAt_id.mul (analyticAt_id.add analyticAt_const))
    (mul_ne_zero hs0 hs1))

/-- Uniform polynomial decay for every fixed derivative of the Riesz transform. -/
theorem qLogRiesz_bound (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Fact p.Prime] [IsCyclotomicExtension {p ^ 2} ℚ K]
    {δ C : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hray : RayBound K δ C M) (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ D ξ, LineReady (K := K) δ D ξ → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      ‖iteratedDeriv n (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) ((σ : ℂ) + I * t)‖ ≤
        A * D ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
  let ε : ℝ := 1 / (4 * ((n + 1 : ℕ) : ℝ))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp only [ε]
    rw [div_le_one (by positivity)]
    have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    linarith only [hn]
  obtain ⟨c, hc, hl⟩ := qLFunction_strip_lower K p hδ hδ' hC hray hε hε1
  obtain ⟨U, η, hU, hη, hu⟩ := deriv_qLFunction_norm_small_power K hδ hδ' hε hε1
  let B := U * 3 ^ ε
  have hB : 0 < B := by unfold B; positivity
  let rad := min (min (1 / 4 : ℝ) (min δ η / 4)) (c / (2 * B))
  have hrad : 0 < rad := by unfold rad; positivity
  have hrad1 : rad ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hrad' : rad ≤ min δ η / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hBrad : B * rad ≤ c / 2 := by
    have h : rad ≤ c / (2 * B) := min_le_right _ _
    calc B * rad ≤ B * (c / (2 * B)) := mul_le_mul_of_nonneg_left h hB.le
      _ = c / 2 := by field_simp
  let A := (n.factorial : ℝ) * (32 * B / c) / rad ^ n
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A, hA, ?_⟩
  intro D ξ h σ t hσ hσ2
  have hD := h.one_le
  have hDpos := zero_lt_one.trans_le hD
  let X := D * (|t| + 2)
  let P := X ^ ε
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le hD (by linarith only [abs_nonneg t])
  have hX0 := zero_lt_one.trans_le hX1
  have hP1 : 1 ≤ P := Real.one_le_rpow hX1 hε.le
  have hlow : c * 1 / P ≤ ‖qLFunction ξ ((σ : ℂ) + I * t)‖ := by
    have h' := hl D ξ h σ t hσ hσ2
    change c * X ^ (-ε) ≤ _ at h'
    simpa only [P, mul_one, Real.rpow_neg hX0.le, div_eq_mul_inv] using h'
  have hbound : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      ‖deriv (qLFunction ξ) w‖ ≤ B * 1 * P := by
    intro w hw
    obtain ⟨hre, hnorm⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1 hrad' hw
    have hw_re : 1 - η ≤ w.re := by linarith only [hre, hη, min_le_right δ η]
    refine (hu ξ h.norm_le hD h.bound w hw_re).2.trans ?_
    have hbase : D * (‖w‖ + 2) ≤ 3 * X :=
      (mul_le_mul_of_nonneg_left hnorm hDpos.le).trans_eq (by unfold X; ring)
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase hε.le)
      hU.le).trans_eq ?_
    rw [Real.mul_rpow (by positivity) hX0.le, ← mul_assoc, mul_one]
  have han : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      AnalyticAt ℂ (qLFunction ξ) w := by
    intro w hw
    obtain ⟨hre, _⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1 hrad' hw
    exact qLFunction_analyticAt hδ hδ' hD h.bound (by linarith only [hre, hδ, min_le_left δ η])
  have hh := OAI.LargePrimeGaps.logRiesz_power_bound n hP1 zero_lt_one hc hB hrad hrad1 hBrad
    (by simpa using hσ) han hbound hlow
  have he_eq : ε * ((2 * n + 2 : ℕ) : ℝ) = 1 / 2 := by
    dsimp only [ε]; push_cast; field_simp; ring
  have hpow : P ^ (2 * n + 2) = X ^ (1 / 2 : ℝ) := by
    dsimp only [P]; rw [← Real.rpow_mul_natCast hX0.le, he_eq]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add] at hh
  change ‖iteratedDeriv n (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) ((σ : ℂ) + I * t)‖ ≤
    A * P ^ (2 * n + 2) / (|t| + 2) ^ 2 at hh
  rw [hpow] at hh
  refine hh.trans_eq ?_
  dsimp only [X]
  rw [Real.mul_rpow hDpos.le (by positivity), Real.rpow_neg (by positivity : 0 ≤ |t| + 2)]
  have ht : (|t| + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (3 / 2 : ℝ) = (|t| + 2) ^ 2 := by
    rw [← Real.rpow_add (by positivity), show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num]
    norm_num
  field_simp
  rw [← ht]

end CMGoldNine
end
