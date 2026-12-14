import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.ArchModes

/- Quantitative variation of the angular characters. We bound differences
on the circle before taking powers to avoid a branch cut of the argument. -/
open NumberField NumberField.Units
open scoped Classical
noncomputable section
namespace CMGoldNine

theorem dirE_lipschitz (s t : ℝ) :
    ‖circleE s - circleE t‖ ≤ 2 * Real.pi * |s-t| := by
  have h : circleE s - circleE t = (circleE (s-t) - 1) * circleE t := by
    rw [sub_mul, ← circleE_add, sub_add_cancel, one_mul]
  rw [h, norm_mul, norm_circleE, mul_one, dirE_exp, mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]

theorem dirE_unitPhase_lipschitz {z w : ℂ} {r : ℝ} (hr : 0 < r) (hz : r ≤ ‖z‖) :
    ‖circleE (unitPhase z) - circleE (unitPhase w)‖ ≤ 2 * (‖z-w‖ / r) := by
  have h : (‖z‖ : ℂ) * (circleE (unitPhase z) - circleE (unitPhase w)) =
      z - w + ((‖w‖ - ‖z‖ : ℝ) : ℂ) * circleE (unitPhase w) := by
    rw [mul_sub, dirE_unitPhase, Complex.ofReal_sub, sub_mul, dirE_unitPhase]
    ring
  have h1 := norm_add_le (z-w) (((‖w‖ - ‖z‖ : ℝ) : ℂ) * circleE (unitPhase w))
  rw [← h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm, norm_mul,
    norm_circleE, mul_one, Complex.norm_real, Real.norm_eq_abs] at h1
  have h2 := abs_norm_sub_norm_le w z
  rw [norm_sub_rev w z] at h2
  rw [← mul_div_assoc, le_div_iff₀ hr, mul_comm _ r]
  exact (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans
    (h1.trans (by linarith only [h2]))

private theorem dir_product_diff {a b c d : ℂ} (ha : ‖a‖ = 1) (hd : ‖d‖ = 1) :
    ‖a * b - c * d‖ ≤ ‖a - c‖ + ‖b - d‖ := by
  rw [show a * b - c * d = (a - c) * d + a * (b - d) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, ha, hd, mul_one, one_mul]

private theorem dir_prod_diff {ι : Type} (s : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i, ‖f i‖ = 1) (hg : ∀ i, ‖g i‖ = 1) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact (dir_product_diff (hf i) (by simp [norm_prod, hg])).trans (add_le_add le_rfl ih)

private theorem dir_pow_diff {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ n * ‖a-b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (dir_product_diff (by rw [norm_pow, ha, one_pow]) hb).trans (add_le_add ih le_rfl)

private theorem dir_zpow_diff {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (m : ℤ) :
    ‖a ^ m - b ^ m‖ ≤ |(m : ℝ)| * ‖a-b‖ := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · simpa using dir_pow_diff ha hb n
  · have ha' : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
    have hb' : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; norm_num)
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, inv_sub_inv (pow_ne_zero _ ha')
      (pow_ne_zero _ hb'), norm_div, norm_mul, norm_pow, norm_pow, ha, hb, one_pow, mul_one,
      div_one, norm_sub_rev]
    simpa using dir_pow_diff ha hb n

private theorem dir_dot_diff {ι : Type} [Fintype ι] (a : ι → ℝ)
    (ha : ∀ i, |a i| ≤ 1) (s t : ι → ℝ) :
    |(∑ i, s i * a i) - ∑ i, t i * a i| ≤ Fintype.card ι * ‖s-t‖ := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : ι, ‖s-t‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← sub_mul, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (ha i)).trans
        (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (s-t) i)
    _ = _ := by simp

variable {K : Type} [Field K] [NumberField K] {d : 𝓞 K}

theorem charLin_lipschitz (χ : QChar d) (s t : Fin (NumberField.Units.rank K) → ℝ) :
    |charLin χ s - charLin χ t| ≤ (NumberField.Units.rank K : ℝ) * ‖s-t‖ := by
  simpa only [charLin, Fintype.card_fin] using dir_dot_diff
    (fun i => unitPhase (qCharEval χ (fundSystem K i : 𝓞 K))) (fun _ => unitPhase_abs_le _) s t

theorem phaseLin_lipschitz (s t : Fin (NumberField.Units.rank K) → ℝ) (v : InfinitePlace K) :
    |phaseLin s v - phaseLin t v| ≤ (NumberField.Units.rank K : ℝ) * ‖s-t‖ := by
  simpa only [phaseLin, Fintype.card_fin] using dir_dot_diff
    (fun i => unitPhase (emb (fundSystem K i : 𝓞 K) v)) (fun _ => unitPhase_abs_le _) s t

private theorem arch_log_diff_aux {z w : ℂ} {r : ℝ} (hr : 0 < r) (hz : r ≤ ‖z‖)
    (hw : r ≤ ‖w‖) : Real.log ‖z‖ - Real.log ‖w‖ ≤ ‖z-w‖ / r := by
  have hz' := hr.trans_le hz
  have hw' := hr.trans_le hw
  rw [← Real.log_div hz'.ne' hw'.ne']
  calc
    _ ≤ ‖z‖ / ‖w‖ - 1 := Real.log_le_sub_one_of_pos (div_pos hz' hw')
    _ = (‖z‖ - ‖w‖) / ‖w‖ := by rw [sub_div, div_self hw'.ne']
    _ ≤ ‖z-w‖ / ‖w‖ := div_le_div_of_nonneg_right (norm_sub_norm_le z w) hw'.le
    _ ≤ ‖z-w‖ / r := div_le_div_of_nonneg_left (norm_nonneg _) hr hw

private theorem arch_log_diff {x y : Arch K} {r : ℝ} (hr : 0 < r)
    (hx : ∀ v, r ≤ ‖x v‖) (hy : ∀ v, r ≤ ‖y v‖) (v : InfinitePlace K) :
    |Real.log ‖x v‖ - Real.log ‖y v‖| ≤ ‖x-y‖ / r := by
  have hxy : ‖x v - y v‖ / r ≤ ‖x-y‖ / r :=
    div_le_div_of_nonneg_right (norm_le_pi_norm (x-y) v) hr.le
  refine abs_sub_le_iff.mpr ⟨(arch_log_diff_aux hr (hx v) (hy v)).trans hxy, ?_⟩
  have h := arch_log_diff_aux hr (hy v) (hx v)
  rw [norm_sub_rev (y v)] at h
  exact h.trans hxy

theorem meanLog_lipschitz {x y : Arch K} {r : ℝ} (hr : 0 < r)
    (hx : ∀ v, r ≤ ‖x v‖) (hy : ∀ v, r ≤ ‖y v‖) :
    |meanLog x - meanLog y| ≤ ‖x-y‖ / r := by
  have hn : 0 < (Fintype.card (InfinitePlace K) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [meanLog, meanLog, ← sub_div, abs_div, abs_of_pos hn, div_le_iff₀ hn, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : InfinitePlace K, ‖x-y‖ / r := Finset.sum_le_sum fun v _ => arch_log_diff hr hx hy v
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem logCoord_lipschitz (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x y : Arch K) (r : ℝ), 0 < r →
      (∀ v, r ≤ ‖x v‖) → (∀ v, r ≤ ‖y v‖) →
      ‖logCoord x - logCoord y‖ ≤ C * (‖x-y‖ / r) := by
  let T := (logBasis K).equivFun.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨‖T‖ * 4, by positivity, fun x y r hr hx hy => ?_⟩
  let f (z : Arch K) : dirichletUnitTheorem.logSpace K :=
    fun w => 2 * (Real.log ‖z w.val‖ - meanLog z)
  change ‖T (f x) - T (f y)‖ ≤ _
  rw [← map_sub, mul_assoc]
  refine (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro w
  rw [Real.norm_eq_abs, Pi.sub_apply]
  dsimp only [f]
  have h₁ := abs_le.mp (arch_log_diff hr hx hy w.val)
  have h₂ := abs_le.mp (meanLog_lipschitz hr hx hy)
  rw [abs_le]
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

private theorem dirE_neg_diff (s t : ℝ) :
    ‖circleE (-s) - circleE (-t)‖ ≤ 2 * Real.pi * |s-t| := by
  simpa only [neg_sub_neg, abs_sub_comm t s] using dirE_lipschitz (-s) (-t)

private theorem archDir_phase_diff {x y : Arch K} {r : ℝ} (hr : 0 < r)
    (hx : ∀ v, r ≤ ‖x v‖) (i : DIdx K) :
    ‖circleE (archDir x i) - circleE (archDir y i)‖ ≤
      2 * (‖x-y‖ / r) + 2 * Real.pi *
      (((NumberField.Units.rank K : ℝ) + 1) * ‖logCoord x - logCoord y‖) := by
  have hl : (NumberField.Units.rank K : ℝ) ≤ (NumberField.Units.rank K : ℝ) + 1 := by
    linarith only
  cases i with
  | inl j =>
    simp only [archDir, Sum.elim_inl]
    refine (dirE_lipschitz _ _).trans ?_
    refine le_add_of_nonneg_of_le (by positivity) ?_
    refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
    have h := norm_le_pi_norm (logCoord x - logCoord y) j
    rw [Real.norm_eq_abs, Pi.sub_apply] at h
    exact h.trans (le_mul_of_one_le_left (norm_nonneg _) (by simp))
  | inr v =>
    simp only [archDir, Sum.elim_inr, sub_eq_add_neg _ (phaseLin _ _),
      circleE_add]
    refine (dir_product_diff (norm_circleE _) (norm_circleE _)).trans (add_le_add ?_ ?_)
    · refine (dirE_unitPhase_lipschitz hr (hx v)).trans ?_
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (norm_le_pi_norm (x-y) v) hr.le) (by norm_num)
    · refine (dirE_neg_diff _ _).trans (mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le)
      exact (phaseLin_lipschitz _ _ _).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))

private theorem dirWave_diff (m : DIdx K → ℤ) (s t : DIdx K → ℝ) {E : ℝ}
    (h : ∀ i, ‖circleE (s i) - circleE (t i)‖ ≤ E) :
    ‖fourierWave m s - fourierWave m t‖ ≤
      Fintype.card (DIdx K) * (‖fun i => (m i : ℝ)‖ * E) := by
  simp only [fourierWave, dirE_sum, dirE_int_mul]
  refine (dir_prod_diff _ _ _ (fun i => by simp [norm_zpow, norm_circleE])
    (fun i => by simp [norm_zpow, norm_circleE])).trans ?_
  calc
    _ ≤ ∑ _ : DIdx K, ‖fun i => (m i : ℝ)‖ * E := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine (dir_zpow_diff (norm_circleE _) (norm_circleE _) _).trans ?_
      have hmi := norm_le_pi_norm (fun j => (m j : ℝ)) i
      rw [Real.norm_eq_abs] at hmi
      exact mul_le_mul hmi (h i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp

/-- Each component stays at distance at least r from zero. On this region
the frequency dependence of the Lipschitz constant is at most linear. -/
theorem mode_lipschitz (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {d : 𝓞 K} (χ : QChar d) (m : DIdx K → ℤ)
      (x y : Arch K) (r : ℝ), 0 < r → (∀ v, r ≤ ‖x v‖) → (∀ v, r ≤ ‖y v‖) →
        ‖mode χ m x - mode χ m y‖ ≤ C * (‖fun i => (m i : ℝ)‖ + 1) * ‖x-y‖ / r := by
  obtain ⟨A, hA, hlog⟩ := logCoord_lipschitz K
  let R : ℝ := NumberField.Units.rank K
  let N : ℝ := Fintype.card (DIdx K)
  let Q := 2 + 2 * Real.pi * ((R + 1) * A)
  have hR : 0 ≤ R := Nat.cast_nonneg _
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hQ : 1 ≤ Q := by dsimp [Q]; exact le_add_of_le_of_nonneg (by norm_num) (by positivity)
  refine ⟨(N + 1) * Q, one_le_mul_of_one_le_of_one_le (by linarith only [hN]) hQ,
    fun {d} χ m x y r hr hx hy => ?_⟩
  let D := ‖x-y‖ / r
  let M := ‖fun i => (m i : ℝ)‖
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hM : 0 ≤ M := norm_nonneg _
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ
  have hmajor : 2 * D + 2 * Real.pi * ((R + 1) * ‖logCoord x - logCoord y‖) ≤ Q * D := by
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hlog x y r hr hx hy) (by positivity : 0 ≤ R + 1))
        Real.two_pi_pos.le)).trans_eq ?_
    dsimp only [Q, D]
    ring
  have hphase : ∀ i, ‖circleE (archDir x i) - circleE (archDir y i)‖ ≤ Q * D :=
    fun i => (archDir_phase_diff hr hx i).trans hmajor
  have htwist : ‖circleE (-charLin χ (logCoord x)) - circleE (-charLin χ (logCoord y))‖ ≤ Q * D := by
    refine (dirE_neg_diff _ _).trans (le_trans ?_ hmajor)
    refine le_add_of_nonneg_of_le (by positivity) ?_
    refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
    exact (charLin_lipschitz _ _ _).trans
      (mul_le_mul_of_nonneg_right (by dsimp [R]; linarith only) (norm_nonneg _))
  rw [mode, mode]
  calc
    _ ≤ N * (M * (Q * D)) + Q * D :=
      (dir_product_diff (norm_fourierWave _ _) (norm_circleE _)).trans
        (add_le_add (dirWave_diff m _ _ hphase) htwist)
    _ = (N * M + 1) * Q * D := by ring
    _ ≤ ((N + 1) * (M + 1)) * Q * D := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hQ0) hD
      nlinarith only [hN, hM]
    _ = _ := by dsimp only [M, D]; ring

end CMGoldNine
end
