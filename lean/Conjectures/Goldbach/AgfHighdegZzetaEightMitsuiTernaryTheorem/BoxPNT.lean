import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.BoxOrbit
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Torus
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Generators
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.MinorScale

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.ArchLipschitz (Apache-2.0). -/

/- Quantitative variation of the angular characters. We bound differences
on the circle before taking powers to avoid a branch cut of the argument. -/
open NumberField NumberField.Units
open scoped Classical
noncomputable section
namespace CMGold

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

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.ArchApproxCore (Apache-2.0). -/

/- A finite character twist turns the unit transformation law into
periodicity. The inverse transformation is followed by the average over
the torsion subgroup. This average is a contraction in the uniform norm. -/
open NumberField NumberField.Units
open scoped Classical
noncomputable section
namespace CMGold

private theorem dir_period_from_basis {ι : Type} [Fintype ι] [DecidableEq ι] {G : (ι → ℝ) → ℂ}
    (h : ∀ i, Function.Periodic G (Pi.single i 1)) (n : ι → ℤ) :
    Function.Periodic G (fun i => (n i : ℝ)) := by
  have hp (S : Finset ι) : Function.Periodic G (∑ i ∈ S, n i • Pi.single i (1 : ℝ)) := by
    induction S using Finset.induction_on with
    | empty => simp [Function.Periodic]
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi]
      exact ((h i).zsmul (n i)).add_period ih
  have he : (∑ i, n i • Pi.single i (1 : ℝ)) = fun i => (n i : ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  exact he ▸ hp Finset.univ

variable {K : Type} [Field K] [NumberField K] {d : 𝓞 K}

/-- Twist a scale invariant function on the product of complex places. -/
def archLift (χ : QChar d) (F : Arch K → ℂ) (s : DIdx K → ℝ) : ℂ :=
  circleE (charLin χ (fun i => s (Sum.inl i))) * F (archPoint s)

theorem archLift_norm (χ : QChar d) (F : Arch K → ℂ) (s : DIdx K → ℝ) :
    ‖archLift χ F s‖ = ‖F (archPoint s)‖ := by
  rw [archLift, norm_mul, norm_circleE, one_mul]

theorem archLift_periodic (hd : d ≠ 0) (χ : QChar d) (F : Arch K → ℂ)
    (hu : ∀ x : Arch K, (∀ v, x v ≠ 0) → ∀ u : (𝓞 K)ˣ,
      qCharEval χ (u : 𝓞 K) * F (emb (u : 𝓞 K) * x) = F x)
    (s : DIdx K → ℝ) (n : DIdx K → ℤ) :
    archLift χ F (s + fun i => (n i : ℝ)) = archLift χ F s := by
  refine dir_period_from_basis ?_ n s
  intro i t
  rw [archLift, archLift, archPoint_add]
  cases i with
  | inl j =>
    have ht : (fun i => (t + (Pi.single (Sum.inl j) 1 : DIdx K → ℝ)) (Sum.inl i)) =
        (fun i => t (Sum.inl i)) + Pi.single j 1 := by
      funext k
      simp [Pi.single_apply]
    rw [ht, charLin_add, circleE_add, charLin_basis hd, archPoint_basis_unit, mul_assoc,
      mul_comm (archPoint t), hu (archPoint t) (archPoint_ne_zero t)]
  | inr v =>
    have ht : (fun i => (t + (Pi.single (Sum.inr v) 1 : DIdx K → ℝ)) (Sum.inl i)) =
        (fun i => t (Sum.inl i)) := by
      funext k
      simp
    rw [ht, archPoint_basis_phase, mul_one]

theorem archLift_lipschitz (χ : QChar d) (F : Arch K → ℂ) {B L : ℝ}
    (hb : ∀ s : DIdx K → ℝ, ‖s‖ ≤ 2 → ‖F (archPoint s)‖ ≤ B)
    (hl : ∀ s t : DIdx K → ℝ, ‖s‖ ≤ 2 → ‖t‖ ≤ 2 →
      ‖F (archPoint s) - F (archPoint t)‖ ≤ L * ‖s-t‖)
    (s t : DIdx K → ℝ) (hs : ‖s‖ ≤ 2) (ht : ‖t‖ ≤ 2) :
    ‖archLift χ F s - archLift χ F t‖ ≤
      (L + 2 * Real.pi * (NumberField.Units.rank K : ℝ) * B) * ‖s-t‖ := by
  let u (w : DIdx K → ℝ) := fun i : Fin (NumberField.Units.rank K) => w (Sum.inl i)
  have haxis : ‖u s - u t‖ ≤ ‖s-t‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm (s-t) (Sum.inl i)
  let P (w : DIdx K → ℝ) := circleE (charLin χ (u w))
  have hP : ‖P s - P t‖ ≤ 2 * Real.pi * (NumberField.Units.rank K : ℝ) * ‖s-t‖ := by
    rw [mul_assoc]
    exact (dirE_lipschitz _ _).trans (mul_le_mul_of_nonneg_left
      ((charLin_lipschitz χ _ _).trans (mul_le_mul_of_nonneg_left haxis (Nat.cast_nonneg _)))
      Real.two_pi_pos.le)
  have he : archLift χ F s - archLift χ F t =
      P s * (F (archPoint s) - F (archPoint t)) + (P s - P t) * F (archPoint t) := by
    change P s * F (archPoint s) - P t * F (archPoint t) = _
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, show ‖P s‖ = 1 from norm_circleE _, one_mul]
  exact (add_le_add (hl s t hs ht) (mul_le_mul hP (hb t ht) (norm_nonneg _)
    (by positivity))).trans_eq (by ring)

variable [IsTotallyComplex K]

theorem archLift_approx (χ : QChar d) (F : Arch K → ℂ)
    (hs : ∀ x : Arch K, (∀ v, x v ≠ 0) → ∀ r : ℝ, 0 < r → F (r • x) = F x)
    (S : Finset (DIdx K → ℤ)) (c : (DIdx K → ℤ) → ℂ) {E : ℝ}
    (ha : ∀ s, ‖archLift χ F s - ∑ m ∈ S, c m * fourierWave m s‖ ≤ E)
    (x : Arch K) (hx : ∀ v, x v ≠ 0) :
    ‖F x - ∑ m ∈ S, c m * mode χ m x‖ ≤ E := by
  have h := ha (archDir x)
  have he : archLift χ F (archDir x) = circleE (charLin χ (logCoord x)) * F x := by
    rw [archLift, archPoint_archDir hx, hs x hx _ (Real.exp_pos _)]
    rfl
  rw [he] at h
  let p := circleE (charLin χ (logCoord x))
  have hp : ‖p‖ = 1 := norm_circleE _
  have hterm : ∀ m, p * (c m * mode χ m x) = c m * fourierWave m (archDir x) := by
    intro m
    rw [mode, dirE_neg]
    change p * (c m * (fourierWave m (archDir x) * p⁻¹)) = _
    have hn : p ≠ 0 := dirE_ne_zero _
    field_simp
  rw [← one_mul ‖F x - _‖, ← hp, ← norm_mul, mul_sub, Finset.mul_sum]
  simp only [hterm]
  exact h

/-- Project a finite sum to compatible frequencies by summing over roots of unity. -/
theorem arch_project_sum [Fintype (torsion K)] (hd : d ≠ 0) (χ : QChar d)
    (S : Finset (DIdx K → ℤ)) (c : (DIdx K → ℤ) → ℂ)
    (x : Arch K) (hx : ∀ v, x v ≠ 0) :
    (∑ ζ : torsion K, qCharEval χ (ζ.val : 𝓞 K) *
        ∑ m ∈ S, c m * mode χ m (emb (ζ.val : 𝓞 K) * x)) =
      (Fintype.card (torsion K) : ℂ) *
        ∑ m ∈ S, (if ModeCompat χ m then c m else 0) * mode χ m x := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  have ht : ∀ ζ : torsion K, qCharEval χ (ζ.val : 𝓞 K) *
        (c m * mode χ m (emb (ζ.val : 𝓞 K) * x)) =
      modeUnit χ m ζ.val * (c m * mode χ m x) := by
    intro ζ
    rw [mode_mul χ m (arch_emb_unit_ne_zero ζ.val) hx, modeUnit_apply]
    ring
  simp only [ht, ← Finset.sum_mul, sum_modeUnit_torsion hd]
  split_ifs <;> simp

theorem arch_project_approx (hd : d ≠ 0) (χ : QChar d) (F : Arch K → ℂ)
    (hu : ∀ x : Arch K, (∀ v, x v ≠ 0) → ∀ u : (𝓞 K)ˣ,
      qCharEval χ (u : 𝓞 K) * F (emb (u : 𝓞 K) * x) = F x)
    (S : Finset (DIdx K → ℤ)) (c : (DIdx K → ℤ) → ℂ) {E : ℝ}
    (ha : ∀ x : Arch K, (∀ v, x v ≠ 0) → ‖F x - ∑ m ∈ S, c m * mode χ m x‖ ≤ E)
    (x : Arch K) (hx : ∀ v, x v ≠ 0) :
    ‖F x - ∑ m ∈ S, (if ModeCompat χ m then c m else 0) * mode χ m x‖ ≤ E := by
  let : Fintype (torsion K) := Fintype.ofFinite _
  have hc : 0 < (Fintype.card (torsion K) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let R (y : Arch K) := F y - ∑ m ∈ S, c m * mode χ m y
  have he : (Fintype.card (torsion K) : ℂ) *
      (F x - ∑ m ∈ S, (if ModeCompat χ m then c m else 0) * mode χ m x) =
        ∑ ζ : torsion K, qCharEval χ (ζ.val : 𝓞 K) * R (emb (ζ.val : 𝓞 K) * x) := by
    simp only [R, mul_sub, Finset.sum_sub_distrib, hu x hx, arch_project_sum hd χ S c x hx,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [← Complex.norm_natCast, ← norm_mul, he]
  refine (norm_sum_le _ _).trans ?_
  rw [Complex.norm_natCast]
  calc
    _ ≤ ∑ _ : torsion K, E := by
      refine Finset.sum_le_sum fun ζ _ => ?_
      rw [norm_mul, norm_qCharEval_unit hd, one_mul]
      exact ha _ (arch_mul_ne_zero (arch_emb_unit_ne_zero ζ.val) hx)
    _ = _ := by simp

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Fejer (Apache-2.0). -/

/- A finite version of Fejér approximation. We sample the function on
an equally spaced grid. The kernels at the grid points sum to one. -/
open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace CMGold

theorem circleE_neg (x : ℝ) : circleE (-x) = conj (circleE x) := by
  rw [circleE, circleE, AddCircle.coe_neg, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

theorem circleE_sub (x y : ℝ) : circleE (x-y) = circleE x * conj (circleE y) := by
  rw [sub_eq_add_neg, circleE_add, circleE_neg]

theorem circleE_int (n : ℤ) : circleE (n : ℝ) = 1 := by
  have h : ((n : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨n, by simp⟩
  simp [circleE, h]

theorem circleE_pow (x : ℝ) (n : ℕ) : circleE x ^ n = circleE (n*x) := by
  induction n with
  | zero => simp [circleE_zero]
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, circleE_add]

namespace Fejer

def dist0 (x : ℝ) : ℝ := ‖(x : AddCircle (1:ℝ))‖

lemma dist0_nonneg (x : ℝ) : 0 ≤ dist0 x := norm_nonneg _

lemma chord (x : ℝ) : 4 * dist0 x ≤ ‖circleE x - 1‖ := by
  let u := (x : AddCircle (1:ℝ))
  have ha : circleE x = Complex.exp (Complex.I * ((2 * Real.pi * liftAngle u : ℝ) : ℂ)) := by
    change (AddCircle.toCircle u : ℂ) = _
    conv_lhs => rw [← liftAngle_coe u]
    rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, mul_comm]
  rw [ha, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * liftAngle u / 2 = Real.pi * liftAngle u by ring]
  have hb : |Real.pi * liftAngle u| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos, abs_liftAngle]
    have h := AddCircle.norm_le_half_period 1 (x := u) one_ne_zero
    rw [abs_one] at h
    nlinarith [Real.pi_pos]
  have hs := Real.mul_abs_le_abs_sin hb
  rw [abs_mul, abs_of_pos Real.pi_pos, abs_liftAngle,
    ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hs
  change 4 * ‖u‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

variable {M : ℕ}

def pt (j : Fin M) : ℝ := (j.val : ℝ) / M

lemma pt_lt (j : Fin M) : pt j < 1 := by
  have hM : (0:ℝ) < M := by exact_mod_cast j.pos
  exact (div_lt_one hM).mpr (by exact_mod_cast j.isLt)

lemma pt_nonneg (j : Fin M) : 0 ≤ pt j := by unfold pt; positivity

lemma pt_inj {i k : Fin M} (h : circleE (pt k - pt i) = 1) : i = k := by
  have hh : ((pt k - pt i : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    apply AddCircle.injective_toCircle one_ne_zero
    apply Subtype.ext
    simpa [circleE] using h
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff _).mp hh
  have he : (m : ℝ) = pt k - pt i := by simpa using hm
  have hl : (-1:ℝ) < m := by linarith [pt_nonneg k, pt_lt i]
  have hu : (m:ℝ) < 1 := by linarith [pt_nonneg i, pt_lt k]
  have h0 : m = 0 := by
    have : (-1:ℤ) < m := by exact_mod_cast hl
    have : m < (1:ℤ) := by exact_mod_cast hu
    omega
  have ht : pt i = pt k := by rw [h0, Int.cast_zero] at he; linarith
  have hM : (0:ℝ) < M := by exact_mod_cast i.pos
  unfold pt at ht
  exact Fin.ext (by exact_mod_cast (div_left_inj₀ hM.ne').mp ht)

lemma grid_orthog (i k : Fin M) (x : ℝ) :
    (∑ j : Fin M, circleE ((i.val : ℝ) * (x - pt j)) *
        conj (circleE ((k.val : ℝ) * (x - pt j)))) =
      if i = k then (M : ℂ) else 0 := by
  have hM : (0:ℝ) < M := by exact_mod_cast i.pos
  have hh (j : Fin M) :
      circleE ((i.val : ℝ) * (x - pt j)) * conj (circleE ((k.val : ℝ) * (x - pt j))) =
      circleE (((i.val:ℝ) - k.val) * x) * (circleE (pt k - pt i))^j.val := by
    rw [← circleE_sub, circleE_pow, ← circleE_add]
    congr 1
    unfold pt
    ring
  simp_rw [hh]
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun j => (circleE (pt k - pt i))^j)]
  by_cases h : i = k
  · subst k
    simp [circleE_zero]
  · have hpow : circleE (pt k - pt i) ^ M = 1 := by
      rw [circleE_pow, show (M : ℝ) * (pt k - pt i) = ((↑k.val - ↑i.val : ℤ) : ℝ) by
        unfold pt; push_cast; field_simp, circleE_int]
    rw [ite_eq_right h, geom_sum_eq (mt pt_inj h), hpow, sub_self, zero_div, mul_zero]

def kernel (M : ℕ) (x : ℝ) : ℝ :=
  ‖∑ i : Fin M, circleE ((i.val : ℝ) * x)‖ ^ 2 / (M : ℝ) ^ 2

lemma kernel_nonneg (M : ℕ) (x : ℝ) : 0 ≤ kernel M x := by unfold kernel; positivity

lemma kernel_expand (M : ℕ) (x : ℝ) :
    (kernel M x : ℂ) =
      (∑ i : Fin M, ∑ k : Fin M, circleE ((i.val:ℝ)*x) *
        conj (circleE ((k.val:ℝ)*x))) / (M:ℂ)^2 := by
  unfold kernel
  rw [← Complex.normSq_eq_norm_sq, Complex.ofReal_div, ← Complex.mul_conj, map_sum]
  simp_rw [← mul_sum, ← sum_mul]
  push_cast
  rfl

lemma kernel_partition (hM : 0 < M) (x : ℝ) :
    ∑ j : Fin M, kernel M (x - pt j) = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  simp_rw [kernel_expand]
  rw [← sum_div, sum_comm]
  have row (i : Fin M) : (∑ j : Fin M, ∑ k : Fin M,
      circleE ((i.val:ℝ) * (x - pt j)) * conj (circleE ((k.val:ℝ) * (x - pt j)))) = (M:ℂ) := by
    rw [sum_comm]
    simp_rw [grid_orthog]
    simp
  simp_rw [row]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← sq, div_self (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hM.ne' : (M:ℂ) ≠ 0))]


lemma kernel_decay (M : ℕ) (x : ℝ) :
    dist0 x ^ 2 * kernel M x ≤ 1 / (M : ℝ)^2 := by
  let z := ∑ i : Fin M, circleE ((i.val:ℝ)*x)
  have hgeo : z * (circleE x - 1) = circleE x ^ M - 1 := by
    dsimp [z]
    simp_rw [← circleE_pow]
    rw [Fin.sum_univ_eq_sum_range (fun i => circleE x ^ i)]
    exact geom_sum_mul _ _
  have hl : ‖z‖ * (4 * dist0 x) ≤ 2 := by
    calc
      _ ≤ ‖z‖ * ‖circleE x - 1‖ := mul_le_mul_of_nonneg_left (chord x) (norm_nonneg _)
      _ = ‖circleE x ^ M - 1‖ := by rw [← norm_mul, hgeo]
      _ ≤ ‖circleE x ^ M‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_circleE, one_pow, norm_one]; norm_num
  have hd : dist0 x * ‖z‖ ≤ 1 := by nlinarith only [hl]
  change dist0 x ^ 2 * (‖z‖^2 / (M:ℝ)^2) ≤ _
  rw [← mul_div_assoc, ← mul_pow]
  exact div_le_div_of_nonneg_right (by
    simpa using pow_le_pow_left₀ (mul_nonneg (dist0_nonneg x) (norm_nonneg z)) hd 2)
    (sq_nonneg _)

lemma kernel_mean (hM : 0 < M) (x : ℝ) :
    ∑ j : Fin M, kernel M (x - pt j) * dist0 (x - pt j) ≤ 1 / Real.sqrt M := by
  have hp : (0:ℝ) < M := by exact_mod_cast hM
  have hq := Real.sqrt_pos.mpr hp
  have hs (y : ℝ) : kernel M y * dist0 y * Real.sqrt M ≤
      kernel M y / 2 + 1 / (2 * M : ℝ) := by
    have h1 : kernel M y * (dist0 y * Real.sqrt M) ^ 2 ≤ 1 / (M:ℝ) := by
      rw [mul_pow, Real.sq_sqrt hp.le, ← mul_assoc, mul_comm (kernel M y)]
      refine (mul_le_mul_of_nonneg_right (kernel_decay M y) hp.le).trans_eq ?_
      field_simp
    rw [show 1 / (2 * M : ℝ) = (1 / (M : ℝ)) / 2 by ring]
    nlinarith only [h1, mul_nonneg (kernel_nonneg M y) (sq_nonneg (dist0 y * Real.sqrt M - 1))]
  rw [le_div_iff₀ hq, sum_mul]
  refine (sum_le_sum (fun j _ => hs (x-pt j))).trans_eq ?_
  rw [sum_add_distrib, ← sum_div, kernel_partition hM, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

variable {ι : Type} [Fintype ι]

def grid (u : ι → Fin M) : ι → ℝ := fun i => pt (u i)

def weight (u : ι → Fin M) (x : ι → ℝ) : ℝ :=
  ∏ i, kernel M (x i - pt (u i))

lemma weight_nonneg (u : ι → Fin M) (x : ι → ℝ) : 0 ≤ weight u x :=
  prod_nonneg fun _ _ => kernel_nonneg _ _

lemma weight_sum (hM : 0 < M) (x : ι → ℝ) : ∑ u : ι → Fin M, weight u x = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun i (j : Fin M) => kernel M (x i - pt j))]
  simp [kernel_partition hM]

lemma weight_dist (hM : 0 < M) (x : ι → ℝ) (i : ι) :
    ∑ u : ι → Fin M, weight u x * dist0 (x i - grid u i) ≤ 1 / Real.sqrt M := by
  let f (k : ι) (j : Fin M) :=
    kernel M (x k - pt j) * if i = k then dist0 (x k - pt j) else 1
  have hw (u : ι → Fin M) :
      weight u x * dist0 (x i - grid u i) = ∏ k, f k (u k) := by
    simp only [weight, grid, f, prod_mul_distrib, Fintype.prod_ite_eq]
  have row (k : ι) :
      ∑ j, f k j = if i = k then ∑ j : Fin M,
        kernel M (x k - pt j) * dist0 (x k - pt j) else 1 := by
    by_cases h : i = k
    · simp [f, h]
    · simp [f, h, kernel_partition hM]
  simp_rw [hw]
  rw [← Fintype.prod_sum f]
  simp_rw [row]
  rw [Fintype.prod_ite_eq]
  exact kernel_mean hM _

lemma periodic_lip (F : (ι → ℝ) → ℂ) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y, ‖x‖ ≤ 2 → ‖y‖ ≤ 2 → ‖F x - F y‖ ≤ L * ‖x-y‖)
    (hper : ∀ x (n : ι → ℤ), F (x + fun i => (n i : ℝ)) = F x)
    (x y : ι → ℝ) (hy : ‖y‖ ≤ 1) :
    ‖F x - F y‖ ≤ L * ∑ i, dist0 (x i - y i) := by
  let n (i : ι) := -round (x i - y i)
  let v := x + fun i => (n i : ℝ)
  have hdiff (i : ι) : ‖(v-y) i‖ = dist0 (x i - y i) := by
    simp only [v,n,Pi.sub_apply,Pi.add_apply,Int.cast_neg,Real.norm_eq_abs,dist0,
      UnitAddCircle.norm_eq]
    congr 1
    ring
  have hv : ‖v-y‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [hdiff, dist0]
    have h := AddCircle.norm_le_half_period 1 (x := ((x i-y i : ℝ) : AddCircle (1:ℝ))) one_ne_zero
    rw [abs_one] at h
    linarith
  have hv' : ‖v‖ ≤ 2 := by
    have hu := norm_add_le (v-y) y
    rw [sub_add_cancel] at hu
    linarith
  rw [← hper x n]
  refine (hlip v y hv' (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ hL)
  apply (pi_norm_le_iff_of_nonneg (sum_nonneg fun _ _ => dist0_nonneg _)).mpr
  intro i
  rw [hdiff]
  exact single_le_sum (f := fun i => dist0 (x i-y i)) (fun _ _ => dist0_nonneg _) (mem_univ i)

lemma norm_grid (u : ι → Fin M) : ‖grid u‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [grid, Real.norm_of_nonneg (pt_nonneg (u i))]
  exact (pt_lt (u i)).le


def approx (M : ℕ) (F : (ι → ℝ) → ℂ) (x : ι → ℝ) : ℂ :=
  ∑ u : ι → Fin M, (weight u x : ℂ) * F (grid u)

lemma approximation (hM : 0 < M) (F : (ι → ℝ) → ℂ) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y, ‖x‖ ≤ 2 → ‖y‖ ≤ 2 → ‖F x - F y‖ ≤ L * ‖x-y‖)
    (hper : ∀ x (n : ι → ℤ), F (x + fun i => (n i : ℝ)) = F x)
    (x : ι → ℝ) :
    ‖F x - approx M F x‖ ≤ L * (Fintype.card ι : ℝ) / Real.sqrt M := by
  have hu : ∑ u : ι → Fin M, (weight u x : ℂ) = 1 := by
    rw [← Complex.ofReal_sum, weight_sum hM, Complex.ofReal_one]
  have he : F x - approx M F x =
      ∑ u : ι → Fin M, (weight u x : ℂ) * (F x - F (grid u)) := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hu, one_mul]
    rfl
  have hsub (u : ι → Fin M) :
      ‖(weight u x : ℂ) * (F x - F (grid u))‖ ≤
        L * ∑ i, weight u x * dist0 (x i - grid u i) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg u x), ← mul_sum,
      mul_left_comm L]
    exact mul_le_mul_of_nonneg_left (periodic_lip F hL hlip hper x (grid u)
      (norm_grid u)) (weight_nonneg u x)
  rw [he]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun u _ => hsub u).trans ?_)
  rw [← mul_sum, sum_comm, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hL
  refine (sum_le_sum (fun i _ => weight_dist hM x i)).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one]

def freq (u : ι → Fin M × Fin M) : ι → ℤ :=
  fun i => ((u i).1.val:ℤ) - (u i).2.val

lemma freq_mem (u : ι → Fin M × Fin M) : freq u ∈ freqBox ι M := by
  rw [freqBox, Fintype.mem_piFinset]
  intro i
  rw [freq, mem_Icc]
  have h := (u i).1.isLt
  have h' := (u i).2.isLt
  omega

lemma freq_card (M : ℕ) (m : ι → ℤ) :
    ((univ : Finset (ι → Fin M × Fin M)).filter (fun u => freq u = m)).card ≤
      M ^ Fintype.card ι := by
  have h : Fintype.card (ι → Fin M) = M ^ Fintype.card ι := by
    rw [Fintype.card_fun, Fintype.card_fin]
  rw [← h, ← card_univ]
  refine card_le_card_of_injOn (fun u i => (u i).1) (fun _ _ => mem_univ _) ?_
  intro u hu v hv he
  have hf := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
  funext i
  have h1 : (u i).1 = (v i).1 := congrFun he i
  refine Prod.ext h1 (Fin.ext ?_)
  have hi := congrFun hf i
  simp only [freq, h1] at hi
  omega

lemma circleE_sum (a : ι → ℝ) : circleE (∑ i, a i) = ∏ i, circleE (a i) := by
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simp [circleE_zero]
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, circleE_add, ih]

lemma kernel_pair (M : ℕ) (x : ℝ) :
    (kernel M x : ℂ) = (∑ p : Fin M × Fin M,
      circleE (((p.1.val : ℝ) - p.2.val) * x)) / (M : ℂ) ^ 2 := by
  rw [kernel_expand, Fintype.sum_prod_type]
  simp_rw [sub_mul, circleE_sub]

lemma weight_expand (M : ℕ) (v : ι → Fin M) (x : ι → ℝ) :
    (weight v x : ℂ) =
      (∑ u : ι → Fin M × Fin M, fourierWave (freq u) (x - grid v)) /
        ((M : ℂ)^Fintype.card ι)^2 := by
  unfold weight
  rw [Complex.ofReal_prod]
  simp_rw [kernel_pair]
  rw [prod_div_distrib, prod_const, card_univ, ← pow_mul, Nat.mul_comm 2, pow_mul]
  rw [Fintype.prod_sum (f := fun i (p : Fin M × Fin M) =>
    circleE (((p.1.val : ℝ) - p.2.val) * (x i - pt (v i))))]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [fourierWave, circleE_sum]
  simp only [freq, grid, Pi.sub_apply, Int.cast_sub, Int.cast_natCast]

lemma fourier_sub (m : ι → ℤ) (x y : ι → ℝ) :
    fourierWave m (x-y) = fourierWave m x * conj (fourierWave m y) := by
  simp only [fourierWave, Pi.sub_apply, mul_sub, sum_sub_distrib, circleE_sub]


def fiber (M : ℕ) (m : ι → ℤ) :=
  (univ : Finset (ι → Fin M × Fin M)).filter (fun u => freq u = m)

lemma weight_fourier (M : ℕ) (v : ι → Fin M) (x : ι → ℝ) :
    (weight v x : ℂ) =
      ∑ m ∈ freqBox ι M, ((fiber M m).card:ℂ) *
        (fourierWave m x * conj (fourierWave m (grid v))) /
        ((M : ℂ)^Fintype.card ι)^2 := by
  rw [weight_expand, ← sum_div]
  have hfreq : ∀ u ∈ (univ : Finset (ι → Fin M × Fin M)), freq u ∈ freqBox ι M :=
    fun u _ => freq_mem u
  congr 1
  rw [← sum_fiberwise_of_maps_to hfreq]
  refine sum_congr rfl fun m _ => ?_
  calc
    _ = ∑ _u ∈ fiber M m, fourierWave m (x-grid v) := by
      apply sum_congr rfl
      intro u hu
      rw [(mem_filter.mp hu).2]
    _ = _ := by rw [sum_const, nsmul_eq_mul, fourier_sub]

def coeff (M : ℕ) (F : (ι → ℝ) → ℂ) (m : ι → ℤ) : ℂ :=
  ((fiber M m).card : ℂ) * (∑ v : ι → Fin M, conj (fourierWave m (grid v)) * F (grid v)) /
    ((M:ℂ)^Fintype.card ι)^2

lemma coeff_bound (hM : 0 < M) (F : (ι → ℝ) → ℂ) {B : ℝ} (_hB : 0 ≤ B)
    (hbound : ∀ x, ‖x‖ ≤ 2 → ‖F x‖ ≤ B) (m : ι → ℤ) : ‖coeff M F m‖ ≤ B := by
  have hsum : ‖∑ v : ι → Fin M, conj (fourierWave m (grid v)) * F (grid v)‖ ≤
      (M:ℝ)^Fintype.card ι * B := by
    refine (norm_sum_le _ _).trans ?_
    have hterm (v : ι → Fin M) : ‖conj (fourierWave m (grid v)) * F (grid v)‖ ≤ B := by
      rw [norm_mul, RCLike.norm_conj, norm_fourierWave, one_mul]
      exact hbound _ ((norm_grid v).trans (by norm_num))
    refine (sum_le_sum (fun v _ => hterm v)).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  have hcard : ((fiber M m).card:ℝ) ≤ (M:ℝ)^Fintype.card ι := by
    exact_mod_cast freq_card M m
  rw [coeff, norm_div, norm_mul, Complex.norm_natCast, norm_pow, norm_pow, Complex.norm_natCast]
  rw [div_le_iff₀ (by positivity)]
  refine (mul_le_mul hcard hsum (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

lemma approx_fourier (M : ℕ) (F : (ι → ℝ) → ℂ) (x : ι → ℝ) :
    approx M F x = ∑ m ∈ freqBox ι M, coeff M F m * fourierWave m x := by
  unfold approx
  simp_rw [weight_fourier, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [coeff, mul_sum, sum_div, sum_mul]
  refine sum_congr rfl fun v _ => ?_
  ring

end Fejer

theorem fejer_approx {ι : Type} [Fintype ι] (F : (ι → ℝ) → ℂ) {B L : ℝ}
    (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hbound : ∀ x, ‖x‖ ≤ 2 → ‖F x‖ ≤ B)
    (hlip : ∀ x y, ‖x‖ ≤ 2 → ‖y‖ ≤ 2 → ‖F x - F y‖ ≤ L * ‖x-y‖)
    (hper : ∀ x (n : ι → ℤ), F (x + fun i => (n i : ℝ)) = F x)
    (M : ℕ) (hM : 0 < M) :
    ∃ c : (ι → ℤ) → ℂ, (∀ m ∈ freqBox ι M, ‖c m‖ ≤ B) ∧
      ∀ x : ι → ℝ, ‖F x - ∑ m ∈ freqBox ι M, c m * fourierWave m x‖ ≤
        L * (Fintype.card ι : ℝ) / Real.sqrt M := by
  refine ⟨Fejer.coeff M F,fun m _ => Fejer.coeff_bound hM F hB hbound m,?_⟩
  intro x
  rw [← Fejer.approx_fourier]
  exact Fejer.approximation hM F hL hlip hper x

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.ArchApprox (Apache-2.0). -/

/- Approximation by the compatible archimedean characters. The bound is
uniform over the finite character and over all of its moduli. -/
open NumberField NumberField.Units
open scoped Classical
noncomputable section
namespace CMGold

theorem exists_mode_approx (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
  ∃ C : ℝ, 1 ≤ C ∧ ∀ {d : 𝓞 K}, d ≠ 0 → ∀ (χ : QChar d) (F : Arch K → ℂ)
    (B L : ℝ), 0 ≤ B → 0 ≤ L →
    (∀ s : DIdx K → ℝ, ‖s‖ ≤ 2 → ‖F (archPoint s)‖ ≤ B) →
    (∀ x : Arch K, (∀ v, x v ≠ 0) → ∀ r : ℝ, 0 < r → F (r • x) = F x) →
    (∀ x : Arch K, (∀ v, x v ≠ 0) → ∀ u : (𝓞 K)ˣ,
      qCharEval χ (u : 𝓞 K) * F (emb (u : 𝓞 K) * x) = F x) →
    (∀ s t : DIdx K → ℝ, ‖s‖ ≤ 2 → ‖t‖ ≤ 2 →
      ‖F (archPoint s) - F (archPoint t)‖ ≤ L * ‖s - t‖) →
    ∀ M : ℕ, 1 ≤ M → ∃ c : (DIdx K → ℤ) → ℂ,
      (∀ m, ‖c m‖ ≤ B) ∧ (∀ m, ¬ModeCompat χ m → c m = 0) ∧
      ∀ x : Arch K, (∀ v, x v ≠ 0) →
        ‖F x - ∑ m ∈ freqBox (DIdx K) M, c m * mode χ m x‖ ≤ C * (L + B) / Real.sqrt M := by
  let H : ℝ := 2 * Real.pi * (NumberField.Units.rank K : ℝ)
  let N : ℝ := Fintype.card (DIdx K)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hN : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨(H + 1) * (N + 1), one_le_mul_of_one_le_of_one_le
    (by linarith only [hH]) (by linarith only [hN]), ?_⟩
  intro d hd χ F B L hB hL hb hs hu hl M hM
  have hbound : ∀ s, ‖s‖ ≤ 2 → ‖archLift χ F s‖ ≤ B := by
    intro s h
    rw [archLift_norm]
    exact hb s h
  obtain ⟨c, hc, ha⟩ := fejer_approx (archLift χ F) hB
    (by positivity : 0 ≤ L + H * B) hbound (archLift_lipschitz χ F hb hl)
    (archLift_periodic hd χ F hu) M hM
  let S := freqBox (DIdx K) M
  let g : (DIdx K → ℤ) → ℂ := fun m => if m ∈ S then
    (if ModeCompat χ m then c m else 0) else 0
  refine ⟨g, ?_, ?_, ?_⟩
  · intro m
    dsimp only [g]
    split_ifs with hm hgood
    · exact hc m hm
    · simpa using hB
    · simpa using hB
  · intro m hm
    simp [g, hm]
  intro x hx
  have he : ∑ m ∈ S, g m * mode χ m x =
      ∑ m ∈ S, (if ModeCompat χ m then c m else 0) * mode χ m x := by
    exact Finset.sum_congr rfl fun m hm => by rw [show g m = _ from ite_eq_left hm]
  change ‖F x - ∑ m ∈ S, g m * mode χ m x‖ ≤ _
  rw [he]
  refine (arch_project_approx hd χ F hu S c (archLift_approx χ F hs S c ha) x hx).trans ?_
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  calc
    (L + H * B) * N ≤ ((H + 1) * (L + B)) * (N + 1) := by
      exact mul_le_mul (by nlinarith only [hB, mul_nonneg hH hL]) (by linarith only)
        hN (by positivity)
    _ = _ := by ring

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.BoxShell (Apache-2.0). -/

/- Cut the norm into shells of uniform scaled radial thickness.
The sum of the total variations of the discrepancy on these shells
costs a single logarithm, independently of their thickness. -/
open NumberField
open scoped Classical
noncomputable section
namespace CMGold.BoxGrid

variable {K : Type} [Field K] [NumberField K]

def edge (P i : ℕ) : ℝ := 1 + (i : ℝ) / P

def cut (K : Type) [Field K] [NumberField K] (X P i : ℕ) : ℕ :=
  ⌊(edge P i * X) ^ deg K⌋₊

def shell (K : Type) [Field K] [NumberField K] (X P i : ℕ) : Finset (Ideal (𝓞 K)) :=
  idealBall K (cut K X P (i+1)) \ idealBall K (cut K X P i)

def shells (K : Type) [Field K] [NumberField K] (X P D : ℕ) : Finset (Ideal (𝓞 K)) :=
  idealBall K (cut K X P (D*P)) \ idealBall K (cut K X P 0)

lemma edge_ge (P i : ℕ) : 1 ≤ edge P i := by
  unfold edge
  exact le_add_of_nonneg_right (by positivity)

lemma edge_pos (P i : ℕ) : 0 < edge P i := zero_lt_one.trans_le (edge_ge P i)

lemma edge_mono (P : ℕ) : Monotone (edge P) := by
  intro i j hij
  unfold edge
  gcongr

lemma edge_last {P : ℕ} (hP : 1 ≤ P) (D : ℕ) : edge P (D*P) = D + (1:ℝ) := by
  have hn : (P:ℝ) ≠ 0 := by positivity
  simp [edge, hn, add_comm]

lemma edge_le {P i D : ℕ} (hP : 1 ≤ P) (hi : i ≤ D*P) : edge P i ≤ D + (1:ℝ) := by
  rw [← edge_last hP D]
  exact edge_mono P hi

lemma cut_mono (K : Type) [Field K] [NumberField K] (X P : ℕ) : Monotone (cut K X P) := by
  intro i j hij
  apply Nat.floor_mono
  have he := edge_pos P i
  have hm := edge_mono P hij
  gcongr

lemma cut_ge (K : Type) [Field K] [NumberField K] {X : ℕ} (hX : 1 ≤ X) (P i : ℕ) :
    X ≤ cut K X P i := by
  apply Nat.le_floor
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  calc
    _ = (X:ℝ)^1 := (pow_one _).symm
    _ ≤ (X:ℝ) ^ deg K := pow_le_pow_right₀ hx (deg_pos K)
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_left (by positivity) (edge_ge P i)) _

lemma cut_le (K : Type) [Field K] [NumberField K] {P i D : ℕ} (hP : 1 ≤ P)
    (X : ℕ) (hi : i ≤ D*P) :
    (cut K X P i : ℝ) ≤ (D+1 : ℝ)^deg K * (X:ℝ)^deg K := by
  have he := edge_pos P i
  have hm := edge_le hP hi
  refine (Nat.floor_le (by positivity : 0 ≤ (edge P i * X) ^ deg K)).trans ?_
  rw [mul_pow]
  gcongr

lemma ball_mono {X Y : ℕ} (hle : X ≤ Y) : idealBall K X ⊆ idealBall K Y := by
  intro I hi
  obtain ⟨hI, h⟩ := mem_idealBall.mp hi
  exact mem_idealBall.mpr ⟨hI, h.trans hle⟩

lemma shell_sum {G : Type} [AddCommGroup G] (X P D : ℕ) (f : Ideal (𝓞 K) → G) :
    (∑ I ∈ shells K X P D, f I) =
      ∑ i ∈ Finset.range (D*P), ∑ I ∈ shell K X P i, f I := by
  rw [shells, Finset.sum_sdiff_eq_sub (ball_mono (cut_mono K X P (Nat.zero_le _)))]
  refine (Finset.sum_range_sub (fun i => ∑ I ∈ idealBall K (cut K X P i), f I) (D*P)).symm.trans ?_
  exact Finset.sum_congr rfl fun i _ =>
    (Finset.sum_sdiff_eq_sub (ball_mono (cut_mono K X P (Nat.le_succ i)))).symm

lemma shell_radius {X P i : ℕ} (hX : 0 < X) {I : Ideal (𝓞 K)} (hI : I ∈ shell K X P i) :
    I ≠ 0 ∧ edge P i ≤ boxRadius X I ∧ boxRadius X I ≤ edge P i + 1 / (P:ℝ) := by
  obtain ⟨hu, hl⟩ := Finset.mem_sdiff.mp hI
  obtain ⟨hn, hb⟩ := mem_idealBall.mp hu
  have hl' : cut K X P i < Ideal.absNorm I :=
    lt_of_not_ge fun h => hl (mem_idealBall.mpr ⟨hn, h⟩)
  have he := edge_pos P i
  have hs := edge_pos P (i+1)
  have hx : (0:ℝ) < X := by positivity
  have heq : edge P i + 1 / (P:ℝ) = edge P (i+1) := by
    simp [edge, add_div, add_assoc]
  rw [heq, boxRadius, one_div, le_div_iff₀ hx, div_le_iff₀ hx]
  refine ⟨hn, ?_, ?_⟩
  · have hlt : (edge P i * X) ^ deg K < (Ideal.absNorm I : ℝ) := Nat.lt_of_floor_lt hl'
    have h := Real.rpow_le_rpow (by positivity) hlt.le (by positivity : 0 ≤ (deg K : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (by positivity) (deg_pos K).ne'] at h
  · have hle : (Ideal.absNorm I : ℝ) ≤ (edge P (i+1) * X) ^ deg K :=
      (Nat.cast_le.mpr hb).trans (Nat.floor_le (by positivity))
    have h := Real.rpow_le_rpow (by positivity) hle (by positivity : 0 ≤ (deg K : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (by positivity) (deg_pos K).ne'] at h

lemma box_mem_shells {X P D : ℕ} (hX : 0 < X) (hP : 1 ≤ P) {c : ℤ}
    (hc : geoConst K + 2 ≤ |(c:ℝ)|) (hD : |(c:ℝ)| + geoConst K ≤ D) {x : 𝓞 K}
    (hx : x ∈ box K c X) : spanI x ∈ shells K X P D := by
  have hx' : (0:ℝ) < X := by positivity
  have hel : (X:ℝ) ^ deg K < (nrm x : ℝ) := by
    refine lt_of_lt_of_le (pow_lt_pow_left₀ (by linarith : (X:ℝ) < 2 * X)
      hx'.le (deg_pos K).ne') (nrm_lower_of_le_emb (by positivity) fun v => ?_)
    exact (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ |(c:ℝ)| - geoConst K)
      hx'.le).trans (norm_emb_box_bounds hx v).1
  have hn : spanI x ≠ 0 := by
    rw [Ne, spanI_eq_zero, ← nrm_eq_zero]
    exact Nat.ne_of_gt (by exact_mod_cast (lt_trans (by positivity) hel : (0:ℝ) < nrm x))
  have he := edge_pos P (D*P)
  refine Finset.mem_sdiff.mpr ⟨mem_idealBall.mpr ⟨hn, ?_⟩, ?_⟩
  · rw [absNorm_spanI]
    apply Nat.le_floor
    refine nrm_upper_of_emb_le (by positivity) fun v => (norm_emb_box_bounds hx v).2.trans ?_
    rw [edge_last hP]
    exact mul_le_mul_of_nonneg_right (hD.trans (le_add_of_nonneg_right zero_le_one)) hx'.le
  · intro h
    have h' := (mem_idealBall.mp h).2
    rw [absNorm_spanI, cut, show edge P 0 = 1 by simp [edge], one_mul] at h'
    exact hel.not_ge ((Nat.cast_le.mpr h').trans (Nat.floor_le (by positivity)))

variable [IsPrincipalIdealRing (𝓞 K)]

lemma cross_bound {X P D : ℕ} (hX : 0 < X) (hl : 1 ≤ Real.log X) (hP : 1 ≤ P)
    (κ : ℝ) {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) {I : Ideal (𝓞 K)}
    (hI : I ∈ shells K X P D) :
    ‖boxCross κ χ I‖ ≤ (Real.log ((D+1:ℝ)^deg K) + |κ| + deg K) * Real.log X := by
  have hD : (1:ℝ) ≤ (D+1:ℝ)^deg K :=
    one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg D))
  have hn := Real.log_nonneg hD
  obtain ⟨hI0, hN⟩ := mem_idealBall.mp (Finset.mem_sdiff.mp hI).1
  have hpos : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI0)
  have hb := Real.log_le_log (by positivity : 0 < (Ideal.absNorm I : ℝ))
    ((Nat.cast_le.mpr hN).trans (cut_le K hP X (le_refl (D*P))))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow (X:ℝ)] at hb
  have hv := vm_nonneg I
  have hif : ‖if χ = 1 then (κ:ℂ) else 0‖ ≤ |κ| := by
    split
    · simp
    · simp
  refine (norm_sub_le _ _).trans (le_trans (add_le_add
    (show ‖(vm I : ℂ) * qCharEval χ (gen I)‖ ≤ vm I from ?_) hif) ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv]
    exact mul_le_of_le_one_right hv (norm_qCharEval_le_one hd _ _)
  · have hlog := le_mul_of_one_le_right (add_nonneg hn (abs_nonneg κ)) hl
    linarith only [hlog, (vm_le_log_absNorm I).trans hb]

theorem total_cross_bound (K : Type) [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]
    (κ : ℝ) (D : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
      ∀ {X P : ℕ}, 0 < X → 1 ≤ Real.log X → 1 ≤ P →
      ∀ {d : 𝓞 K}, d ≠ 0 → ∀ χ : QChar d,
      (∑ i ∈ Finset.range (D*P), ∑ I ∈ shell K X P i, ‖boxCross κ χ I‖) ≤
        C * (X:ℝ)^deg K * Real.log X := by
  obtain ⟨G, hG, hg⟩ := card_idealBall_le K
  let S := (D+1:ℝ)^deg K
  let B := Real.log S + |κ| + (deg K : ℝ)
  have hS : 1 ≤ S := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg D))
  have hB : 0 ≤ B := add_nonneg
    (add_nonneg (Real.log_nonneg hS) (abs_nonneg _)) (Nat.cast_nonneg _)
  refine ⟨G * S * B + 1, le_add_of_nonneg_left (by positivity), ?_⟩
  intro X P hX hl hP d hd χ
  have hcard : ((shells K X P D).card : ℝ) ≤ G * (S * (X:ℝ)^deg K) := by
    have h1 : shells K X P D ⊆ idealBall K (cut K X P (D*P)) := Finset.sdiff_subset
    exact (Nat.cast_le.mpr (Finset.card_le_card h1)).trans
      ((hg _).trans (mul_le_mul_of_nonneg_left (cut_le K hP X le_rfl) (by positivity)))
  rw [← shell_sum X P D (fun I => ‖boxCross κ χ I‖)]
  calc
    _ ≤ ∑ _I ∈ shells K X P D, B * Real.log X :=
      Finset.sum_le_sum fun _ hI => cross_bound hX hl hP κ hd χ hI
    _ = ((shells K X P D).card : ℝ) * (B * Real.log X) := by simp
    _ ≤ G * (S * (X:ℝ)^deg K) * (B * Real.log X) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = G * S * B * (X:ℝ)^deg K * Real.log X := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right zero_le_one

variable [IsTotallyComplex K]

/-- One angular polynomial per shell. Its degree is the square of the
radial subdivision parameter, so both errors have the same size. -/
theorem shell_approx (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (c : ℤ) (D : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {X P Q : ℕ}, 0 < X → 1 ≤ P → ∀ {h : Fr K}, near Q X h →
      ∀ {d : 𝓞 K}, d ≠ 0 → ∀ χ : QChar d, ∀ i : ℕ, i < D*P →
      ∃ a : (DIdx K → ℤ) → ℂ, (∀ m, ‖a m‖ ≤ A) ∧ (∀ m, ¬ModeCompat χ m → a m = 0) ∧
        ∀ I ∈ shell K X P i,
          ‖boxProfile c X h χ (boxRadius X I) (emb (gen I)) -
            ∑ m ∈ freqBox (DIdx K) (P^2), a m * mode χ m (emb (gen I))‖ ≤
          A * (Q+1:ℝ) / P := by
  obtain ⟨C, hC, hc⟩ := boxProfile_uniform K c
    (le_add_of_nonneg_left (Nat.cast_nonneg D) : 1 ≤ (D:ℝ) + 1)
  obtain ⟨B, hB, hb⟩ := exists_mode_approx K
  have ha : C ≤ C + 2 * B * C := le_add_of_nonneg_right (by positivity)
  refine ⟨C + 2 * B * C, hC.trans ha, ?_⟩
  intro X P Q hX hP h hh d hd χ i hi
  obtain ⟨hs, ht, hr⟩ := hc hX hh hd χ (edge P i) (edge_ge P i) (edge_le hP hi.le)
  obtain ⟨a, hac, ham, haf⟩ := hb hd χ (boxProfile c X h χ (edge P i))
    C (C * (Q+1:ℝ)) (by positivity) (by positivity) hs
    (fun z _ _ hu => boxProfile_smul _ _ _ _ _ z hu)
    (fun z _ u => boxProfile_unit _ _ _ _ _ z u) ht (P^2) (by exact Nat.one_le_pow _ _ hP)
  refine ⟨a, fun m => (hac m).trans ha, ham, ?_⟩
  intro I hI
  obtain ⟨hne, hl, hu⟩ := shell_radius hX hI
  have hp : |boxRadius X I - edge P i| ≤ 1 / (P:ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith only [hu]
  have hf := haf (emb (gen I)) (emb_ne_zero (gen_ne_zero hne))
  rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg P)] at hf
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (boxProfile c X h χ (edge P i) (emb (gen I))) _).trans ?_
  refine (add_le_add ((hr I hne _ ((edge_ge P i).trans hl)).trans
    (mul_le_mul_of_nonneg_left hp (by positivity))) hf).trans ?_
  have hq : C ≤ C * (Q+1:ℝ) := le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_left (Nat.cast_nonneg Q))
  calc
    _ ≤ C * (Q+1:ℝ) * (1 / P) + B * (C * (Q+1:ℝ) + C * (Q+1:ℝ)) / P := by gcongr
    _ = _ := by ring

private lemma poly_bound {ι μ : Type} (T : Finset ι) (U : Finset μ) (g f : ι → ℂ)
    (a : μ → ℂ) (w : μ → ι → ℂ) {E H : ℝ}
    (hf : ∀ I ∈ T, ‖f I - ∑ m ∈ U, a m * w m I‖ ≤ E)
    (hw : ∀ m ∈ U, ‖a m * ∑ I ∈ T, g I * w m I‖ ≤ H) :
    ‖∑ I ∈ T, g I * f I‖ ≤ (∑ I ∈ T, ‖g I‖) * E + (U.card : ℝ) * H := by
  refine (norm_le_norm_sub_add _ (∑ I ∈ T, g I * ∑ m ∈ U, a m * w m I)).trans ?_
  refine add_le_add ?_ ?_
  · rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    apply norm_sum_le_of_le
    intro I hI
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (hf I hI) (norm_nonneg _)
  · have he : (∑ I ∈ T, g I * ∑ m ∈ U, a m * w m I) =
        ∑ m ∈ U, a m * ∑ I ∈ T, g I * w m I := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [he]
    exact (norm_sum_le_of_le U (n := fun _ => H) hw).trans (by simp)

private lemma freq_le {ι : Type} [Fintype ι] {M : ℕ} {m : ι → ℤ} (hm : m ∈ freqBox ι M) :
    ‖fun i => (m i : ℝ)‖ ≤ M := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  have h : |m i| ≤ (M:ℤ) := abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hm i))
  exact_mod_cast h

omit [IsTotallyComplex K] in
private lemma mode_shell {X P D B k : ℕ} (hX : 2 ≤ X) (hl : 1 ≤ Real.log X) (hP : 1 ≤ P)
    {C : ℝ} (hC : 0 < C) (κ : ℝ) {d : 𝓞 K} (hn : nrm d ≤ P) (χ : QChar d)
    {m : DIdx K → ℤ} (hm : m ∈ freqBox (DIdx K) (P^2))
    (he : ∀ N : ℕ, 2 ≤ N → ‖∑ I ∈ idealBall K N, boxCross κ χ I * mode χ m (emb (gen I))‖ ≤
      C * ((nrm d : ℝ) + ‖fun i => (m i : ℝ)‖ + 2) ^ k * N / Real.log N ^ B)
    {i : ℕ} (hi : i < D*P) :
    ‖∑ I ∈ shell K X P i, boxCross κ χ I * mode χ m (emb (gen I))‖ ≤
      2 * (C * (4 * (P:ℝ)^2)^k * ((D+1:ℝ)^deg K * (X:ℝ)^deg K) / Real.log X ^ B) := by
  have hc : (nrm d : ℝ) + ‖fun i => (m i : ℝ)‖ + 2 ≤ 4 * (P:ℝ)^2 := by
    have h₁ : (nrm d : ℝ) ≤ P := by exact_mod_cast hn
    have h₂ := freq_le hm
    rw [Nat.cast_pow] at h₂
    have hp : (1:ℝ) ≤ P := by exact_mod_cast hP
    nlinarith only [h₁, h₂, hp, sq_nonneg ((P:ℝ)-1)]
  have hend (j : ℕ) (hj : j ≤ D*P) :
      ‖∑ I ∈ idealBall K (cut K X P j), boxCross κ χ I * mode χ m (emb (gen I))‖ ≤
      C * (4 * (P:ℝ)^2)^k * ((D+1:ℝ)^deg K * (X:ℝ)^deg K) / Real.log X ^ B := by
    have hge := cut_ge K (show 1 ≤ X by omega) P j
    have hu := cut_le K hP X hj
    have hlo := Real.log_le_log (by positivity : 0 < (X:ℝ)) (Nat.cast_le.mpr hge)
    refine (he _ (hX.trans hge)).trans ?_
    exact div_le_div₀ (by positivity)
      (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc _) hC.le)
        hu (by positivity) (by positivity)) (by positivity)
      (pow_le_pow_left₀ (by positivity) hlo _)
  rw [shell, Finset.sum_sdiff_eq_sub (ball_mono (cut_mono K X P (Nat.le_succ i))), two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hend _ hi) (hend _ hi.le))

private lemma combine {Y L Z P A G D C R : ℝ} (t k B : ℕ)
    (hY : 0 ≤ Y) (hL : 0 ≤ L) (hZ : 0 ≤ Z) (hP : 1 ≤ P)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hC : 0 ≤ C) (hR : 0 ≤ R) :
    G * Y * L * (A * Z / P) +
      D * P * ((2*P^2+1)^t * (A * (2 * (C * (4 * P^2)^k * (R * Y) / L^B)))) ≤
    max (G*A) (D*3^t*A*2*C*4^k*R) * Y * (Z * L / P + P^(1 + 2*t + 2*k) / L^B) := by
  have h : 2 * P^2 + 1 ≤ 3 * P^2 := by nlinarith only [hP, sq_nonneg (P-1)]
  calc
    _ ≤ G * Y * L * (A * Z / P) +
        D * P * ((3*P^2)^t * (A * (2 * (C * (4 * P^2)^k * (R * Y) / L^B)))) := by
      gcongr
    _ = G * A * Y * (Z * L / P) +
        D*3^t*A*2*C*4^k*R * Y * (P^(1 + 2*t + 2*k) / L^B) := by
      rw [mul_pow 3, mul_pow 4, pow_add, pow_add, pow_mul, pow_mul]
      ring
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hY)
          (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hY)
          (by positivity))

/-- Transfer the estimates for angular modes to character sums in translated
boxes. The exponent of the polynomial cost does not depend on the saving. -/
theorem character_bound {κ : ℝ} (hm : ModeEstimate K κ) {c : ℤ}
    (hc : geoConst K + 2 ≤ |(c:ℝ)|) :
    ∃ T : ℕ, ∀ B : ℕ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ {X P Q : ℕ}, 2 ≤ X → 1 ≤ Real.log X → 1 ≤ P → ∀ {h : Fr K}, near Q X h →
      ∀ {d : 𝓞 K}, d ≠ 0 → nrm d ≤ P → ∀ χ : QChar d, ‖boxCharError c X h κ χ‖ ≤
        C * (X:ℝ)^deg K *
          ((Q+1:ℝ) * Real.log X / P + (P:ℝ)^T / Real.log X ^ B) := by
  obtain ⟨D, hD⟩ := exists_nat_gt (|(c:ℝ)| + geoConst K)
  obtain ⟨A, hA, ha⟩ := shell_approx K c D
  obtain ⟨G, hG, hg⟩ := total_cross_bound K κ D
  obtain ⟨k, hk⟩ := hm
  let t := Fintype.card (DIdx K)
  refine ⟨1 + 2*t + 2*k, ?_⟩
  intro B
  obtain ⟨C, hC, he⟩ := hk B
  let R := (D+1:ℝ)^deg K
  refine ⟨max (G*A) ((D:ℝ)*3^t*A*2*C*4^k*R),
    (one_le_mul_of_one_le_of_one_le hG hA).trans (le_max_left _ _), ?_⟩
  intro X P Q hX hl hP h hh d hd hn χ
  have hX' : 0 < X := by omega
  have hp : (1:ℝ) ≤ P := by exact_mod_cast hP
  let E := A * (Q+1:ℝ) / P
  let H := 2 * (C * (4 * (P:ℝ)^2)^k * (R * (X:ℝ)^deg K) / Real.log X ^ B)
  let U := freqBox (DIdx K) (P^2)
  have hR : 0 ≤ R := by unfold R; positivity
  have hH : 0 ≤ H := by unfold H; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  rw [boxCharError_ideal_sum hX' h κ χ
      (fun _ hx => box_mem_shells hX' hP hc hD.le hx)
      (fun _ hI => (mem_idealBall.mp (Finset.mem_sdiff.mp hI).1).1), shell_sum]
  calc
    _ ≤ ∑ i ∈ Finset.range (D*P),
        ((∑ I ∈ shell K X P i, ‖boxCross κ χ I‖) * E + (U.card:ℝ) * (A * H)) := by
      apply norm_sum_le_of_le
      intro i hi
      have hi' := Finset.mem_range.mp hi
      obtain ⟨a, ha₁, ha₂, haf⟩ := ha hX' hP hh hd χ i hi'
      refine poly_bound _ U (boxCross κ χ)
        (fun I => boxProfile c X h χ (boxRadius X I) (emb (gen I))) a
        (fun m I => mode χ m (emb (gen I))) haf ?_
      intro m hmem
      by_cases hmc : ModeCompat χ m
      · rw [norm_mul]
        exact mul_le_mul (ha₁ _) (mode_shell hX hl hP hC κ hn χ hmem (he hd χ m hmc) hi')
          (norm_nonneg _) (by positivity)
      · rw [ha₂ m hmc, zero_mul, norm_zero]
        positivity
    _ = (∑ i ∈ Finset.range (D*P), ∑ I ∈ shell K X P i, ‖boxCross κ χ I‖) * E +
        (D:ℝ) * P * ((2 * (P:ℝ)^2 + 1)^t * (A * H)) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      simp only [U, card_freqBox, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one, t]
    _ ≤ G * (X:ℝ)^deg K * Real.log X * E +
        (D:ℝ) * P * ((2 * (P:ℝ)^2 + 1)^t * (A * H)) :=
      by exact add_le_add_left (mul_le_mul_of_nonneg_right (hg hX' hl hP hd χ) hE) _
    _ ≤ _ := combine t k B (by positivity) (by positivity) (by positivity) hp
      (by positivity) (by positivity) hC.le hR

end CMGold.BoxGrid
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.BoxPNT (Apache-2.0). -/

/- Choose the radial mesh after fixing the desired logarithmic saving.
The mode estimate can then be applied at an arbitrarily stronger saving. -/
open NumberField Filter
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

private lemma box_log_balance {A B T S : ℕ} {L Q P C Y : ℝ}
    (hL : 1 ≤ L) (hq : Q ≤ L^A) (hp : L^(A+1+(B+1)) ≤ P) (hu : P ≤ L^S)
    (hC : 1 ≤ C) (hc : 3*C ≤ L) (hy : 0 ≤ Y) :
    C * Y * ((Q+1)*L/P + P^T / L^(S*T+(B+1))) ≤ Y / L^B := by
  have hq' : Q+1 ≤ 2 * L^A := by linarith only [hq, one_le_pow₀ (n := A) hL]
  have hp' : 0 < P := lt_of_lt_of_le (by positivity) hp
  have h₁ : (Q+1)*L/P ≤ 2 / L^(B+1) := by
    calc
      _ ≤ 2*L^(A+1) / L^(A+1+(B+1)) := by
        refine div_le_div₀ (by positivity) ?_ (by positivity) hp
        rw [pow_succ, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hq' (by positivity)
      _ = _ := by rw [pow_add L (A+1)]; field_simp
  have h₂ : P^T / L^(S*T+(B+1)) ≤ 1 / L^(B+1) := by
    calc
      _ ≤ (L^S)^T / L^(S*T+(B+1)) := by gcongr
      _ = _ := by rw [pow_add, pow_mul]; field_simp
  calc
    _ ≤ C * Y * (2 / L^(B+1) + 1 / L^(B+1)) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)
    _ = (3*C) * Y / L^(B+1) := by ring
    _ ≤ L * Y / L^(B+1) := by gcongr
    _ = _ := by rw [pow_succ]; field_simp

variable [IsTotallyComplex K] [IsPrincipalIdealRing (𝓞 K)]

/-- Uniform character estimate, also valid for the trivial modulus. -/
theorem box_character_estimate {κ : ℝ} (hm : ModeEstimate K κ) {c : ℤ}
    (hc : geoConst K + 2 ≤ |(c:ℝ)|) (A B J : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ {h : Fr K}, near (scale A X) X h →
      ∀ {d : 𝓞 K}, d ≠ 0 → (nrm d : ℝ) ≤ Real.log (X:ℝ)^J →
      ∀ χ : QChar d, ‖boxCharError c X h κ χ‖ ≤ skipBound K B X := by
  obtain ⟨T, ht⟩ := BoxGrid.character_bound hm hc
  let D := max (A+1+(B+1)) J
  obtain ⟨C, hC, he⟩ := ht ((D+1)*T+(B+1))
  filter_upwards [eventually_ge_atTop 2, Minor.log_ge 1, Minor.log_ge (3*C),
    Minor.scale_large D 1] with X hX hl hcl hp
  rw [one_mul] at hp
  intro h hh d hd hn χ
  have hnd : nrm d ≤ scale (D+1) X :=
    Nat.cast_le (α := ℝ) |>.mp (hn.trans
      ((pow_le_pow_right₀ hl (le_max_right _ _)).trans hp))
  exact (he hX hl (Minor.scale_pos (D+1) hl) hh hd hnd χ).trans
    (box_log_balance hl (Minor.scale_le A X)
      ((pow_le_pow_right₀ hl (le_max_left _ J)).trans hp)
      (Minor.scale_le (D+1) X) hC hcl (by positivity))

/-- A major arc is described by a Ramanujan coefficient and the unweighted
lattice sum, uniformly for every fixed pair of logarithmic exponents. -/
theorem box_major_estimate {κ : ℝ} (hm : ModeEstimate K κ) {c : ℤ}
    (hc : geoConst K + 2 ≤ |(c:ℝ)|) : MajorEstimate K c κ := by
  intro A B
  let J := A * deg K
  filter_upwards [Minor.log_ge 3, box_character_estimate hm hc A (B+(J+1)) J] with X hL he
  intro r h hr hrA hh
  let q := addOrderOf r
  have hq : (q : 𝓞 K) ≠ 0 := by exact_mod_cast hr.ne'
  have hl : 1 ≤ Real.log (X:ℝ) := by linarith only [hL]
  have hqJ : (q:ℝ)^deg K ≤ Real.log (X:ℝ)^J := by
    rw [show J = A * deg K from rfl, pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      ((Nat.cast_le.mpr hrA).trans (Minor.scale_le A X)) _
  have hn : (nrm (q : 𝓞 K) : ℝ) ≤ Real.log (X:ℝ)^J := by
    rwa [nrm_natCast, Nat.cast_pow]
  have h1 : (nrm (1 : 𝓞 K) : ℝ) ≤ Real.log (X:ℝ)^J := by
    have heq : nrm (1 : 𝓞 K) = 1 := by simpa using nrm_natCast K 1
    simpa only [heq, Nat.cast_one] using (one_le_pow₀ (n := J) hl)
  have h0 : near (scale A X) X (0:Fr K) := by
    rw [near, width_zero]
    positivity
  have hq' : (q:ℝ)^deg K + 2 ≤ Real.log (X:ℝ)^(J+1) := by
    rw [pow_succ]
    have hp := one_le_pow₀ (n := J) hl
    linarith only [hqJ, hp, mul_le_mul_of_nonneg_left hL (zero_le_one.trans hp)]
  refine (box_major_reduction c X r h κ (q := q) rfl hr
    (Minor.skip_nonneg K (B+(J+1)) X) (he hh hq hn)
    (he h0 one_ne_zero h1 1) (he h0 hq hn 1)).trans ?_
  exact (mul_le_mul_of_nonneg_right hq' (Minor.skip_nonneg _ _ _)).trans_eq
    (Minor.skip_mul K B (J+1) (zero_lt_one.trans_le hl))

end CMGold
end

end
