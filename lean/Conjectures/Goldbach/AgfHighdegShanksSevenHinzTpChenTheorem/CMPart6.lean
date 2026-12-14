import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart1
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart2
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart4
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart5

/-
Bundled number-field lattice, character, and Hecke L-function helpers
from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary in
https://github.com/CGandGameEngineLearner/goldbach-proofs (Apache-2.0).
Modules included: ArchLipschitz, Torus, Fejer, Generators, IdealMoments, Vaughan, MinorScale, PrimePowers.
-/

section
-- Bundled module ArchLipschitz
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
-- Bundled module Torus
/- Additive characters on the integral lattice. -/
open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

theorem wave_add (t : Fr K) (x y : 𝓞 K) :
    wave t (x + y) = wave t x * wave t y := by
  rw [wave, map_add, AddCircle.toCircle_add, Circle.coe_mul]
  rfl

theorem wave_add_left (t u : Fr K) (x : 𝓞 K) :
    wave (t + u) x = wave t x * wave u x := by
  rw [wave, AddMonoidHom.add_apply, AddCircle.toCircle_add, Circle.coe_mul]
  rfl

theorem wave_zero (t : Fr K) : wave t 0 = 1 := by simp [wave]

theorem wave_zero_left (x : 𝓞 K) : wave 0 x = 1 := by simp [wave]

theorem wave_neg (t : Fr K) (x : 𝓞 K) : wave t (-x) = star (wave t x) := by
  rw [wave, map_neg, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]
  rfl

theorem wave_neg_left (t : Fr K) (x : 𝓞 K) : wave (-t) x = star (wave t x) := by
  rw [wave, AddMonoidHom.neg_apply, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]
  rfl

theorem wave_sub (t : Fr K) (x y : 𝓞 K) :
    wave t (x - y) = wave t x * star (wave t y) := by
  rw [sub_eq_add_neg, wave_add, wave_neg]

theorem wave_sub_left (t u : Fr K) (x : 𝓞 K) :
    wave (t - u) x = wave t x * star (wave u x) := by
  rw [sub_eq_add_neg, wave_add_left, wave_neg_left]

theorem wave_nsmul (t : Fr K) (n : ℕ) (x : 𝓞 K) :
    wave t (n • x) = wave t x ^ n := by
  simp only [wave, map_nsmul, AddCircle.toCircle_nsmul, Circle.coe_pow]

theorem wave_nsmul_left (n : ℕ) (t : Fr K) (x : 𝓞 K) :
    wave (n • t) x = wave t x ^ n := by
  simp only [wave, AddMonoidHom.nsmul_apply, AddCircle.toCircle_nsmul, Circle.coe_pow]

theorem wave_zsmul (t : Fr K) (n : ℤ) (x : 𝓞 K) :
    wave t (n • x) = wave t x ^ n := by
  simp only [wave, map_zsmul, AddCircle.toCircle_zsmul, Circle.coe_zpow]

theorem wave_zsmul_left (n : ℤ) (t : Fr K) (x : 𝓞 K) :
    wave (n • t) x = wave t x ^ n := by
  simp only [wave, AddMonoidHom.zsmul_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow]

theorem norm_wave (t : Fr K) (x : 𝓞 K) : ‖wave t x‖ = 1 := Circle.norm_coe _

theorem wave_eq_one_iff (t : Fr K) (x : 𝓞 K) : wave t x = 1 ↔ t x = 0 := by
  constructor
  · intro h
    apply AddCircle.injective_toCircle one_ne_zero
    apply Subtype.ext
    simpa [wave] using h
  · intro h
    simp [wave, h]

/-- Pull a frequency back by multiplication on the lattice. -/
def mulFr (t : Fr K) (x : 𝓞 K) : Fr K where
  toFun y := t (x * y)
  map_zero' := by simp
  map_add' y z := by rw [mul_add, map_add]

theorem mulFr_apply (t : Fr K) (x y : 𝓞 K) : mulFr t x y = t (x * y) := rfl

theorem wave_mulFr (t : Fr K) (x y : 𝓞 K) : wave (mulFr t x) y = wave t (x * y) := rfl

theorem mulFr_add (t : Fr K) (x y : 𝓞 K) : mulFr t (x + y) = mulFr t x + mulFr t y := by
  ext z
  simp [mulFr_apply, add_mul]

theorem mulFr_sub (t : Fr K) (x y : 𝓞 K) : mulFr t (x - y) = mulFr t x - mulFr t y := by
  ext z
  simp [mulFr_apply, sub_mul]

theorem mulFr_mul (t : Fr K) (x y : 𝓞 K) : mulFr t (x * y) = mulFr (mulFr t x) y := by
  ext z
  simp [mulFr_apply, mul_assoc]

/-- A lattice character with prescribed values on the integral basis. -/
def frOfBasis (v : Idx K → AddCircle (1 : ℝ)) : Fr K :=
  ((RingOfIntegers.basis K).constr ℤ v).toAddMonoidHom

theorem frOfBasis_apply (v : Idx K → AddCircle (1 : ℝ)) (i : Idx K) :
    frOfBasis v (RingOfIntegers.basis K i) = v i :=
  (RingOfIntegers.basis K).constr_basis ℤ v i

theorem fr_eq_sum (t : Fr K) (x : 𝓞 K) :
    t x = ∑ i, coord x i • t (RingOfIntegers.basis K i) := by
  have h := congrArg t ((RingOfIntegers.basis K).sum_repr x)
  simpa only [map_sum, map_zsmul, coord] using h.symm

theorem fr_ext {t u : Fr K}
    (h : ∀ i, t (RingOfIntegers.basis K i) = u (RingOfIntegers.basis K i)) : t = u := by
  ext x
  rw [fr_eq_sum t, fr_eq_sum u]
  simp only [h]

theorem width_nonneg (t : Fr K) : 0 ≤ width t := norm_nonneg _

theorem width_zero : width (0 : Fr K) = 0 := by simp [width]

theorem width_neg (t : Fr K) : width (-t) = width t := by
  change ‖-(fun i => t (RingOfIntegers.basis K i))‖ = _
  exact norm_neg _

theorem width_add_le (t u : Fr K) : width (t + u) ≤ width t + width u :=
  norm_add_le (fun i => t (RingOfIntegers.basis K i)) (fun i => u (RingOfIntegers.basis K i))

theorem width_sub_le (t u : Fr K) : width (t - u) ≤ width t + width u :=
  norm_sub_le (fun i => t (RingOfIntegers.basis K i)) (fun i => u (RingOfIntegers.basis K i))

theorem width_sub_comm (t u : Fr K) : width (t - u) = width (u - t) := by
  rw [← width_neg, neg_sub]

theorem width_le_iff {t : Fr K} {r : ℝ} (hr : 0 ≤ r) :
    width t ≤ r ↔ ∀ i, ‖t (RingOfIntegers.basis K i)‖ ≤ r :=
  pi_norm_le_iff_of_nonneg hr

theorem width_lt_iff {t : Fr K} {r : ℝ} (hr : 0 < r) :
    width t < r ↔ ∀ i, ‖t (RingOfIntegers.basis K i)‖ < r :=
  pi_norm_lt_iff hr

theorem norm_fr_basis_le_width (t : Fr K) (i : Idx K) :
    ‖t (RingOfIntegers.basis K i)‖ ≤ width t :=
  norm_le_pi_norm (fun j => t (RingOfIntegers.basis K j)) i

theorem width_eq_zero_iff {t : Fr K} : width t = 0 ↔ t = 0 := by
  refine ⟨fun h => fr_ext fun i => ?_, fun h => h ▸ width_zero⟩
  have hs := norm_fr_basis_le_width t i
  rw [h] at hs
  exact norm_le_zero_iff.mp hs

theorem width_le_half (t : Fr K) : width t ≤ 1 / 2 := by
  apply (width_le_iff (by norm_num)).mpr
  intro i
  simpa only [abs_one] using AddCircle.norm_le_half_period (1 : ℝ)
    (x := t (RingOfIntegers.basis K i)) one_ne_zero

theorem width_nsmul_le (n : ℕ) (t : Fr K) : width (n • t) ≤ (n : ℝ) * width t := by
  change ‖n • (fun i => t (RingOfIntegers.basis K i))‖ ≤ _
  exact norm_nsmul_le

theorem norm_fr_apply_le (t : Fr K) (x : 𝓞 K) :
    ‖t x‖ ≤ (deg K : ℝ) * ht x * width t := by
  have hht : 0 ≤ ht x := norm_nonneg _
  rw [fr_eq_sum]
  calc
    _ ≤ ∑ i, ‖coord x i • t (RingOfIntegers.basis K i)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Idx K, ht x * width t := by
      refine Finset.sum_le_sum fun i _ => (norm_zsmul_le _ _).trans ?_
      have hi : ‖coord x i‖ ≤ ht x := by
        simpa only [ht, Int.norm_cast_real] using
          norm_le_pi_norm (fun j => (coord x j : ℝ)) i
      exact mul_le_mul hi (norm_fr_basis_le_width t i) (norm_nonneg _) hht
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]

theorem order_mul_width {t : Fr K} (ht : t ≠ 0) {m : ℕ} (hm : 0 < m)
    (he : m • t = 0) : 1 ≤ (m : ℝ) * width t := by
  obtain ⟨i, hi⟩ : ∃ i, t (RingOfIntegers.basis K i) ≠ 0 := by
    by_contra! h
    exact ht (fr_ext h)
  have hmi : m • t (RingOfIntegers.basis K i) = 0 :=
    DFunLike.congr_fun he (RingOfIntegers.basis K i)
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hmi
  have hf := addOrderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos hd hm)
  have hl := AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder hf hi
  rw [nsmul_eq_mul] at hl
  exact hl.trans (mul_le_mul (Nat.cast_le.mpr (Nat.le_of_dvd hm hd))
    (norm_fr_basis_le_width t i) (norm_nonneg _) (Nat.cast_nonneg _))

/-- A representative of the shortest displacement on the unit circle. -/
theorem exists_lift_angle (u : AddCircle (1 : ℝ)) :
    ∃ a : ℝ, (a : AddCircle (1 : ℝ)) = u ∧ |a| = ‖u‖ := by
  obtain ⟨x⟩ := u
  change ∃ a : ℝ, (a : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) ∧
    |a| = ‖(x : AddCircle (1 : ℝ))‖
  refine ⟨x - (round x : ℝ), ?_, UnitAddCircle.norm_eq.symm⟩
  have hz : ((round x : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨round x, by simp⟩
  rw [AddCircle.coe_sub, hz, sub_zero]

def liftAngle (u : AddCircle (1 : ℝ)) : ℝ := (exists_lift_angle u).choose

theorem liftAngle_coe (u : AddCircle (1 : ℝ)) :
    (liftAngle u : AddCircle (1 : ℝ)) = u := (exists_lift_angle u).choose_spec.1

theorem abs_liftAngle (u : AddCircle (1 : ℝ)) : |liftAngle u| = ‖u‖ :=
  (exists_lift_angle u).choose_spec.2

def liftFr (t : Fr K) (i : Idx K) : ℝ := liftAngle (t (RingOfIntegers.basis K i))

theorem liftFr_coe (t : Fr K) (i : Idx K) :
    (liftFr t i : AddCircle (1 : ℝ)) = t (RingOfIntegers.basis K i) :=
  liftAngle_coe _

theorem abs_liftFr (t : Fr K) (i : Idx K) :
    |liftFr t i| = ‖t (RingOfIntegers.basis K i)‖ := abs_liftAngle _

theorem norm_liftFr (t : Fr K) : ‖liftFr t‖ = width t := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (width_nonneg t)).mpr
    intro i
    rw [Real.norm_eq_abs, abs_liftFr]
    exact norm_fr_basis_le_width t i
  · apply (width_le_iff (norm_nonneg _)).mpr
    intro i
    rw [← abs_liftFr, ← Real.norm_eq_abs]
    exact norm_le_pi_norm _ i

theorem fr_apply_eq_lift (t : Fr K) (x : 𝓞 K) :
    t x = ((∑ i, liftFr t i * (coord x i : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
  rw [fr_eq_sum]
  change _ = (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) (∑ i, _)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, ← zsmul_eq_mul, map_zsmul]
  exact congrArg (fun u : AddCircle (1 : ℝ) => coord x i • u) (liftFr_coe t i).symm

theorem wave_eq_exp (t : Fr K) (x : 𝓞 K) :
    wave t x = Complex.exp (((2 * Real.pi * ∑ i, liftFr t i * (coord x i : ℝ) : ℝ) : ℂ) *
      Complex.I) := by
  rw [wave, fr_apply_eq_lift, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]

theorem norm_wave_sub_one_eq (t : Fr K) (x : 𝓞 K) :
    ‖wave t x - 1‖ = 2 * |Real.sin (Real.pi * liftAngle (t x))| := by
  let a := liftAngle (t x)
  have ha : wave t x = Complex.exp (Complex.I * ((2 * Real.pi * a : ℝ) : ℂ)) := by
    unfold wave
    conv_lhs => rw [← liftAngle_coe (t x)]
    rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, mul_comm]
  rw [ha, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * a / 2 = Real.pi * a by ring]
  simp [a]

theorem norm_wave_sub_one_le (t : Fr K) (x : 𝓞 K) :
    ‖wave t x - 1‖ ≤ 2 * Real.pi * ‖t x‖ := by
  rw [norm_wave_sub_one_eq]
  have h := Real.abs_sin_le_abs (x := Real.pi * liftAngle (t x))
  rw [abs_mul, abs_of_pos Real.pi_pos, abs_liftAngle] at h
  linarith

theorem norm_wave_sub_one_ge (t : Fr K) (x : 𝓞 K) :
    4 * ‖t x‖ ≤ ‖wave t x - 1‖ := by
  rw [norm_wave_sub_one_eq]
  have hb : |Real.pi * liftAngle (t x)| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos, abs_liftAngle]
    have h := AddCircle.norm_le_half_period 1 (x := t x) one_ne_zero
    rw [abs_one] at h
    nlinarith [Real.pi_pos]
  have hs := Real.mul_abs_le_abs_sin hb
  rw [abs_mul, abs_of_pos Real.pi_pos, abs_liftAngle,
    ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hs
  linarith

theorem norm_wave_sub_le (t : Fr K) (x y : 𝓞 K) :
    ‖wave t x - wave t y‖ ≤ 2 * Real.pi * ‖t (x - y)‖ := by
  have h : wave t x - wave t y = (wave t (x - y) - 1) * wave t y := by
    rw [sub_mul, one_mul, ← wave_add, sub_add_cancel]
  rw [h, norm_mul, norm_wave, mul_one]
  exact norm_wave_sub_one_le _ _

end CMGold
end
end

section
-- Bundled module Fejer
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
-- Bundled module Generators
open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

section PID

variable [IsPrincipalIdealRing (𝓞 K)]

theorem gen_ht_le (K : Type) [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ I : Ideal (𝓞 K),
      ht (gen I) ≤ C * (Ideal.absNorm I : ℝ) ^ (1 / (deg K : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := gen_emb_bounds K
  refine ⟨geoConst K * C, one_le_mul_of_one_le_of_one_le (one_le_geoConst K) hC, fun I => ?_⟩
  rw [mul_assoc]
  refine (ht_le_norm_emb _).trans (mul_le_mul_of_nonneg_left ?_ (geoConst_pos K).le)
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun v => (hb I v).2)

/-- Division by the chosen generator at its natural scale. -/
theorem gen_div_bound (K : Type) [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (I : Ideal (𝓞 K)) (y : 𝓞 K),
      (Ideal.absNorm I : ℝ) ^ (1 / (deg K : ℝ)) * ht y ≤ C * ht (gen I * y) := by
  obtain ⟨C, hC, hb⟩ := gen_emb_bounds K
  refine ⟨C * (geoConst K) ^ 2, one_le_mul_of_one_le_of_one_le hC
    (one_le_pow₀ (one_le_geoConst K)), fun I y => ?_⟩
  have hp := zero_lt_one.trans_le hC
  have h := ht_mul_inverse (y := y) (by positivity) (fun v => (hb I v).1)
  rw [div_mul_eq_mul_div] at h
  rw [mul_assoc, mul_comm C]
  exact (div_le_iff₀ hp).mp h

theorem exists_small_generator (K : Type) [Field K] [NumberField K]
    [IsPrincipalIdealRing (𝓞 K)] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ I : Ideal (𝓞 K), I ≠ 0 → ∃ x : 𝓞 K,
      spanI x = I ∧ ht x ≤ C * (Ideal.absNorm I : ℝ) ^ (1 / (deg K : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := gen_ht_le K
  exact ⟨C, hC, fun I _ => ⟨gen I, spanI_gen I, hb I⟩⟩

/-- Inject the ideals into an integral coordinate cube of the right radius. -/
theorem card_idealBall_le (K : Type) [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℕ, ((idealBall K X).card : ℝ) ≤ C * X := by
  obtain ⟨C, hC, hb⟩ := gen_ht_le K
  refine ⟨(2 * C + 3) ^ deg K, one_le_pow₀ (by linarith), fun X => ?_⟩
  by_cases hX : X = 0
  · have he : idealBall K X = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr (fun I hI => ?_)
      obtain ⟨h0, hn⟩ := mem_idealBall.mp hI
      exact h0 (Ideal.absNorm_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hn.trans_eq hX)))
    simp [hX, show idealBall K 0 = ∅ by rwa [hX] at he]
  let t := (X : ℝ) ^ (1 / (deg K : ℝ))
  have ht : 1 ≤ t :=
    Real.one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hX) (by positivity)
  have ht' : t ^ deg K = (X : ℝ) := by
    unfold t
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (deg_pos K).ne']
  have hcard : (idealBall K X).card ≤ (cube K ⌈C * t⌉₊).card := by
    refine Finset.card_le_card_of_injOn gen ?_ gen_injective.injOn
    intro I hI
    apply mem_cube.mpr
    refine (hb I).trans (le_trans ?_ (Nat.le_ceil _))
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr (mem_idealBall.mp hI).2) (by positivity)) (zero_le_one.trans hC)
  rw [card_cube] at hcard
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ C * t by positivity)
  calc
    _ ≤ (((2 * ⌈C * t⌉₊ + 1) ^ deg K : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    _ = (2 * (⌈C * t⌉₊ : ℝ) + 1) ^ deg K := by push_cast; rfl
    _ ≤ ((2 * C + 3) * t) ^ deg K := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    _ = _ := by rw [mul_pow, ht']

end PID

/-- In a balanced family, the ideal determines the element up to a
uniformly bounded number of units. -/
theorem gen_fiber_bound (K : Type) [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]
    {H : ℝ} (hH : 1 ≤ H) :
    ∃ C : ℕ, ∀ (R : ℝ), 1 ≤ R → ∀ (I : Ideal (𝓞 K)) (s : Finset (𝓞 K)),
      (∀ y ∈ s, spanI y = I ∧ ht y ≤ H * R ∧ R ^ deg K ≤ H * nrm y) → s.card ≤ C := by
  obtain ⟨D, hD, hdiv⟩ := gen_div_bound K
  let T := cube K ⌈H * (D * H)⌉₊
  refine ⟨T.card, fun R hR I s hs => ?_⟩
  refine Finset.card_le_card_of_surjOn (fun u => gen I * u) ?_
  intro y hy
  obtain ⟨hI, hh, hn⟩ := hs y hy
  obtain ⟨u, hu⟩ := spanI_eq_iff_exists_unit.mp hI
  refine ⟨(u : 𝓞 K), ?_, hu.symm⟩
  have hHp := zero_le_one.trans hH
  have hDp := zero_le_one.trans hD
  let t := (Ideal.absNorm I : ℝ) ^ (1 / (deg K : ℝ))
  have hroot : R ≤ H * t := by
    apply le_of_pow_le_pow_left₀ (deg_pos K).ne' (by unfold t; positivity)
    rw [mul_pow, show t ^ deg K = (Ideal.absNorm I : ℝ) by
      unfold t
      rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (deg_pos K).ne']]
    rw [← hI, absNorm_spanI]
    have hpow : H ≤ H ^ deg K := by
      simpa only [pow_one] using pow_le_pow_right₀ hH (show 1 ≤ deg K from deg_pos K)
    exact hn.trans (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _))
  have hq := hdiv I u
  rw [← hu] at hq
  apply mem_cube.mpr
  refine le_trans ?_ (Nat.le_ceil _)
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hR)
  calc
    _ ≤ (H * t) * ht (u : 𝓞 K) := mul_le_mul_of_nonneg_right hroot (ht_nonneg _)
    _ = H * (t * ht (u : 𝓞 K)) := mul_assoc _ _ _
    _ ≤ H * (D * (H * R)) :=
      mul_le_mul_of_nonneg_left (hq.trans (mul_le_mul_of_nonneg_left hh hDp)) hHp
    _ = _ := by ring

/-- This version counts all associates in an archimedean annulus,
without any assumption on the ideal class group. -/
theorem card_spanI_fiber_le (K : Type) [Field K] [NumberField K] {A B : ℝ}
    (hA : 0 < A) :
    ∃ C : ℕ, ∀ (X : ℝ), 0 < X → ∀ (I : Ideal (𝓞 K)) (s : Finset (𝓞 K)),
      (∀ x ∈ s, spanI x = I ∧ ∀ v, A * X ≤ ‖emb x v‖ ∧ ‖emb x v‖ ≤ B * X) →
        s.card ≤ C := by
  let T := (finite_bounded_units K (B / A)).toFinset
  refine ⟨T.card, fun X hX I s hs => ?_⟩
  obtain h0 | ⟨y, hy⟩ := s.eq_empty_or_nonempty
  · simp [h0]
  refine Finset.card_le_card_of_surjOn (fun u : (𝓞 K)ˣ => y * (u : 𝓞 K)) ?_
  intro x hx
  have hspan : spanI y = spanI x := (hs y hy).1.trans (hs x hx).1.symm
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  refine ⟨u, ?_, hu⟩
  apply ((finite_bounded_units K (B / A)).mem_toFinset).mpr
  intro v
  have hb := ((hs x hx).2 v).2
  rw [← hu, emb_mul, Pi.mul_apply, norm_mul] at hb
  apply (le_div_iff₀ hA).mpr
  apply le_of_mul_le_mul_right _ hX
  rw [mul_assoc, mul_comm ‖emb _ v‖]
  exact (mul_le_mul_of_nonneg_right ((hs y hy).2 v).1 (norm_nonneg _)).trans hb

theorem card_box_fiber_le (K : Type) [Field K] [NumberField K] {c : ℤ}
    (hc : geoConst K < |(c : ℝ)|) :
    ∃ C : ℕ, ∀ X : ℕ, 0 < X → ∀ I : Ideal (𝓞 K),
      ((box K c X).filter (fun x => spanI x = I)).card ≤ C := by
  obtain ⟨C, hC⟩ := card_spanI_fiber_le K (B := |(c : ℝ)| + geoConst K) (sub_pos.mpr hc)
  refine ⟨C, fun X hX I => hC X (by positivity) I _ ?_⟩
  intro x hx
  obtain ⟨hx', he⟩ := Finset.mem_filter.mp hx
  exact ⟨he, norm_emb_box_bounds hx'⟩

end CMGold
end
end

section
-- Bundled module IdealMoments
open NumberField Finset
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]


theorem card_idealDivisors_mul_le (D E : Ideal (𝓞 K)) :
    (idealDivisors (D * E)).card ≤ (idealDivisors D).card * (idealDivisors E).card := by
  by_cases h : D * E = 0
  · rw [h,idealDivisors_zero,card_empty]; exact Nat.zero_le _
  obtain ⟨hd,he⟩ := mul_ne_zero_iff.mp h
  have hs : idealDivisors (D * E) ⊆
      ((idealDivisors D) ×ˢ (idealDivisors E)).image (fun p => p.1 * p.2) := by
    intro I hi
    obtain ⟨A,B,ha,hb,hab⟩ := exists_dvd_and_dvd_of_dvd_mul ((mem_idealDivisors h).mp hi)
    exact mem_image.mpr ⟨(A,B),mem_product.mpr
      ⟨(mem_idealDivisors hd).mpr ha,(mem_idealDivisors he).mpr hb⟩,hab.symm⟩
  exact (card_le_card hs).trans (card_image_le.trans (le_of_eq (card_product _ _)))

private theorem recip_natural_split {d X : ℕ} (hd : 1 ≤ d) (hl : d ≤ X) :
    (d : ℝ)⁻¹ = ((X:ℝ) + 1)⁻¹ +
      ∑ n ∈ Icc 1 X, if d ≤ n then (n:ℝ)⁻¹ - ((n:ℝ)+1)⁻¹ else 0 := by
  have he : (Icc 1 X).filter (fun n => d ≤ n) = Icc d X := by
    ext n
    simp only [mem_filter,mem_Icc]
    omega
  rw [← sum_filter,he]
  have h := sum_Icc_sub hl (fun n => -((n:ℝ)⁻¹))
  simp only [Nat.cast_add,Nat.cast_one,neg_sub_neg] at h
  rw [h]
  ring

private theorem recip_natural_step {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (n:ℝ)⁻¹ - ((n:ℝ)+1)⁻¹ ∧
    (n:ℝ) * ((n:ℝ)⁻¹ - ((n:ℝ)+1)⁻¹) ≤ (n:ℝ)⁻¹ := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  have hle : ((n:ℝ)+1)⁻¹ ≤ (n:ℝ)⁻¹ := by
    exact (inv_le_inv₀ (by positivity) h).mpr (by linarith)
  refine ⟨sub_nonneg.mpr hle,le_trans (le_of_eq ?_) hle⟩
  field_simp
  ring

theorem sum_idealBall_inv_le {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ X : ℕ, ((idealBall K X).card : ℝ) ≤ C * X) (X : ℕ) :
    (∑ I ∈ idealBall K X, (Ideal.absNorm I : ℝ)⁻¹) ≤ 2 * C * (1 + Real.log X) := by
  rw [sum_congr (s₂ := idealBall K X) rfl (fun I hI =>
    recip_natural_split (absNorm_pos (mem_idealBall.mp hI).1) (mem_idealBall.mp hI).2),
    sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
  have head_le : ((idealBall K X).card : ℝ) * ((X:ℝ)+1)⁻¹ ≤ C := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact (hb X).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
  have tail_le :
      (∑ n ∈ Icc 1 X, ∑ I ∈ idealBall K X,
          if Ideal.absNorm I ≤ n then (n:ℝ)⁻¹ - ((n:ℝ)+1)⁻¹ else 0)
        ≤ C * (1 + Real.log X) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log X) hC)
    rw [harmonic_eq_sum_Icc,Rat.cast_sum,mul_sum]
    refine sum_le_sum fun n hn => ?_
    have he : (idealBall K X).filter (fun I => Ideal.absNorm I ≤ n) = idealBall K n := by
      ext I
      simp only [mem_filter,mem_idealBall]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans (mem_Icc.mp hn).2⟩,h.2⟩⟩
    rw [← sum_filter,he,sum_const,nsmul_eq_mul,Rat.cast_inv,Rat.cast_natCast]
    obtain ⟨hp,hl⟩ := recip_natural_step (mem_Icc.mp hn).1
    refine (mul_le_mul_of_nonneg_right (hb n) hp).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hl hC
  refine (add_le_add head_le tail_le).trans ?_
  nlinarith [Real.log_natCast_nonneg X]

private def idealHarmonic (K : Type) [Field K] [NumberField K] (X : ℕ) : ℝ :=
  ∑ I ∈ idealBall K X, (Ideal.absNorm I : ℝ)⁻¹

private theorem idealHarmonic_nonneg (X : ℕ) : 0 ≤ idealHarmonic K X :=
  sum_nonneg fun _ _ => by positivity

private theorem idealHarmonic_mono {X Y : ℕ} (h : X ≤ Y) :
    idealHarmonic K X ≤ idealHarmonic K Y := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro I hi
  obtain ⟨hn,hl⟩ := mem_idealBall.mp hi
  exact mem_idealBall.mpr ⟨hn,hl.trans h⟩

private theorem sum_tau_le {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ X : ℕ, ((idealBall K X).card : ℝ) ≤ C * X) (X : ℕ) :
    (∑ I ∈ idealBall K X, ((idealDivisors I).card : ℝ)) ≤ C * X * idealHarmonic K X := by
  have he := sum_idealBall_divisors (K := K) X (fun _ _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  rw [he,idealHarmonic,mul_sum]
  refine sum_le_sum fun D _ => ?_
  refine (hb _).trans ?_
  rw [mul_assoc,← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left Nat.cast_div_le hC

private theorem sum_tau_inv_le (X : ℕ) :
    (∑ I ∈ idealBall K X, ((idealDivisors I).card : ℝ) * (Ideal.absNorm I : ℝ)⁻¹) ≤
    idealHarmonic K X ^ 2 := by
  have he := sum_idealBall_divisors (K := K) X
    (fun D E => (Ideal.absNorm (D * E) : ℝ)⁻¹)
  calc
    _ = ∑ I ∈ idealBall K X, ∑ D ∈ idealDivisors I, (Ideal.absNorm (D * idealDiv I D) : ℝ)⁻¹ := by
      refine sum_congr rfl fun I hi => ?_
      have hne := (mem_idealBall.mp hi).1
      rw [← nsmul_eq_mul,← sum_const]
      refine sum_congr rfl fun D hd => ?_
      rw [mul_idealDiv ((mem_idealDivisors hne).mp hd)]
    _ ≤ _ := by
      rw [he,sq]
      conv_rhs => lhs; unfold idealHarmonic
      rw [sum_mul]
      refine sum_le_sum fun D _ => ?_
      simp only [map_mul,Nat.cast_mul,mul_inv,← mul_sum]
      exact mul_le_mul_of_nonneg_left (idealHarmonic_mono (Nat.div_le_self _ _)) (by positivity)

private theorem sum_tau_sq_le {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ X : ℕ, ((idealBall K X).card : ℝ) ≤ C * X) (X : ℕ) :
    (∑ I ∈ idealBall K X, ((idealDivisors I).card : ℝ)^2) ≤
    C * X * idealHarmonic K X ^ 3 := by
  have hh := idealHarmonic_nonneg (K:=K) X
  calc
    _ ≤ ∑ I ∈ idealBall K X, ∑ D ∈ idealDivisors I,
        ((idealDivisors D).card:ℝ) * (idealDivisors (idealDiv I D)).card := by
      refine sum_le_sum fun I hi => ?_
      have hn := (mem_idealBall.mp hi).1
      rw [sq,← nsmul_eq_mul,← sum_const]
      refine sum_le_sum fun D hd => ?_
      have h := card_idealDivisors_mul_le D (idealDiv I D)
      rw [mul_idealDiv ((mem_idealDivisors hn).mp hd)] at h
      exact_mod_cast h
    _ ≤ (C * X * idealHarmonic K X) *
        (∑ D ∈ idealBall K X, ((idealDivisors D).card:ℝ) * (Ideal.absNorm D:ℝ)⁻¹) := by
      rw [sum_idealBall_divisors X (fun D E =>
        ((idealDivisors D).card : ℝ) * ((idealDivisors E).card:ℝ)),mul_sum]
      refine sum_le_sum fun D _ => ?_
      rw [← mul_sum]
      have hmon := idealHarmonic_mono (K:=K) (Nat.div_le_self X (Ideal.absNorm D))
      have hdiv : ((X / Ideal.absNorm D : ℕ):ℝ) ≤ (X:ℝ) * (Ideal.absNorm D:ℝ)⁻¹ := by
        rw [← div_eq_mul_inv]; exact Nat.cast_div_le
      refine (mul_le_mul_of_nonneg_left (sum_tau_le hC hb _) (by positivity)).trans ?_
      refine (mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_left hdiv hC) hmon (idealHarmonic_nonneg _) (by positivity))
        (by positivity)).trans ?_
      exact le_of_eq (by ring)
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (sum_tau_inv_le X) (by positivity)).trans ?_
      exact le_of_eq (by ring)

theorem sum_idealDivisors_card_sq_le (K : Type) [Field K] [NumberField K]
    [IsPrincipalIdealRing (𝓞 K)] :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ,
    (∑ I ∈ idealBall K X, ((idealDivisors I).card:ℝ)^2) ≤ C * X * (1+Real.log X)^3 := by
  obtain ⟨C,hC,hb⟩ := card_idealBall_le K
  have hc : 0 < C := by linarith
  refine ⟨C * (2 * C)^3, by positivity, fun X => ?_⟩
  refine (sum_tau_sq_le hc.le hb X).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (idealHarmonic_nonneg X)
    (sum_idealBall_inv_le hc.le hb X) 3) (by positivity)).trans ?_
  exact le_of_eq (by ring)

end CMGold
end
end

section
-- Bundled module Vaughan
/- Adapted from zc635, QGold5Vaughan (Apache-2.0). Modified for ideals in number fields. -/

open NumberField Finset
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

variable {I : Ideal (𝓞 K)}

def vaughanCoeffA (U : ℕ) (I : Ideal (𝓞 K)) : ℤ :=
  ∑ D ∈ (idealDivisors I).filter (fun D => Ideal.absNorm D ≤ U), idealMu D

def vaughanCoeffB (U V : ℕ) (I : Ideal (𝓞 K)) : ℝ :=
  ∑ D ∈ (idealDivisors I).filter
    (fun D => Ideal.absNorm D ≤ U ∧ Ideal.absNorm (idealDiv I D) ≤ V),
    (idealMu D : ℝ) * vm (idealDiv I D)

theorem abs_vaughanCoeffA_le (U : ℕ) (I : Ideal (𝓞 K)) :
    |(vaughanCoeffA U I : ℝ)| ≤ ((idealDivisors I).card : ℝ) := by
  rw [vaughanCoeffA,Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _D ∈ (idealDivisors I).filter (fun D => Ideal.absNorm D ≤ U), (1 : ℝ) :=
      sum_le_sum (fun D _ => by exact_mod_cast idealMu_abs_le_one D)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast card_filter_le _ _

theorem abs_vaughanCoeffB_le {U V : ℕ} (hI : I ≠ 0) :
    |vaughanCoeffB U V I| ≤ Real.log (Ideal.absNorm I : ℝ) := by
  unfold vaughanCoeffB
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ D ∈ (idealDivisors I).filter
          (fun D => Ideal.absNorm D ≤ U ∧ Ideal.absNorm (idealDiv I D) ≤ V),
          vm (idealDiv I D) := by
      refine sum_le_sum fun D _ => ?_
      rw [abs_mul,abs_of_nonneg (vm_nonneg _)]
      exact mul_le_of_le_one_left (vm_nonneg _) (by exact_mod_cast idealMu_abs_le_one D)
    _ ≤ ∑ D ∈ idealDivisors I, vm (idealDiv I D) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => vm_nonneg _)
    _ = _ := (sum_idealDivisors_swap hI (fun _ E => vm E)).trans (sum_idealDivisors_vm hI)

private theorem vaughan_small (U V : ℕ) (hI : I ≠ 0) :
    (∑ J ∈ (idealDivisors I).filter (fun J => Ideal.absNorm J ≤ U*V), vaughanCoeffB U V J) =
      ∑ D ∈ idealDivisors I, ∑ E ∈ idealDivisors (idealDiv I D),
        if Ideal.absNorm D ≤ U ∧ Ideal.absNorm E ≤ V then (idealMu D : ℝ) * vm E else 0 := by
  rw [sum_idealDivisors_pair hI (fun D E =>
    if Ideal.absNorm D ≤ U ∧ Ideal.absNorm E ≤ V then (idealMu D : ℝ) * vm E else 0)]
  simp only [← sum_filter]
  refine sum_subset (filter_subset _ _) ?_
  intro J hj hn
  have hj0 := ne_zero_of_dvd_ne_zero hI ((mem_idealDivisors hI).mp hj)
  refine sum_eq_zero fun D hd => ?_
  obtain ⟨hd,hdU,heV⟩ := mem_filter.mp hd
  have hdJ := (mem_idealDivisors hj0).mp hd
  have hu : Ideal.absNorm J ≤ U*V := by
    simpa only [← map_mul,mul_idealDiv hdJ] using Nat.mul_le_mul hdU heV
  exact False.elim (hn (mem_filter.mpr ⟨hj,hu⟩))

private theorem vaughan_trunc (U : ℕ) (hI : I ≠ 0) (hu : Ideal.absNorm I ≤ U) :
    vaughanCoeffA U I = if I = 1 then 1 else 0 := by
  rw [vaughanCoeffA,← sum_idealDivisors_idealMu hI]
  refine sum_subset (filter_subset _ _) ?_
  intro D hd hn
  exact False.elim (hn (mem_filter.mpr
    ⟨hd,(absNorm_le_of_dvd hI ((mem_idealDivisors hI).mp hd)).trans hu⟩))

private theorem vaughan_large {U V : ℕ} (hU : 1 ≤ U) (hI : I ≠ 0)
    (hV : V < Ideal.absNorm I) :
    (∑ D ∈ idealDivisors I, ∑ E ∈ idealDivisors (idealDiv I D),
      if Ideal.absNorm D ≤ U ∧ V < Ideal.absNorm E then (idealMu D : ℝ) * vm E else 0) =
    vm I + ∑ E ∈ (idealDivisors I).filter
      (fun E => V < Ideal.absNorm E ∧ U < Ideal.absNorm (idealDiv I E)),
      (vaughanCoeffA U (idealDiv I E) : ℝ) * vm E := by
  rw [sum_idealDivisors_pair_swap hI (fun D E =>
    if Ideal.absNorm D ≤ U ∧ V < Ideal.absNorm E then (idealMu D : ℝ) * vm E else 0)]
  have singleton : (∑ E ∈ idealDivisors I, if E = I then vm I else 0) = vm I := by
    rw [sum_ite_eq',ite_eq_left ((mem_idealDivisors hI).mpr (dvd_refl _))]
  conv_rhs => lhs; rw [← singleton]
  rw [sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun E he => ?_
  have hd := (mem_idealDivisors hI).mp he
  have hq := idealDiv_ne_zero hI hd
  by_cases hev : V < Ideal.absNorm E
  · simp only [hev,and_true,true_and,← sum_filter,← sum_mul,← Int.cast_sum]
    change (vaughanCoeffA U (idealDiv I E) : ℝ) * vm E = _
    by_cases hi : E = I
    · subst E
      have eq : idealDiv I I = 1 := mul_left_cancel₀ hI
        (by rw [mul_idealDiv (dvd_refl _), mul_one])
      have hle : Ideal.absNorm (idealDiv I I) ≤ U := by rw [eq,map_one]; exact hU
      rw [ite_eq_left rfl,ite_eq_right (not_lt.mpr hle),vaughan_trunc U hq hle,ite_eq_left eq,
        Int.cast_one,one_mul,add_zero]
    rw [ite_eq_right hi,zero_add]
    split
    · rfl
    · rename_i hn
      have hne : idealDiv I E ≠ 1 := by
        intro h
        exact hi (by simpa only [h,mul_one] using mul_idealDiv hd)
      rw [vaughan_trunc U hq (not_lt.mp hn),ite_eq_right hne,Int.cast_zero,zero_mul]
  · have hi : E ≠ I := fun h => hev (h.symm ▸ hV)
    simp only [hev,and_false,false_and,ite_false,ite_eq_right hi,sum_const_zero,add_zero]

private theorem vaughan_split (U V : ℕ) (hI : I ≠ 0) :
    (∑ D ∈ (idealDivisors I).filter (fun D => Ideal.absNorm D ≤ U),
      (idealMu D : ℝ) * Real.log (Ideal.absNorm (idealDiv I D) : ℝ)) =
    (∑ D ∈ idealDivisors I, ∑ E ∈ idealDivisors (idealDiv I D),
      if Ideal.absNorm D ≤ U ∧ Ideal.absNorm E ≤ V then (idealMu D : ℝ) * vm E else 0) +
    (∑ D ∈ idealDivisors I, ∑ E ∈ idealDivisors (idealDiv I D),
      if Ideal.absNorm D ≤ U ∧ V < Ideal.absNorm E then (idealMu D : ℝ) * vm E else 0) := by
  rw [sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun D hd => ?_
  rw [← sum_idealDivisors_vm (idealDiv_ne_zero hI ((mem_idealDivisors hI).mp hd)),
      mul_sum, ← sum_add_distrib]
  by_cases hu : Ideal.absNorm D ≤ U
  · rw [ite_eq_left hu]
    refine sum_congr rfl fun E _ => ?_
    rcases le_or_gt (Ideal.absNorm E) V with hv | hv
    · simp only [hu,hv,not_lt_of_ge hv,true_and,ite_true,ite_false,add_zero]
    · simp only [hu,hv,not_le_of_gt hv,true_and,ite_true,ite_false,zero_add]
  · simp only [hu,false_and,ite_false,add_zero,sum_const_zero]

theorem pointwise_vaughan_identity {U V : ℕ} (hU : 1 ≤ U) {x : Ideal (𝓞 K)} (hx : x ≠ 0)
    (hxV : V < Ideal.absNorm x) :
    vm x =
      (∑ d ∈ (idealDivisors x).filter (fun d => Ideal.absNorm d ≤ U),
        (idealMu d : ℝ) * Real.log (Ideal.absNorm (idealDiv x d) : ℝ)) -
      (∑ k ∈ (idealDivisors x).filter (fun k => Ideal.absNorm k ≤ U * V), vaughanCoeffB U V k) -
      (∑ m ∈ (idealDivisors x).filter
          (fun m => V < Ideal.absNorm m ∧ U < Ideal.absNorm (idealDiv x m)),
        (vaughanCoeffA U (idealDiv x m) : ℝ) * vm m) := by
  rw [vaughan_split U V hx, ← vaughan_small U V hx, vaughan_large hU hx hxV]
  abel

end CMGold
end
end

section
-- Bundled module MinorScale
open NumberField Filter
open scoped Classical
noncomputable section
namespace CMGold.Minor

variable {K : Type} [Field K] [NumberField K]

/-- Elementary bounds for the integer logarithmic cutoffs. -/
theorem log_ge (C : ℝ) : ∀ᶠ X : ℕ in atTop, C ≤ Real.log (X : ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)

theorem scale_le (A X : ℕ) : (scale A X : ℝ) ≤ Real.log (X : ℝ) ^ A :=
  Nat.floor_le (pow_nonneg (Real.log_natCast_nonneg X) _)

theorem scale_pos (A : ℕ) {X : ℕ} (h : 1 ≤ Real.log (X : ℝ)) : 1 ≤ scale A X :=
  Nat.le_floor (by simpa using one_le_pow₀ (n := A) h)

theorem scale_mono {A B X : ℕ} (h : 1 ≤ Real.log (X : ℝ)) (hab : A ≤ B) :
    scale A X ≤ scale B X :=
  Nat.floor_mono (pow_le_pow_right₀ h hab)

theorem major_mono {A B X : ℕ} {t : Fr K} (hab : A ≤ B) (ht : major A X t) :
    major B X t := by
  obtain ⟨r, hr, hrA, hw⟩ := ht
  exact ⟨r, hr, hrA.trans hab, hw.trans (div_le_div_of_nonneg_right
    (by exact_mod_cast hab) (Nat.cast_nonneg X))⟩

theorem scale_small (A : ℕ) : ∀ᶠ X : ℕ in atTop, scale A X < X := by
  have he := ((isLittleO_log_rpow_rpow_atTop (A : ℝ) (show (0 : ℝ) < 1 by norm_num)).bound
    (show (0 : ℝ) < 1 / 2 by norm_num))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he, eventually_gt_atTop 0] with X h hx
  have hX : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hx
  change ‖Real.log (X : ℝ) ^ (A : ℝ)‖ ≤ (1 / 2 : ℝ) * ‖(X : ℝ) ^ (1 : ℝ)‖ at h
  rw [Real.rpow_natCast, Real.rpow_one, Real.norm_of_nonneg hX.le,
    Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg X) _)] at h
  exact_mod_cast (lt_of_le_of_lt (scale_le A X) (by linarith : Real.log (X : ℝ) ^ A < (X : ℝ)))

theorem scale_large (A : ℕ) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, C * Real.log (X : ℝ) ^ A ≤ (scale (A + 1) X : ℝ) := by
  filter_upwards [log_ge (C + 1), log_ge 1] with X h h1
  have hp : 1 ≤ Real.log (X : ℝ) ^ A := one_le_pow₀ h1
  have hmul := mul_le_mul_of_nonneg_left h (zero_le_one.trans hp)
  have hf : Real.log (X : ℝ) ^ (A + 1) < (scale (A + 1) X : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  rw [pow_succ] at hf
  linarith

theorem scale_growth (A d : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ X : ℕ in atTop, C * (scale A X : ℝ) ^ d ≤ (scale (A * d + 1) X : ℝ) := by
  filter_upwards [scale_large (A * d) C] with X h
  rw [pow_mul] at h
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (scale_le A X) d) hC) h

/-- The estimate is uniform in the bounded integer argument, including zero. -/
theorem log_bound (d : ℕ) {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, (n : ℝ) ≤ C * (X : ℝ) ^ d →
      1 + Real.log (n : ℝ) ≤ Real.log (X : ℝ) ^ 2 := by
  filter_upwards [log_ge (1 + Real.log C + (d : ℝ)), log_ge 1, eventually_gt_atTop 0] with X h h1 hx
  intro n hn
  have hCpos := lt_of_lt_of_le zero_lt_one hC
  have hX : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hx
  by_cases h0 : n = 0
  · subst n
    simpa using one_le_pow₀ (n := 2) h1
  have hb := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0) hn
  rw [Real.log_mul hCpos.ne' (pow_pos hX _).ne', Real.log_pow] at hb
  have hlogC := Real.log_nonneg hC
  nlinarith only [hb, mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg X),
    mul_le_mul_of_nonneg_left h1 (add_nonneg zero_le_one hlogC)]

theorem dyadic_count (d : ℕ) {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, (n : ℝ) ≤ C * (X : ℝ) ^ d →
      (Nat.log 2 n : ℝ) + 1 ≤ Real.log (X : ℝ) ^ 3 := by
  filter_upwards [log_bound d hC, log_ge 2] with X h h2
  intro n hn
  have hlog : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    by_cases hn0 : n = 0
    · simp [hn0]
    have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hn0
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) hpow
  have hb : (Nat.log 2 n : ℝ) + 1 ≤ 2 * Real.log (X : ℝ) ^ 2 := by
    have ht : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith only [h n hn, hlog, mul_le_mul_of_nonneg_left ht
      (Nat.cast_nonneg (α := ℝ) (Nat.log 2 n))]
  rw [pow_succ, mul_comm (Real.log _ ^ 2)]
  exact hb.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))

theorem skip_nonneg (K : Type) [Field K] [NumberField K] (B X : ℕ) :
    0 ≤ skipBound K B X :=
  div_nonneg (by positivity) (pow_nonneg (Real.log_natCast_nonneg X) _)

theorem skip_mul (K : Type) [Field K] [NumberField K] (B k : ℕ)
    {X : ℕ} (hX : 0 < Real.log (X : ℝ)) :
    Real.log (X : ℝ) ^ k * skipBound K (B + k) X = skipBound K B X := by
  unfold skipBound
  rw [pow_add]
  field_simp

end CMGold.Minor
end
end

section
-- Bundled module PrimePowers
open NumberField Filter
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

/-- For a principal ideal the two notions of primality agree,
including the zero case. -/
theorem prime_spanI_iff {x : 𝓞 K} : Prime (spanI x) ↔ Prime x := by
  by_cases hx : x = 0
  · rw [spanI_eq_zero.mpr hx, hx]
    exact ⟨fun h => (h.ne_zero rfl).elim, fun h => (h.ne_zero rfl).elim⟩
  · exact (Ideal.prime_iff_isPrime (show spanI x ≠ 0 from mt spanI_eq_zero.mp hx)).trans
      (Ideal.span_singleton_prime hx)

theorem pwt_eq_wt_of_prime {x : 𝓞 K} (hx : Prime x) : pwt x = wt x := by
  rw [pwt, ite_eq_left hx, wt, vm_prime (prime_spanI_iff.mpr hx), absNorm_spanI]

theorem abs_pwt_sub_wt (x : 𝓞 K) : |pwt x - wt x| ≤ Real.log (nrm x : ℝ) := by
  by_cases hx : Prime x
  · rw [pwt_eq_wt_of_prime hx, sub_self, abs_zero]
    exact Real.log_natCast_nonneg _
  · rw [pwt, ite_eq_right hx, zero_sub, abs_neg, wt, abs_of_nonneg (vm_nonneg _)]
    exact (vm_le_log_absNorm _).trans_eq (by rw [absNorm_spanI])

/-- Every discrepancy between the two weights comes from a proper power.
The base ideal and the exponent have separate bounds. -/
theorem proper_power_of_pwt_ne_wt {x : 𝓞 K} (hx : pwt x ≠ wt x) {Y : ℕ}
    (hn : nrm x ≤ Y) :
    ∃ (P : Ideal (𝓞 K)) (k : ℕ), Prime P ∧ 2 ≤ k ∧
      P ∈ idealBall K Y.sqrt ∧ k ≤ Nat.log 2 Y ∧ P ^ k = spanI x := by
  have hp : ¬ Prime x := fun h => hx (pwt_eq_wt_of_prime h)
  have hpow : IsPrimePow (spanI x) := by
    by_contra h
    apply hx
    rw [pwt, ite_eq_right hp, wt, vm, dite_eq_right h]
  obtain ⟨P, k, hP, hk, he⟩ := hpow
  have hk2 : 2 ≤ k := by
    have hne : k ≠ 1 := by
      rintro rfl
      rw [pow_one] at he
      exact hp (prime_spanI_iff.mp (he ▸ hP))
    omega
  have hp2 := two_le_absNorm_of_prime hP
  have hpn : Ideal.absNorm P ^ k ≤ Y := by
    rw [← map_pow, he, absNorm_spanI]
    exact hn
  refine ⟨P, k, hP, hk2, mem_idealBall.mpr ⟨hP.ne_zero, ?_⟩, ?_, he⟩
  · rw [Nat.le_sqrt, ← sq]
    exact (Nat.pow_le_pow_right (absNorm_pos hP.ne_zero) hk2).trans hpn
  · exact Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hp2 k).trans hpn)

private theorem card_power_support_nat {c : ℤ} {X Y M : ℕ}
    (hf : ∀ I : Ideal (𝓞 K), ((box K c X).filter fun x => spanI x = I).card ≤ M)
    (hn : ∀ x ∈ box K c X, nrm x ≤ Y) :
    ((box K c X).filter fun x => pwt x ≠ wt x).card ≤
      ((idealBall K Y.sqrt).card * (Nat.log 2 Y + 1)) * M := by
  let s := (box K c X).filter fun x => pwt x ≠ wt x
  let T := ((idealBall K Y.sqrt) ×ˢ Finset.range (Nat.log 2 Y + 1)).image
    (fun p => p.1 ^ p.2)
  have hmap : Set.MapsTo spanI (s : Set (𝓞 K)) (T : Set (Ideal (𝓞 K))) := by
    intro x hx
    obtain ⟨hx', hd⟩ := Finset.mem_filter.mp hx
    obtain ⟨P, k, _, _, hP, hk, he⟩ := proper_power_of_pwt_ne_wt hd (hn x hx')
    exact Finset.mem_image.mpr ⟨(P, k), Finset.mem_product.mpr
      ⟨hP, Finset.mem_range.mpr (Nat.lt_succ_of_le hk)⟩, he⟩
  have hT : T.card ≤ (idealBall K Y.sqrt).card * (Nat.log 2 Y + 1) := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range]
  calc
    s.card = ∑ I ∈ T, (s.filter fun x => spanI x = I).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _ ∈ T, M := by
      refine Finset.sum_le_sum (fun I _ => le_trans (Finset.card_le_card ?_) (hf I))
      intro x hx
      obtain ⟨hx', he⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx').1, he⟩
    _ = T.card * M := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right M hT

variable [IsPrincipalIdealRing (𝓞 K)]

/-- A proper prime power in the box lies above an ideal of norm at most
the square root of the common norm bound. The only further losses come
from the exponent and the bounded number of associates. -/
theorem card_power_support {c : ℤ} (hc : geoConst K < |(c : ℝ)|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X Y : ℕ), 0 < X → (∀ x ∈ box K c X, nrm x ≤ Y) →
      (((box K c X).filter fun x => pwt x ≠ wt x).card : ℝ) ≤
        C * Real.sqrt (Y : ℝ) * ((Nat.log 2 Y : ℝ) + 1) := by
  obtain ⟨M, hM⟩ := card_box_fiber_le K hc
  obtain ⟨D, hD, hball⟩ := card_idealBall_le K
  refine ⟨D * M, by positivity, fun X Y hX hn => ?_⟩
  have hs : (Y.sqrt : ℝ) ≤ Real.sqrt (Y : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity), sq]
    exact_mod_cast Nat.sqrt_le Y
  have hb := (hball Y.sqrt).trans (mul_le_mul_of_nonneg_left hs (zero_le_one.trans hD))
  calc
    _ ≤ (((idealBall K Y.sqrt).card : ℝ) * ((Nat.log 2 Y : ℝ) + 1)) * (M : ℝ) := by
      exact_mod_cast card_power_support_nat (hM X hX) hn
    _ ≤ (D * Real.sqrt (Y : ℝ) * ((Nat.log 2 Y : ℝ) + 1)) * (M : ℝ) := by
      gcongr
    _ = _ := by ring

omit [IsPrincipalIdealRing (𝓞 K)] in
private theorem norm_sum_power_support (c : ℤ) (X : ℕ) (t : Fr K) {L : ℝ}
    (h : ∀ x ∈ box K c X, Real.log (nrm x : ℝ) ≤ L) :
    ‖pSum c X t - vSum c X t‖ ≤
      (((box K c X).filter fun x => pwt x ≠ wt x).card : ℝ) * L := by
  let f (x : 𝓞 K) := ((pwt x * bump c X x : ℝ) : ℂ) * wave t x -
    ((wt x * bump c X x : ℝ) : ℂ) * wave t x
  let s := (box K c X).filter fun x => pwt x ≠ wt x
  have he : pSum c X t - vSum c X t = ∑ x ∈ s, f x := by
    rw [pSum, vSum, expSum, expSum, ← Finset.sum_sub_distrib]
    apply Eq.symm
    apply Finset.sum_filter_of_ne
    intro x _ hx hxe
    exact hx (by simp [f, hxe])
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro x hx
  have hxx := (Finset.mem_filter.mp hx).1
  dsimp only [f]
  rw [← sub_mul, ← Complex.ofReal_sub, ← sub_mul, norm_mul, norm_wave, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (bump_nonneg _ _ _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (bump_le_one _ _ _)).trans
    ((abs_pwt_sub_wt x).trans (h x hxx))

omit [IsPrincipalIdealRing (𝓞 K)] in
private theorem root_log_absorption (K : Type) [Field K] [NumberField K] (B : ℕ) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, C * Real.sqrt ((X : ℝ) ^ deg K) * Real.log (X : ℝ) ^ 5 ≤
      skipBound K B X := by
  have hd : 0 < (deg K : ℝ) := by exact_mod_cast deg_pos K
  have h := ((isLittleO_log_rpow_rpow_atTop ((5 + B : ℕ) : ℝ)
    (show 0 < (deg K : ℝ) * (1 / 2) by positivity)).const_mul_left C).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, Minor.log_ge 1] with X hx hlog
  change ‖C * Real.log (X : ℝ) ^ ((5 + B : ℕ) : ℝ)‖ ≤
    1 * ‖(X : ℝ) ^ ((deg K : ℝ) * (1 / 2))‖ at hx
  rw [Real.rpow_natCast, Real.rpow_natCast_mul (by positivity), ← Real.sqrt_eq_rpow, one_mul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs] at hx
  have hL := zero_lt_one.trans_le hlog
  apply (le_div_iff₀ (pow_pos hL B)).mpr
  calc
    _ = Real.sqrt ((X : ℝ) ^ deg K) * (C * Real.log (X : ℝ) ^ (5 + B)) := by
      rw [pow_add]
      ring
    _ ≤ Real.sqrt ((X : ℝ) ^ deg K) * Real.sqrt ((X : ℝ) ^ deg K) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hx) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt (by positivity)

/-- Uniform replacement of the von Mangoldt sum by the prime sum in a
box separated from every coordinate hyperplane. -/
theorem prime_power_estimate {c : ℤ} (hc : geoConst K < |(c : ℝ)|) (B : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ t : Fr K,
      ‖pSum c X t - vSum c X t‖ ≤ skipBound K B X := by
  let H := (|(c : ℝ)| + geoConst K) ^ deg K
  have hH : 1 ≤ H :=
    one_le_pow₀ ((one_le_geoConst K).trans (le_add_of_nonneg_left (abs_nonneg _)))
  obtain ⟨C, hC, hs⟩ := card_power_support hc
  filter_upwards [eventually_gt_atTop 0, Minor.log_bound (deg K) hH,
    Minor.dyadic_count (deg K) hH, root_log_absorption K B (C * Real.sqrt H)]
    with X hX hlog hdyad hroot
  let Y := ⌊H * (X : ℝ) ^ deg K⌋₊
  have hY : (Y : ℝ) ≤ H * (X : ℝ) ^ deg K := Nat.floor_le (by positivity)
  have hn (x : 𝓞 K) (hx : x ∈ box K c X) : nrm x ≤ Y := by
    apply Nat.le_floor
    unfold H
    rw [← mul_pow]
    exact nrm_upper_of_emb_le
      (mul_nonneg (add_nonneg (abs_nonneg _) (geoConst_pos K).le) (Nat.cast_nonneg _))
      (fun v => (norm_emb_box_bounds hx v).2)
  have hL (x : 𝓞 K) (hx : x ∈ box K c X) :
      Real.log (nrm x : ℝ) ≤ Real.log (X : ℝ) ^ 2 :=
    (le_add_of_nonneg_left zero_le_one).trans (hlog _ ((Nat.cast_le.mpr (hn x hx)).trans hY))
  have hY' : Real.sqrt (Y : ℝ) ≤ Real.sqrt H * Real.sqrt ((X : ℝ) ^ deg K) := by
    rw [← Real.sqrt_mul (zero_le_one.trans hH)]
    exact Real.sqrt_le_sqrt hY
  intro t
  refine (norm_sum_power_support c X t hL).trans ?_
  calc
    _ ≤ C * Real.sqrt (Y : ℝ) * ((Nat.log 2 Y : ℝ) + 1) * Real.log (X : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (hs X Y hX hn) (sq_nonneg _)
    _ ≤ C * (Real.sqrt H * Real.sqrt ((X : ℝ) ^ deg K)) *
        Real.log (X : ℝ) ^ 3 * Real.log (X : ℝ) ^ 2 := by
      have hYlog := hdyad Y hY
      gcongr
    _ = C * Real.sqrt H * Real.sqrt ((X : ℝ) ^ deg K) * Real.log (X : ℝ) ^ 5 := by ring
    _ ≤ _ := hroot

end CMGold
end
end
