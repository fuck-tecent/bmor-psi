import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalDigitalFourier
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Markov Moment Machinery for Maynard (2019) Lemmas 10.2–10.4

Self-contained framework for certifying `L^t` moment bounds of the decimal digital Fourier
product `F10 a₀ k` (Maynard 2019, Section 10):
1. General positive sub-eigenvector Markov bound (`markov_sum_rpow_le`), uniform in the shift `β`.
2. Digit-reflection symmetry `a₀ ↔ 9 - a₀` and phase-reflection symmetry `θ ↔ 1 - θ`.
3. Second-order secant upper bound `max(g(a), g(b)) + 120 * (b - a)^2` on `(‖digitFactor10 a₀ θ‖ / 9)^2`.
4. Weighted AM-GM tangent upper bound `y^p ≤ (1 - p) y₀^p + p y₀^(p - 1) y` for `p ∈ (0, 1)`.
5. Structural binary-tree reflection helper `checkTree` for fast kernel `decide` verification.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators
open Finset

section Symmetry

/-- Phase-reflection symmetry: `‖digitFactor10 a₀ (-θ)‖ = ‖digitFactor10 a₀ θ‖`. -/
lemma norm_digitFactor10_neg (a₀ : ℕ) (θ : ℝ) :
    ‖digitFactor10 a₀ (-θ)‖ = ‖digitFactor10 a₀ θ‖ := by
  unfold digitFactor10
  have hconj : (∑ d ∈ allowedDigits10 a₀, e ((d : ℝ) * (-θ))) =
      starRingEnd ℂ (∑ d ∈ allowedDigits10 a₀, e ((d : ℝ) * θ)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold e
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [hconj, Complex.norm_conj]

/-- Phase-reflection symmetry: `‖digitFactor10 a₀ (1 - θ)‖ = ‖digitFactor10 a₀ θ‖`. -/
lemma norm_digitFactor10_one_sub (a₀ : ℕ) (θ : ℝ) :
    ‖digitFactor10 a₀ (1 - θ)‖ = ‖digitFactor10 a₀ θ‖ := by
  have hper : digitFactor10 a₀ (1 - θ) = digitFactor10 a₀ (-θ) := by
    unfold digitFactor10
    refine Finset.sum_congr rfl fun d _ => ?_
    have hmul : (d : ℝ) * (1 - θ) = (d : ℝ) * (-θ) + (d : ℤ) := by push_cast; ring
    rw [hmul, e_add_int]
  rw [hper, norm_digitFactor10_neg]

/-- Digit-reflection symmetry: for `a₀ < 10`, `‖digitFactor10 (9 - a₀) θ‖ = ‖digitFactor10 a₀ θ‖`. -/
lemma norm_digitFactor10_symm_digit {a₀ : ℕ} (ha₀ : a₀ < 10) (θ : ℝ) :
    ‖digitFactor10 (9 - a₀) θ‖ = ‖digitFactor10 a₀ θ‖ := by
  unfold digitFactor10
  have hbij : ∑ d ∈ allowedDigits10 (9 - a₀), e ((d : ℝ) * θ) =
      e (9 * θ) * ∑ d ∈ allowedDigits10 a₀, e ((d : ℝ) * (-θ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun d _ => 9 - d) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [allowedDigits10, Finset.mem_erase, Finset.mem_range] at hd ⊢
      omega
    · intro d₁ hd₁ d₂ hd₂ h
      simp only [allowedDigits10, Finset.mem_erase, Finset.mem_range] at hd₁ hd₂
      omega
    · intro b hb
      simp only [allowedDigits10, Finset.mem_erase, Finset.mem_range] at hb
      refine ⟨9 - b, ?_, by omega⟩
      simp only [allowedDigits10, Finset.mem_erase, Finset.mem_range]
      omega
    · intro d hd
      simp only [allowedDigits10, Finset.mem_erase, Finset.mem_range] at hd
      rw [← e_add]
      congr 1
      have hd9 : ((9 - d : ℕ) : ℝ) = 9 - (d : ℝ) := Nat.cast_sub (by omega)
      rw [hd9]
      ring
  rw [hbij, norm_mul, norm_e, one_mul]
  exact norm_digitFactor10_neg a₀ θ

/-- Digit-reflection symmetry for the full product `F10`. -/
lemma F10_symm_digit {a₀ : ℕ} (ha₀ : a₀ < 10) (k : ℕ) (θ : ℝ) :
    F10 (9 - a₀) k θ = F10 a₀ k θ := by
  rw [F10_eq_prod, F10_eq_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [norm_digitFactor10_symm_digit ha₀]

/-- Periodicity of `‖digitFactor10 a₀ ·‖` modulo `1`. -/
lemma norm_digitFactor10_add_int (a₀ : ℕ) (θ : ℝ) (m : ℤ) :
    ‖digitFactor10 a₀ (θ + m)‖ = ‖digitFactor10 a₀ θ‖ := by
  unfold digitFactor10
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  have hmul : (d : ℝ) * (θ + m) = (d : ℝ) * θ + ((d : ℤ) * m : ℤ) := by push_cast; ring
  rw [hmul, e_add_int]

end Symmetry

section MarkovSubEigenvector

/-- Recursive transfer operator `markovIter J W v k s` for depth `J ≥ 1` and `k` steps. -/
def markovIter (J : ℕ) (W v : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, s => v s
  | k + 1, s =>
    ∑ d₀ ∈ Finset.range 10,
      W (d₀ * 10 ^ J + s) * markovIter J W v k (d₀ * 10 ^ (J - 1) + s / 10)

/-- Sub-eigenvector upper bound: if `(M v)_s ≤ lam * v_s` for all `s < 10^J`, then
`markovIter J W v k s ≤ lam^k * v s` for all `k` and all `s < 10^J`. -/
lemma markovIter_le {J : ℕ} (hJ : 1 ≤ J) {W v : ℕ → ℝ} {lam : ℝ}
    (hW_nn : ∀ m : ℕ, m < 10 ^ (J + 1) → 0 ≤ W m)
    (hlam_nn : 0 ≤ lam)
    (hsub : ∀ s : ℕ, s < 10 ^ J →
      ∑ d₀ ∈ Finset.range 10, W (d₀ * 10 ^ J + s) * v (d₀ * 10 ^ (J - 1) + s / 10) ≤
        lam * v s) :
    ∀ k : ℕ, ∀ s : ℕ, s < 10 ^ J → markovIter J W v k s ≤ lam ^ k * v s := by
  intro k
  induction k with
  | zero =>
    intro s _
    simp [markovIter]
  | succ k ih =>
    intro s hs
    simp only [markovIter]
    have hpowJ : 10 * 10 ^ (J - 1) = 10 ^ J := by
      rw [← pow_succ', Nat.sub_add_cancel hJ]
    have hpowJ1 : 10 * 10 ^ J = 10 ^ (J + 1) := by rw [pow_succ']
    have hstep :
        ∑ d₀ ∈ Finset.range 10,
          W (d₀ * 10 ^ J + s) * markovIter J W v k (d₀ * 10 ^ (J - 1) + s / 10) ≤
        ∑ d₀ ∈ Finset.range 10,
          W (d₀ * 10 ^ J + s) * (lam ^ k * v (d₀ * 10 ^ (J - 1) + s / 10)) := by
      refine Finset.sum_le_sum fun d₀ hd₀ => ?_
      have hd₀_lt : d₀ < 10 := Finset.mem_range.mp hd₀
      have hm_lt : d₀ * 10 ^ J + s < 10 ^ (J + 1) := by
        have h1 : (d₀ + 1) * 10 ^ J ≤ 10 * 10 ^ J :=
          Nat.mul_le_mul_right _ (by omega)
        nlinarith
      have hs'_lt : d₀ * 10 ^ (J - 1) + s / 10 < 10 ^ J := by
        have hdiv : s / 10 < 10 ^ (J - 1) := by
          rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 10)]
          linarith
        have h1 : (d₀ + 1) * 10 ^ (J - 1) ≤ 10 * 10 ^ (J - 1) :=
          Nat.mul_le_mul_right _ (by omega)
        nlinarith
      exact mul_le_mul_of_nonneg_left (ih _ hs'_lt) (hW_nn _ hm_lt)
    calc ∑ d₀ ∈ Finset.range 10,
            W (d₀ * 10 ^ J + s) * markovIter J W v k (d₀ * 10 ^ (J - 1) + s / 10)
        ≤ ∑ d₀ ∈ Finset.range 10,
            W (d₀ * 10 ^ J + s) * (lam ^ k * v (d₀ * 10 ^ (J - 1) + s / 10)) := hstep
      _ = lam ^ k * ∑ d₀ ∈ Finset.range 10,
            W (d₀ * 10 ^ J + s) * v (d₀ * 10 ^ (J - 1) + s / 10) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d₀ _ => by ring
      _ ≤ lam ^ k * (lam * v s) :=
          mul_le_mul_of_nonneg_left (hsub s hs) (pow_nonneg hlam_nn k)
      _ = lam ^ (k + 1) * v s := by rw [pow_succ]; ring

/-- Lower bound linking `markovIter J W v k s` to the shifted `L^t` moment sum of `F10 a₀ k`. -/
lemma sum_F10_rpow_le_markovIter {a₀ J : ℕ} (hJ : 1 ≤ J) {W v : ℕ → ℝ} {v_min t : ℝ}
    (hv_min_nn : 0 ≤ v_min)
    (hv_ge : ∀ s : ℕ, s < 10 ^ J → v_min ≤ v s)
    (ht_nn : 0 ≤ t)
    (hW_bound : ∀ m : ℕ, m < 10 ^ (J + 1) → ∀ θ : ℝ,
      (m : ℝ) / ((10 ^ (J + 1) : ℕ) : ℝ) ≤ θ →
      θ ≤ ((m + 1 : ℕ) : ℝ) / ((10 ^ (J + 1) : ℕ) : ℝ) →
      (‖digitFactor10 a₀ θ‖ / 9) ^ t ≤ W m) :
    ∀ k : ℕ, ∀ s : ℕ, s < 10 ^ J → ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
      v_min * ∑ a ∈ Finset.range (10 ^ k),
        F10 a₀ k (((a : ℝ) + ((s : ℝ) + η) / ((10 ^ J : ℕ) : ℝ)) / ((10 ^ k : ℕ) : ℝ)) ^ t ≤
      markovIter J W v k s := by
  intro k
  induction k with
  | zero =>
    intro s hs η _ _
    simp [markovIter, F10_eq_prod]
    exact hv_ge s hs
  | succ k ih =>
    intro s hs η hη0 hη1
    simp only [markovIter]
    have hpowJ : 10 * 10 ^ (J - 1) = 10 ^ J := by
      rw [← pow_succ', Nat.sub_add_cancel hJ]
    have hpowJ1 : 10 * 10 ^ J = 10 ^ (J + 1) := by rw [pow_succ']
    -- Split `a' ∈ [0, 10^(k+1))` as `a' = 10 * a + d₀` with `d₀ < 10`, `a < 10^k`.
    have hsplit :
        ∑ a' ∈ Finset.range (10 ^ (k + 1)),
          F10 a₀ (k + 1) (((a' : ℝ) + ((s : ℝ) + η) / ((10 ^ J : ℕ) : ℝ)) / ((10 ^ (k + 1) : ℕ) : ℝ)) ^ t =
        ∑ d₀ ∈ Finset.range 10, ∑ a ∈ Finset.range (10 ^ k),
          F10 a₀ (k + 1) ((((10 * a + d₀ : ℕ) : ℝ) + ((s : ℝ) + η) / ((10 ^ J : ℕ) : ℝ)) / ((10 ^ (k + 1) : ℕ) : ℝ)) ^ t := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun a' _ => (a' % 10, a' / 10)) ?_ ?_ ?_ ?_
      · intro a' ha'
        have ha'_lt : a' < 10 ^ (k + 1) := Finset.mem_range.mp ha'
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a' (by norm_num)),
          Finset.mem_range.mpr ?_⟩
        rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 10)]
        simpa [pow_succ] using ha'_lt
      · intro a₁ _ a₂ _ h
        have h1 := Prod.mk.inj h
        omega
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hd₀, ha⟩
        have hd₀_lt : p.1 < 10 := Finset.mem_range.mp hd₀
        have ha_lt : p.2 < 10 ^ k := Finset.mem_range.mp ha
        refine ⟨10 * p.2 + p.1, Finset.mem_range.mpr ?_, ?_⟩
        · rw [pow_succ]; nlinarith
        · ext <;> dsimp <;> omega
      · intro a' _
        have heq : 10 * (a' / 10) + a' % 10 = a' := Nat.div_add_mod a' 10
        rw [heq]
    rw [hsplit, Finset.mul_sum]
    refine Finset.sum_le_sum fun d₀ hd₀ => ?_
    have hd₀_lt : d₀ < 10 := Finset.mem_range.mp hd₀
    let s' : ℕ := d₀ * 10 ^ (J - 1) + s / 10
    let η' : ℝ := (((s % 10 : ℕ) : ℝ) + η) / 10
    have hs'_lt : s' < 10 ^ J := by
      have hdiv : s / 10 < 10 ^ (J - 1) := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 10)]
        linarith
      have h1 : (d₀ + 1) * 10 ^ (J - 1) ≤ 10 * 10 ^ (J - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      dsimp [s']; nlinarith
    have hη'0 : 0 ≤ η' := by dsimp [η']; positivity
    have hη'1 : η' ≤ 1 := by
      have hmod : ((s % 10 : ℕ) : ℝ) ≤ 9 := by exact_mod_cast (show s % 10 ≤ 9 by omega)
      dsimp [η']; linarith
    have hm_lt : d₀ * 10 ^ J + s < 10 ^ (J + 1) := by
      have h1 : (d₀ + 1) * 10 ^ J ≤ 10 * 10 ^ J := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have hθ_eq : ∀ a : ℕ,
        ((((10 * a + d₀ : ℕ) : ℝ) + ((s : ℝ) + η) / ((10 ^ J : ℕ) : ℝ)) / ((10 ^ (k + 1) : ℕ) : ℝ)) =
        (((a : ℝ) + ((s' : ℝ) + η') / ((10 ^ J : ℕ) : ℝ)) / ((10 ^ k : ℕ) : ℝ)) := by
      intro a
      have hs_decomp : (s : ℝ) = 10 * ((s / 10 : ℕ) : ℝ) + ((s % 10 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod s 10).symm
      have hpowJ_R : (10 : ℝ) ^ J = 10 * (10 : ℝ) ^ (J - 1) := by
        exact_mod_cast hpowJ.symm
      dsimp [s', η']
      push_cast
      rw [pow_succ', hs_decomp, hpowJ_R]
      have h10J1_ne : (10 : ℝ) ^ (J - 1) ≠ 0 := by positivity
      have h10k_ne : (10 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [h10J1_ne, h10k_ne]
      ring
    have hfac_bound : ∀ a : ℕ,
        (‖digitFactor10 a₀ ((10 : ℝ) ^ k *
          (((a : ℝ) + ((s' : ℝ) + η') / ((10 ^ J : ℕ) : ℝ)) / ((10 ^ k : ℕ) : ℝ)))‖ / 9) ^ t ≤
        W (d₀ * 10 ^ J + s) := by
      intro a
      have h10k_ne : (10 : ℝ) ^ k ≠ 0 := by positivity
      have harg : (10 : ℝ) ^ k *
          (((a : ℝ) + ((s' : ℝ) + η') / ((10 ^ J : ℕ) : ℝ)) / ((10 ^ k : ℕ) : ℝ)) =
          (((d₀ * 10 ^ J + s : ℕ) : ℝ) + η) / ((10 ^ (J + 1) : ℕ) : ℝ) + ((a : ℤ) : ℝ) := by
        have hs_decomp : (s : ℝ) = 10 * ((s / 10 : ℕ) : ℝ) + ((s % 10 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.div_add_mod s 10).symm
        have hpowJ_R : (10 : ℝ) ^ J = 10 * (10 : ℝ) ^ (J - 1) := by
          exact_mod_cast hpowJ.symm
        have hpowJ1_R : (10 : ℝ) ^ (J + 1) = 10 * (10 : ℝ) ^ J := by rw [pow_succ']
        dsimp [s', η']
        push_cast
        rw [mul_div_cancel₀ _ h10k_ne, hs_decomp, hpowJ1_R, hpowJ_R]
        have h10J1_ne : (10 : ℝ) ^ (J - 1) ≠ 0 := by positivity
        field_simp [h10J1_ne]
        ring
      rw [harg, norm_digitFactor10_add_int]
      apply hW_bound (d₀ * 10 ^ J + s) hm_lt
      · apply div_le_div_of_nonneg_right _ (by positivity)
        linarith
      · apply div_le_div_of_nonneg_right _ (by positivity)
        push_cast; linarith
    have hinner :
        v_min * ∑ a ∈ Finset.range (10 ^ k),
          F10 a₀ (k + 1) ((((10 * a + d₀ : ℕ) : ℝ) + ((s : ℝ) + η) / ((10 ^ J : ℕ) : ℝ)) / ((10 ^ (k + 1) : ℕ) : ℝ)) ^ t ≤
        W (d₀ * 10 ^ J + s) *
          (v_min * ∑ a ∈ Finset.range (10 ^ k),
            F10 a₀ k (((a : ℝ) + ((s' : ℝ) + η') / ((10 ^ J : ℕ) : ℝ)) / ((10 ^ k : ℕ) : ℝ)) ^ t) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [hθ_eq a]
      have hFsucc :
          F10 a₀ (k + 1) (((a : ℝ) + ((s' : ℝ) + η') / ((10 ^ J : ℕ) : ℝ)) / ((10 ^ k : ℕ) : ℝ)) =
          F10 a₀ k (((a : ℝ) + ((s' : ℝ) + η') / ((10 ^ J : ℕ) : ℝ)) / ((10 ^ k : ℕ) : ℝ)) *
          (‖digitFactor10 a₀ ((10 : ℝ) ^ k *
            (((a : ℝ) + ((s' : ℝ) + η') / ((10 ^ J : ℕ) : ℝ)) / ((10 ^ k : ℕ) : ℝ)))‖ / 9) := by
        rw [F10_eq_prod, F10_eq_prod, Finset.prod_range_succ]
      rw [hFsucc, Real.mul_rpow (F10_nonneg a₀ k _) (by positivity)]
      have h1 : F10 a₀ k (((a : ℝ) + ((s' : ℝ) + η') / ((10 ^ J : ℕ) : ℝ)) / ((10 ^ k : ℕ) : ℝ)) ^ t *
            (‖digitFactor10 a₀ ((10 : ℝ) ^ k *
              (((a : ℝ) + ((s' : ℝ) + η') / ((10 ^ J : ℕ) : ℝ)) / ((10 ^ k : ℕ) : ℝ)))‖ / 9) ^ t ≤
          F10 a₀ k (((a : ℝ) + ((s' : ℝ) + η') / ((10 ^ J : ℕ) : ℝ)) / ((10 ^ k : ℕ) : ℝ)) ^ t *
            W (d₀ * 10 ^ J + s) :=
        mul_le_mul_of_nonneg_left (hfac_bound a) (Real.rpow_nonneg (F10_nonneg a₀ k _) _)
      have h2 := mul_le_mul_of_nonneg_left h1 hv_min_nn
      linarith
    have hW_nn : 0 ≤ W (d₀ * 10 ^ J + s) :=
      le_trans (Real.rpow_nonneg (by positivity) _)
        (hW_bound (d₀ * 10 ^ J + s) hm_lt (((d₀ * 10 ^ J + s : ℕ) : ℝ) / ((10 ^ (J + 1) : ℕ) : ℝ))
          le_rfl (div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)))
    exact le_trans hinner (mul_le_mul_of_nonneg_left (ih s' hs'_lt η' hη'0 hη'1) hW_nn)

/-- Shifting a 1-periodic function on an `N`-point uniform grid preserves the sum. -/
lemma sum_range_shift_periodic (f : ℝ → ℝ) (hf : ∀ x (n : ℤ), f (x + (n : ℝ)) = f x)
    (N : ℕ) (hN : 0 < N) (m : ℤ) (δ : ℝ) :
    ∑ a ∈ Finset.range N, f (((a : ℝ) + (m : ℝ) + δ) / (N : ℝ)) =
      ∑ a ∈ Finset.range N, f (((a : ℝ) + δ) / (N : ℝ)) := by
  have hN_posZ : (0 : ℤ) < (N : ℤ) := by omega
  have hN_neR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine Finset.sum_bij (fun a _ => Int.toNat (((a : ℤ) + m) % (N : ℤ))) ?_ ?_ ?_ ?_
  · intro a _
    have hnn : 0 ≤ ((a : ℤ) + m) % (N : ℤ) := Int.emod_nonneg _ hN_posZ.ne'
    have hlt : ((a : ℤ) + m) % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos _ hN_posZ
    exact Finset.mem_range.mpr (by omega)
  · intro a₁ ha₁ a₂ ha₂ h
    have ha₁_lt : a₁ < N := Finset.mem_range.mp ha₁
    have ha₂_lt : a₂ < N := Finset.mem_range.mp ha₂
    have hnn1 : 0 ≤ ((a₁ : ℤ) + m) % (N : ℤ) := Int.emod_nonneg _ hN_posZ.ne'
    have hnn2 : 0 ≤ ((a₂ : ℤ) + m) % (N : ℤ) := Int.emod_nonneg _ hN_posZ.ne'
    have hmod : ((a₁ : ℤ) + m) % (N : ℤ) = ((a₂ : ℤ) + m) % (N : ℤ) := by omega
    have hd1 := Int.emod_add_mul_ediv ((a₁ : ℤ) + m) (N : ℤ)
    have hd2 := Int.emod_add_mul_ediv ((a₂ : ℤ) + m) (N : ℤ)
    set q : ℤ := ((a₁ : ℤ) + m) / (N : ℤ) - ((a₂ : ℤ) + m) / (N : ℤ)
    have hq : (N : ℤ) * q = (a₁ : ℤ) - (a₂ : ℤ) := by dsimp [q]; linarith
    have hq0 : q = 0 := by
      by_contra hne
      have habs : 1 ≤ |q| := Int.one_le_abs hne
      have h1 : (N : ℤ) ≤ |(N : ℤ) * q| := by
        rw [abs_mul, abs_of_pos hN_posZ]; nlinarith
      have h2 : |(a₁ : ℤ) - (a₂ : ℤ)| < (N : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      rw [hq] at h1; linarith
    rw [hq0, mul_zero] at hq
    omega
  · intro b hb
    have hb_lt : b < N := Finset.mem_range.mp hb
    have hnn : 0 ≤ ((b : ℤ) - m) % (N : ℤ) := Int.emod_nonneg _ hN_posZ.ne'
    have hlt : ((b : ℤ) - m) % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos _ hN_posZ
    refine ⟨Int.toNat (((b : ℤ) - m) % (N : ℤ)), Finset.mem_range.mpr (by omega), ?_⟩
    have ha_int : ((Int.toNat (((b : ℤ) - m) % (N : ℤ)) : ℕ) : ℤ) = ((b : ℤ) - m) % (N : ℤ) :=
      Int.toNat_of_nonneg hnn
    have hmod : (((Int.toNat (((b : ℤ) - m) % (N : ℤ)) : ℕ) : ℤ) + m) % (N : ℤ) = (b : ℤ) := by
      rw [ha_int, Int.emod_add_emod, sub_add_cancel,
        Int.emod_eq_of_lt (Int.natCast_nonneg b) (Int.ofNat_lt.mpr hb_lt)]
    rw [hmod]; exact Int.toNat_natCast b
  · intro a _
    have hnn : 0 ≤ ((a : ℤ) + m) % (N : ℤ) := Int.emod_nonneg _ hN_posZ.ne'
    have hdiv : (a : ℤ) + m =
        (N : ℤ) * (((a : ℤ) + m) / (N : ℤ)) + ((a : ℤ) + m) % (N : ℤ) := by
      linarith [Int.emod_add_mul_ediv ((a : ℤ) + m) (N : ℤ)]
    have htoNat : ((Int.toNat (((a : ℤ) + m) % (N : ℤ)) : ℕ) : ℝ) =
        ((((a : ℤ) + m) % (N : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    have hdivR : (a : ℝ) + (m : ℝ) =
        (N : ℝ) * ((((a : ℤ) + m) / (N : ℤ) : ℤ) : ℝ) +
        ((((a : ℤ) + m) % (N : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hdiv
    have harg : ((a : ℝ) + (m : ℝ) + δ) / (N : ℝ) =
        (((Int.toNat (((a : ℤ) + m) % (N : ℤ)) : ℕ) : ℝ) + δ) / (N : ℝ) +
        ((((a : ℤ) + m) / (N : ℤ) : ℤ) : ℝ) := by
      rw [htoNat]
      field_simp [hN_neR]
      linarith
    rw [harg, hf]

/-- General Markov Moment Bound (Maynard Lemma 10.2, uniform in the phase shift `β ∈ ℝ`). -/
theorem markov_sum_rpow_le {a₀ J : ℕ} (hJ : 1 ≤ J) {W v : ℕ → ℝ} {v_min v_max lam t : ℝ}
    (hv_min_pos : 0 < v_min)
    (hv_ge : ∀ s : ℕ, s < 10 ^ J → v_min ≤ v s)
    (hv_le : ∀ s : ℕ, s < 10 ^ J → v s ≤ v_max)
    (hlam_nn : 0 ≤ lam)
    (ht_nn : 0 ≤ t)
    (hW_bound : ∀ m : ℕ, m < 10 ^ (J + 1) → ∀ θ : ℝ,
      (m : ℝ) / ((10 ^ (J + 1) : ℕ) : ℝ) ≤ θ →
      θ ≤ ((m + 1 : ℕ) : ℝ) / ((10 ^ (J + 1) : ℕ) : ℝ) →
      (‖digitFactor10 a₀ θ‖ / 9) ^ t ≤ W m)
    (hsub : ∀ s : ℕ, s < 10 ^ J →
      ∑ d₀ ∈ Finset.range 10, W (d₀ * 10 ^ J + s) * v (d₀ * 10 ^ (J - 1) + s / 10) ≤
        lam * v s)
    (k : ℕ) (β : ℝ) :
    ∑ a ∈ Finset.range (10 ^ k), F10 a₀ k (β + (a : ℝ) / ((10 ^ k : ℕ) : ℝ)) ^ t ≤
      (v_max / v_min) * lam ^ k := by
  let x : ℝ := ((10 ^ k : ℕ) : ℝ) * β
  obtain ⟨m, hm_eq⟩ : ∃ m : ℤ, m = ⌊x⌋ := ⟨⌊x⌋, rfl⟩
  let γ : ℝ := Int.fract x
  have hγ0 : 0 ≤ γ := Int.fract_nonneg x
  have hγ1 : γ < 1 := Int.fract_lt_one x
  let s : ℕ := ⌊((10 ^ J : ℕ) : ℝ) * γ⌋₊
  have hs_lt : s < 10 ^ J := by
    have hlt : ((10 ^ J : ℕ) : ℝ) * γ < ((10 ^ J : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((10 ^ J : ℕ) : ℝ) := by positivity
      nlinarith
    exact (Nat.floor_lt (by positivity)).mpr hlt
  let η : ℝ := ((10 ^ J : ℕ) : ℝ) * γ - (s : ℝ)
  have hη0 : 0 ≤ η := sub_nonneg.mpr (Nat.floor_le (by positivity))
  have hη1 : η ≤ 1 := by
    have hlt : ((10 ^ J : ℕ) : ℝ) * γ < (s : ℝ) + 1 := Nat.lt_floor_add_one _
    dsimp [η]; linarith
  have hshift :
      ∑ a ∈ Finset.range (10 ^ k), F10 a₀ k (β + (a : ℝ) / ((10 ^ k : ℕ) : ℝ)) ^ t =
      ∑ a ∈ Finset.range (10 ^ k),
        F10 a₀ k (((a : ℝ) + ((s : ℝ) + η) / ((10 ^ J : ℕ) : ℝ)) / ((10 ^ k : ℕ) : ℝ)) ^ t := by
    have h10k_ne : ((10 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
    have h10J_ne : ((10 ^ J : ℕ) : ℝ) ≠ 0 := by positivity
    have hx_eq : x = (m : ℝ) + γ := by rw [hm_eq]; exact (Int.floor_add_fract x).symm
    have hγ_eq : γ = ((s : ℝ) + η) / ((10 ^ J : ℕ) : ℝ) := by
      dsimp [η]; field_simp [h10J_ne]; ring
    have hrew : ∀ a : ℕ, β + (a : ℝ) / ((10 ^ k : ℕ) : ℝ) =
        ((a : ℝ) + (m : ℝ) + ((s : ℝ) + η) / ((10 ^ J : ℕ) : ℝ)) / ((10 ^ k : ℕ) : ℝ) := by
      intro a
      have hβ : β = ((m : ℝ) + ((s : ℝ) + η) / ((10 ^ J : ℕ) : ℝ)) / ((10 ^ k : ℕ) : ℝ) := by
        rw [← hγ_eq, ← hx_eq]; dsimp [x]; field_simp [h10k_ne]
      rw [hβ]; field_simp [h10k_ne]; ring
    simp_rw [hrew]
    exact sum_range_shift_periodic (fun θ => F10 a₀ k θ ^ t)
      (fun θ n => by rw [F10_periodic]) (10 ^ k) (by positivity) m
      (((s : ℝ) + η) / ((10 ^ J : ℕ) : ℝ))
  rw [hshift]
  have hW_nn : ∀ r : ℕ, r < 10 ^ (J + 1) → 0 ≤ W r := fun r hr =>
    le_trans (Real.rpow_nonneg (by positivity) _)
      (hW_bound r hr ((r : ℝ) / ((10 ^ (J + 1) : ℕ) : ℝ))
        le_rfl (div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)))
  have hlo := sum_F10_rpow_le_markovIter hJ hv_min_pos.le hv_ge ht_nn hW_bound k s hs_lt η hη0 hη1
  have hhi := markovIter_le hJ hW_nn hlam_nn hsub k s hs_lt
  have hcomb : v_min * ∑ a ∈ Finset.range (10 ^ k),
      F10 a₀ k (((a : ℝ) + ((s : ℝ) + η) / ((10 ^ J : ℕ) : ℝ)) / ((10 ^ k : ℕ) : ℝ)) ^ t ≤
      lam ^ k * v_max :=
    le_trans (le_trans hlo hhi) (mul_le_mul_of_nonneg_left (hv_le s hs_lt) (pow_nonneg hlam_nn k))
  rw [show (v_max / v_min) * lam ^ k = (lam ^ k * v_max) / v_min by ring]
  exact (le_div_iff₀ hv_min_pos).mpr (by linarith)

end MarkovSubEigenvector

section SecantAndTangentBounds

/-- Second-order secant bound: if `g` is twice differentiable on `[a, b]` with `g''(x) ≥ -M₂`,
then for all `x ∈ [a, b]`, `g(x) ≤ max (g a) (g b) + (M₂ / 8) * (b - a)^2`. -/
lemma secant_bound_of_deriv2_ge {g g' g'' : ℝ → ℝ} {a b M₂ : ℝ} (hab : a ≤ b)
    (hM₂ : 0 ≤ M₂)
    (hg' : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hg'' : ∀ x ∈ Set.Icc a b, HasDerivAt g' (g'' x) x)
    (hbound : ∀ x ∈ Set.Icc a b, -M₂ ≤ g'' x) :
    ∀ x ∈ Set.Icc a b, g x ≤ max (g a) (g b) + (M₂ / 8) * (b - a) ^ 2 := by
  intro x hx
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hxa : x = a := le_antisymm hx.2 hx.1
    subst hxa
    have : g x ≤ max (g x) (g x) := le_max_left _ _
    linarith [sq_nonneg (x - x)]
  let slope : ℝ := (g b - g a) / (b - a)
  let h : ℝ → ℝ := fun t =>
    g t - (g a + slope * (t - a)) - (M₂ / 2) * (t - a) * (b - t)
  let h' : ℝ → ℝ := fun t =>
    g' t - slope - (M₂ / 2) * ((b - t) - (t - a))
  have hh' : ∀ t ∈ Set.Icc a b, HasDerivAt h (h' t) t := by
    intro t ht
    have h1 := hg' t ht
    have h2 : HasDerivAt (fun u => g a + slope * (u - a)) slope t := by
      have := ((hasDerivAt_id t).sub_const a).const_mul slope
      exact ((hasDerivAt_const t (g a)).add this).congr_deriv (by ring)
    have h3 : HasDerivAt (fun u => (M₂ / 2) * (u - a) * (b - u))
        ((M₂ / 2) * ((b - t) - (t - a))) t := by
      have ha_d : HasDerivAt (fun u => (M₂ / 2) * (u - a)) (M₂ / 2) t :=
        (((hasDerivAt_id t).sub_const a).const_mul (M₂ / 2)).congr_deriv (by ring)
      have hb_d : HasDerivAt (fun u => b - u) (-1) t :=
        ((hasDerivAt_const t b).sub (hasDerivAt_id t)).congr_deriv (by ring)
      exact (ha_d.mul hb_d).congr_deriv (by ring)
    exact (h1.sub h2).sub h3
  have hh'' : ∀ t ∈ Set.Icc a b, HasDerivAt h' (g'' t + M₂) t := by
    intro t ht
    have h1 := hg'' t ht
    have h2 : HasDerivAt (fun _ => slope) 0 t := hasDerivAt_const t slope
    have h3 : HasDerivAt (fun u => (M₂ / 2) * ((b - u) - (u - a))) (-M₂) t := by
      have hd : HasDerivAt (fun u => (b - u) - (u - a)) (-2) t := by
        have hb_d : HasDerivAt (fun u => b - u) (-1) t :=
          ((hasDerivAt_const t b).sub (hasDerivAt_id t)).congr_deriv (by ring)
        have ha_d : HasDerivAt (fun u => u - a) 1 t := (hasDerivAt_id t).sub_const a
        exact (hb_d.sub ha_d).congr_deriv (by ring)
      exact (hd.const_mul (M₂ / 2)).congr_deriv (by ring)
    exact ((h1.sub h2).sub h3).congr_deriv (by ring)
  have hmono : MonotoneOn h' (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun t ht => (hh'' t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hh'' t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Icc a b := interior_subset ht
      rw [(hh'' t ht').deriv]
      linarith [hbound t ht']
  have hha : h a = 0 := by dsimp [h]; ring
  have hhb : h b = 0 := by
    dsimp [h, slope]
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    field_simp [hba]
    ring
  have hhx : h x ≤ 0 := by
    by_contra hpos
    push_neg at hpos
    have hax : a < x := lt_of_le_of_ne hx.1 (fun heq => by subst heq; linarith)
    have hxb : x < b := lt_of_le_of_ne hx.2 (fun heq => by subst heq; linarith)
    have hcont : ContinuousOn h (Set.Icc a b) :=
      fun t ht => (hh' t ht).continuousAt.continuousWithinAt
    obtain ⟨c₁, hc₁, hc₁_eq⟩ := exists_hasDerivAt_eq_slope h h' hax
      (hcont.mono (Set.Icc_subset_Icc_right hx.2))
      (fun t ht => hh' t ⟨ht.1.le, le_trans ht.2.le hx.2⟩)
    obtain ⟨c₂, hc₂, hc₂_eq⟩ := exists_hasDerivAt_eq_slope h h' hxb
      (hcont.mono (Set.Icc_subset_Icc_left hx.1))
      (fun t ht => hh' t ⟨le_trans hx.1 ht.1.le, ht.2.le⟩)
    have hc₁_pos : 0 < h' c₁ := by
      rw [hc₁_eq, hha, sub_zero]
      exact div_pos hpos (sub_pos.mpr hax)
    have hc₂_neg : h' c₂ < 0 := by
      rw [hc₂_eq, hhb, zero_sub]
      exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hxb)
    have hle : h' c₁ ≤ h' c₂ :=
      hmono ⟨hc₁.1.le, le_trans hc₁.2.le hx.2⟩ ⟨le_trans hx.1 hc₂.1.le, hc₂.2.le⟩
        (le_trans hc₁.2.le hc₂.1.le)
    linarith
  have hL : g a + slope * (x - a) ≤ max (g a) (g b) := by
    have hba_pos : 0 < b - a := sub_pos.mpr hlt
    have heq : g a + slope * (x - a) =
        ((b - x) / (b - a)) * g a + ((x - a) / (b - a)) * g b := by
      dsimp [slope]; field_simp [hba_pos.ne']; ring
    rw [heq]
    have h1 : ((b - x) / (b - a)) * g a ≤ ((b - x) / (b - a)) * max (g a) (g b) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (div_nonneg (sub_nonneg.mpr hx.2) hba_pos.le)
    have h2 : ((x - a) / (b - a)) * g b ≤ ((x - a) / (b - a)) * max (g a) (g b) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg (sub_nonneg.mpr hx.1) hba_pos.le)
    have hsum : ((b - x) / (b - a)) * max (g a) (g b) + ((x - a) / (b - a)) * max (g a) (g b) =
        max (g a) (g b) := by field_simp [hba_pos.ne']; ring
    linarith
  have hquad : (x - a) * (b - x) ≤ (b - a) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((x - a) - (b - x))]
  have hMquad : (M₂ / 2) * (x - a) * (b - x) ≤ (M₂ / 8) * (b - a) ^ 2 := by
    nlinarith
  dsimp [h] at hhx
  linarith

/-- Explicit cosine double-sum formula for `(‖digitFactor10 a₀ θ‖ / 9) ^ 2`. -/
lemma sq_norm_digitFactor10_div9_eq_cos_sum (a₀ : ℕ) (θ : ℝ) :
    (‖digitFactor10 a₀ θ‖ / 9) ^ 2 =
      (1 / 81 : ℝ) * ∑ n ∈ allowedDigits10 a₀, ∑ m ∈ allowedDigits10 a₀,
        Real.cos (2 * Real.pi * ((n : ℝ) - (m : ℝ)) * θ) := by
  unfold digitFactor10
  rw [div_pow, show (9 : ℝ) ^ 2 = 81 by norm_num, div_eq_mul_inv, mul_comm, ← one_div]
  congr 1
  rw [← Complex.normSq_eq_norm_sq]
  have hre : ((starRingEnd ℂ (∑ n ∈ allowedDigits10 a₀, e ((n : ℝ) * θ))) *
      (∑ n ∈ allowedDigits10 a₀, e ((n : ℝ) * θ))).re =
      ∑ n ∈ allowedDigits10 a₀, ∑ m ∈ allowedDigits10 a₀,
        Real.cos (2 * Real.pi * ((n : ℝ) - (m : ℝ)) * θ) := by
    rw [map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hconj : starRingEnd ℂ (e ((m : ℝ) * θ)) = e (-((m : ℝ) * θ)) := by
      unfold e
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    rw [hconj, ← e_add]
    have harg : -((m : ℝ) * θ) + (n : ℝ) * θ = ((n : ℝ) - (m : ℝ)) * θ := by ring
    rw [harg]
    unfold e
    rw [show (2 : ℂ) * Real.pi * Complex.I * (((n : ℝ) - (m : ℝ)) * θ : ℝ) =
        ((2 * Real.pi * ((n : ℝ) - (m : ℝ)) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
    rw [show 2 * Real.pi * ((n : ℝ) - (m : ℝ)) * θ = -(2 * Real.pi * ((m : ℝ) - (n : ℝ)) * θ) by ring,
      Real.cos_neg]
  have hreal : (((starRingEnd ℂ (∑ n ∈ allowedDigits10 a₀, e ((n : ℝ) * θ))) *
      (∑ n ∈ allowedDigits10 a₀, e ((n : ℝ) * θ))) : ℂ) =
      ((Complex.normSq (∑ n ∈ allowedDigits10 a₀, e ((n : ℝ) * θ)) : ℝ) : ℂ) :=
    (Complex.normSq_eq_conj_mul_self).symm
  have hre_eq := congrArg Complex.re hreal
  simp only [Complex.ofReal_re] at hre_eq
  rw [← hre_eq, hre]

/-- Uniform secant bound for `(‖digitFactor10 a₀ θ‖ / 9) ^ 2` on any interval `[a, b]`:
`(‖digitFactor10 a₀ θ‖ / 9) ^ 2 ≤ max ((‖digitFactor10 a₀ a‖ / 9) ^ 2) ((‖digitFactor10 a₀ b‖ / 9) ^ 2) + 120 * (b - a)^2`. -/
lemma sq_norm_digitFactor10_le_secant (a₀ : ℕ) {a b θ : ℝ} (ha : a ≤ θ) (hb : θ ≤ b) :
    (‖digitFactor10 a₀ θ‖ / 9) ^ 2 ≤
      max ((‖digitFactor10 a₀ a‖ / 9) ^ 2) ((‖digitFactor10 a₀ b‖ / 9) ^ 2) + 120 * (b - a) ^ 2 := by
  let g : ℝ → ℝ := fun x =>
    (1 / 81 : ℝ) * ∑ n ∈ allowedDigits10 a₀, ∑ m ∈ allowedDigits10 a₀,
      Real.cos (2 * Real.pi * ((n : ℝ) - (m : ℝ)) * x)
  let g' : ℝ → ℝ := fun x =>
    (1 / 81 : ℝ) * ∑ n ∈ allowedDigits10 a₀, ∑ m ∈ allowedDigits10 a₀,
      (-(2 * Real.pi * ((n : ℝ) - (m : ℝ))) * Real.sin (2 * Real.pi * ((n : ℝ) - (m : ℝ)) * x))
  let g'' : ℝ → ℝ := fun x =>
    (1 / 81 : ℝ) * ∑ n ∈ allowedDigits10 a₀, ∑ m ∈ allowedDigits10 a₀,
      (-((2 * Real.pi * ((n : ℝ) - (m : ℝ))) ^ 2) * Real.cos (2 * Real.pi * ((n : ℝ) - (m : ℝ)) * x))
  have hg_eq : ∀ x, (‖digitFactor10 a₀ x‖ / 9) ^ 2 = g x := sq_norm_digitFactor10_div9_eq_cos_sum a₀
  rw [hg_eq θ, hg_eq a, hg_eq b]
  have hsec := secant_bound_of_deriv2_ge (g := g) (g' := g') (g'' := g'')
    (a := a) (b := b) (M₂ := 960) (le_trans ha hb) (by norm_num)
    (fun x _ => by
      dsimp [g, g']
      apply HasDerivAt.const_mul
      apply HasDerivAt.fun_sum
      intro n _
      apply HasDerivAt.fun_sum
      intro m _
      have hlin : HasDerivAt (fun u => 2 * Real.pi * ((n : ℝ) - (m : ℝ)) * u)
          (2 * Real.pi * ((n : ℝ) - (m : ℝ))) x :=
        ((hasDerivAt_id x).const_mul (2 * Real.pi * ((n : ℝ) - (m : ℝ)))).congr_deriv (by ring)
      exact ((Real.hasDerivAt_cos _).comp x hlin).congr_deriv (by ring))
    (fun x _ => by
      dsimp [g', g'']
      apply HasDerivAt.const_mul
      apply HasDerivAt.fun_sum
      intro n _
      apply HasDerivAt.fun_sum
      intro m _
      have hlin : HasDerivAt (fun u => 2 * Real.pi * ((n : ℝ) - (m : ℝ)) * u)
          (2 * Real.pi * ((n : ℝ) - (m : ℝ))) x :=
        ((hasDerivAt_id x).const_mul (2 * Real.pi * ((n : ℝ) - (m : ℝ)))).congr_deriv (by ring)
      have hsin : HasDerivAt (fun u => Real.sin (2 * Real.pi * ((n : ℝ) - (m : ℝ)) * u))
          (Real.cos (2 * Real.pi * ((n : ℝ) - (m : ℝ)) * x) * (2 * Real.pi * ((n : ℝ) - (m : ℝ)))) x :=
        (Real.hasDerivAt_sin _).comp x hlin
      exact (hsin.const_mul (-(2 * Real.pi * ((n : ℝ) - (m : ℝ))))).congr_deriv (by ring))
    (fun x _ => by
      dsimp [g'']
      have habs : |∑ n ∈ allowedDigits10 a₀, ∑ m ∈ allowedDigits10 a₀,
          (-((2 * Real.pi * ((n : ℝ) - (m : ℝ))) ^ 2) *
            Real.cos (2 * Real.pi * ((n : ℝ) - (m : ℝ)) * x))| ≤ 81 * 960 := by
        have htri : |∑ n ∈ allowedDigits10 a₀, ∑ m ∈ allowedDigits10 a₀,
            (-((2 * Real.pi * ((n : ℝ) - (m : ℝ))) ^ 2) *
              Real.cos (2 * Real.pi * ((n : ℝ) - (m : ℝ)) * x))| ≤
            ∑ n ∈ Finset.range 10, ∑ m ∈ Finset.range 10,
              (2 * Real.pi) ^ 2 * ((n : ℝ) - (m : ℝ)) ^ 2 := by
          calc |∑ n ∈ allowedDigits10 a₀, ∑ m ∈ allowedDigits10 a₀,
                  (-((2 * Real.pi * ((n : ℝ) - (m : ℝ))) ^ 2) *
                    Real.cos (2 * Real.pi * ((n : ℝ) - (m : ℝ)) * x))|
              ≤ ∑ n ∈ allowedDigits10 a₀, |∑ m ∈ allowedDigits10 a₀,
                  (-((2 * Real.pi * ((n : ℝ) - (m : ℝ))) ^ 2) *
                    Real.cos (2 * Real.pi * ((n : ℝ) - (m : ℝ)) * x))| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ n ∈ allowedDigits10 a₀, ∑ m ∈ allowedDigits10 a₀,
                  |-((2 * Real.pi * ((n : ℝ) - (m : ℝ))) ^ 2) *
                    Real.cos (2 * Real.pi * ((n : ℝ) - (m : ℝ)) * x)| :=
                Finset.sum_le_sum fun n _ => Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ n ∈ allowedDigits10 a₀, ∑ m ∈ allowedDigits10 a₀,
                  (2 * Real.pi) ^ 2 * ((n : ℝ) - (m : ℝ)) ^ 2 := by
                refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun m _ => ?_
                rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
                have hcos : |Real.cos (2 * Real.pi * ((n : ℝ) - (m : ℝ)) * x)| ≤ 1 :=
                  Real.abs_cos_le_one _
                have hsq : (2 * Real.pi * ((n : ℝ) - (m : ℝ))) ^ 2 =
                    (2 * Real.pi) ^ 2 * ((n : ℝ) - (m : ℝ)) ^ 2 := by ring
                rw [hsq]
                nlinarith [sq_nonneg (2 * Real.pi), sq_nonneg ((n : ℝ) - (m : ℝ))]
            _ ≤ ∑ n ∈ Finset.range 10, ∑ m ∈ Finset.range 10,
                  (2 * Real.pi) ^ 2 * ((n : ℝ) - (m : ℝ)) ^ 2 := by
                have hsub : allowedDigits10 a₀ ⊆ Finset.range 10 := Finset.erase_subset _ _
                refine le_trans (Finset.sum_le_sum fun n _ =>
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) ?_
                exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
                  Finset.sum_nonneg fun _ _ => by positivity
        have hsum_sq : (∑ n ∈ Finset.range 10, ∑ m ∈ Finset.range 10,
            ((n : ℝ) - (m : ℝ)) ^ 2) = 1650 := by
          norm_num [Finset.sum_range_succ]
        have hfac : ∑ n ∈ Finset.range 10, ∑ m ∈ Finset.range 10,
            (2 * Real.pi) ^ 2 * ((n : ℝ) - (m : ℝ)) ^ 2 = (2 * Real.pi) ^ 2 * 1650 := by
          rw [← hsum_sq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum]
        have hpi : (2 * Real.pi) ^ 2 ≤ 40 := by
          have h1 : Real.pi < 3.15 := Real.pi_lt_d2
          have h2 : 0 < Real.pi := Real.pi_pos
          nlinarith
        linarith [htri, hfac, hpi]
      have hlo := (abs_le.mp habs).1
      linarith)
    θ ⟨ha, hb⟩
  linarith [show (960 / 8 : ℝ) = 120 by norm_num]

/-- Concavity tangent upper bound for `y^p` (`0 < p < 1`):
`y^p ≤ (1 - p) * y₀^p + p * y₀^(p - 1) * y` for all `y₀ > 0`, `y ≥ 0`. -/
lemma rpow_le_tangent {p y₀ y : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hy₀ : 0 < y₀) (hy : 0 ≤ y) :
    y ^ p ≤ (1 - p) * y₀ ^ p + p * y₀ ^ (p - 1) * y := by
  have h1p : 0 ≤ 1 - p := by linarith
  have hsum : p + (1 - p) = 1 := by ring
  have hgm := Real.geom_mean_le_arith_mean2_weighted hp0.le h1p
    (p₁ := y₀ ^ (p - 1) * y) (p₂ := y₀ ^ p) (by positivity) (by positivity) hsum
  have hlhs : (y₀ ^ (p - 1) * y) ^ p * (y₀ ^ p) ^ (1 - p) = y ^ p := by
    rw [Real.mul_rpow (by positivity) hy, ← Real.rpow_mul hy₀.le, ← Real.rpow_mul hy₀.le]
    have hmul : y₀ ^ ((p - 1) * p) * y ^ p * y₀ ^ (p * (1 - p)) =
        (y₀ ^ ((p - 1) * p) * y₀ ^ (p * (1 - p))) * y ^ p := by ring
    rw [hmul, ← Real.rpow_add hy₀, show (p - 1) * p + p * (1 - p) = 0 by ring,
      Real.rpow_zero, one_mul]
  linarith

end SecantAndTangentBounds

section TreeCheck

/-- Structural binary tree checker on `[lo, lo + 2^d)`. -/
def checkTree (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => checkTree f d lo && checkTree f d (lo + 2 ^ d)

/-- Soundness of `checkTree`: if `checkTree f d lo = true`, then `f s = true` for all
`s ∈ [lo, lo + 2^d)`. -/
lemma checkTree_sound (f : ℕ → Bool) :
    ∀ d lo : ℕ, checkTree f d lo = true → ∀ s : ℕ, lo ≤ s → s < lo + 2 ^ d → f s = true := by
  intro d
  induction d with
  | zero =>
    intro lo h s hlo hhi
    have hs : s = lo := by omega
    subst hs
    simpa [checkTree] using h
  | succ d ih =>
    intro lo h s hlo hhi
    simp only [checkTree, Bool.and_eq_true] at h
    by_cases hlt : s < lo + 2 ^ d
    · exact ih lo h.1 s hlo hlt
    · exact ih (lo + 2 ^ d) h.2 s (by omega) (by rw [pow_succ] at hhi; omega)

end TreeCheck

end Maynard2019PrimesMissingDecimalDigit
