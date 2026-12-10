import Mathlib
import Main
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorComparison
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.KcTargetThm12Asymptotic.EdgeSieve

/-! Local auxiliary Type I, prime AP, and edge-bound lemmas. -/

namespace KcRadWAsym.Loc

open Finset Filter KcSieveInterior
open scoped BigOperators Classical

noncomputable section

/-! ### Type I reindexing core (from `InteriorReindex`) -/

private theorem reindex_inv (N a h g : ℕ) (hh : 0 < h) (hle : h * g ≤ N) (hd : a ∣ N - h * g) :
    (N - a * ((N - h * g) / a)) / h = g := by
  rw [Nat.mul_div_cancel' hd, Nat.sub_sub_self hle]
  exact Nat.mul_div_cancel_left g hh

private theorem reindex_mem_fwd (N u v a h g : ℕ) (hv : v < N) (ha : 0 < a)
    (hug : u ≤ h * g) (hgv : h * g ≤ v) (hd : a ∣ N - h * g) :
    ((N - v + (a - 1)) / a ≤ (N - h * g) / a ∧ (N - h * g) / a ≤ (N - u) / a) ∧
      h ∣ N - a * ((N - h * g) / a) := by
  obtain ⟨n, hn⟩ := hd
  have hq : (N - h * g) / a = n := by rw [hn]; exact Nat.mul_div_cancel_left n ha
  have hback : N - a * n = h * g := by omega
  rw [hq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Nat.div_le_iff_le_mul_add_pred ha]; omega
  · rw [Nat.le_div_iff_mul_le ha, Nat.mul_comm n a]; omega
  · rw [hback]; exact Nat.dvd_mul_right h g

private theorem reindex_mem_bwd (N u v a h n : ℕ) (hu : 1 ≤ u) (hv : v < N) (ha : 0 < a) (hh : 0 < h)
    (hlo : (N - v + (a - 1)) / a ≤ n) (hhi : n ≤ (N - u) / a) (hd : h ∣ N - a * n) :
    (1 ≤ (N - a * n) / h ∧ (N - a * n) / h ≤ N) ∧
      (u ≤ h * ((N - a * n) / h) ∧ h * ((N - a * n) / h) ≤ v) ∧
        a ∣ N - h * ((N - a * n) / h) := by
  rw [Nat.div_le_iff_le_mul_add_pred ha] at hlo
  rw [Nat.le_div_iff_mul_le ha, Nat.mul_comm n a] at hhi
  obtain ⟨g, hg⟩ := hd
  have hq : (N - a * n) / h = g := by rw [hg]; exact Nat.mul_div_cancel_left g hh
  have hg0 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · rw [h0, Nat.mul_zero] at hg; omega
    · exact h0
  have hgle : g ≤ h * g := Nat.le_mul_of_pos_left g hh
  have hback : N - h * g = a * n := by omega
  rw [hq]
  refine ⟨⟨hg0, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
  rw [hback]; exact Nat.dvd_mul_right a n

theorem reindex_core (N u v a h : ℕ) (c w : ℕ → ℂ) (hu : 1 ≤ u) (hv : v < N)
    (ha : 0 < a) (hh : 0 < h) :
    ∑ g ∈ Finset.Icc 1 N,
        (if (u ≤ h * g ∧ h * g ≤ v) ∧ a ∣ N - h * g then w g * c ((N - h * g) / a) else 0) =
      ∑ n ∈ Finset.Icc ((N - v + (a - 1)) / a) ((N - u) / a),
        (if h ∣ N - a * n then w ((N - a * n) / h) * c n else 0) := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun g => (N - h * g) / a) (fun n => (N - a * n) / h) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    rw [Finset.mem_filter, Finset.mem_Icc] at hg ⊢
    exact reindex_mem_fwd N u v a h g hv ha hg.2.1.1 hg.2.1.2 hg.2.2
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact reindex_mem_bwd N u v a h n hu hv ha hh hn.1.1 hn.1.2 hn.2
  · intro g hg
    rw [Finset.mem_filter, Finset.mem_Icc] at hg
    exact reindex_inv N a h g hh (le_trans hg.2.1.2 (le_of_lt hv)) hg.2.2
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    have hhi : n ≤ (N - u) / a := hn.1.2
    rw [Nat.le_div_iff_mul_le ha, Nat.mul_comm n a] at hhi
    exact reindex_inv N h a n ha (le_trans hhi (Nat.sub_le N u)) hn.2
  · intro g hg
    rw [Finset.mem_filter, Finset.mem_Icc] at hg
    have h1 := reindex_inv N a h g hh (le_trans hg.2.1.2 (le_of_lt hv)) hg.2.2
    exact (congrArg (fun t => w t * c ((N - h * g) / a)) h1).symm

/-! ### Type I algebra & per-`a` bounds (from `InteriorTypeI`) -/

private theorem typeI_norm_Rz_le (z : ℝ) (n : ℕ) : ‖Rz z n‖ ≤ 1 := by
  unfold Rz; split_ifs <;> simp

private theorem typeI_Rz_eq_zero (z : ℝ) (n : ℕ) (h : ¬ ∀ p ∈ n.primeFactors, z < (p : ℝ)) :
    Rz z n = 0 := by
  unfold Rz; rw [ite_eq_right h]

private theorem typeI_norm_moebius_le (d : ℕ) : ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))

private theorem typeI_term1 (z : ℝ) (d : ℕ) (Δ : ℂ) (B : ℝ) (hB : 0 ≤ B)
    (h : (∀ p ∈ d.primeFactors, z < (p : ℝ)) → ‖Δ‖ ≤ B) : ‖nu z d * Δ‖ ≤ B := by
  by_cases hR : ∀ p ∈ d.primeFactors, z < (p : ℝ)
  · have h1 : ‖nu z d‖ ≤ 1 := by
      unfold nu; rw [norm_mul]
      exact (mul_le_mul (typeI_norm_moebius_le d) (typeI_norm_Rz_le z d) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    rw [norm_mul]
    exact (mul_le_mul h1 (h hR) (norm_nonneg _) zero_le_one).trans_eq (one_mul B)
  · have h0 : nu z d = 0 := by unfold nu; rw [typeI_Rz_eq_zero z d hR, mul_zero]
    rw [h0, zero_mul, norm_zero]; exact hB

private theorem typeI_term2 (z : ℝ) (d l : ℕ) (Δ : ℂ) (B : ℝ) (hB : 0 ≤ B)
    (h : (∀ p ∈ (d * l).primeFactors, z < (p : ℝ)) → ‖Δ‖ ≤ B) :
    ‖((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) * Rz z (d * l) * Δ‖ ≤
      ArithmeticFunction.vonMangoldt l * B := by
  have hΛ : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt l := ArithmeticFunction.vonMangoldt_nonneg
  by_cases hR : ∀ p ∈ (d * l).primeFactors, z < (p : ℝ)
  · rw [norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg hΛ]
    have h1 : ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ * ArithmeticFunction.vonMangoldt l ≤
        1 * ArithmeticFunction.vonMangoldt l := mul_le_mul_of_nonneg_right (typeI_norm_moebius_le d) hΛ
    have h2 : ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ * ArithmeticFunction.vonMangoldt l *
        ‖Rz z (d * l)‖ ≤ 1 * ArithmeticFunction.vonMangoldt l * 1 :=
      mul_le_mul h1 (typeI_norm_Rz_le z (d * l)) (norm_nonneg _) (mul_nonneg zero_le_one hΛ)
    have h3 : ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ * ArithmeticFunction.vonMangoldt l *
        ‖Rz z (d * l)‖ * ‖Δ‖ ≤ 1 * ArithmeticFunction.vonMangoldt l * 1 * B :=
      mul_le_mul h2 (h hR) (norm_nonneg _) (mul_nonneg (mul_nonneg zero_le_one hΛ) zero_le_one)
    linarith
  · rw [typeI_Rz_eq_zero z (d * l) hR, mul_zero, zero_mul, norm_zero]; exact mul_nonneg hΛ hB

private theorem typeI_harmonic (n : ℕ) (x : ℝ) (hn : (n : ℝ) ≤ x) (hx : 1 ≤ x) :
    ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log x := by
  have h := harmonic_le_one_add_log n
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  have h1 : ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (d : ℝ) = ∑ d ∈ Finset.Icc 1 n, ((d : ℝ))⁻¹ :=
    Finset.sum_congr rfl fun _ _ => one_div _
  rw [h1]
  have h2 : Real.log (n : ℝ) ≤ Real.log x := by
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · simp [Real.log_nonneg hx]
    · exact Real.log_le_log (by exact_mod_cast h0) hn
  linarith

private theorem typeI_sum_le (n : ℕ) (c W Hb nb : ℝ) (hc : 0 ≤ c) (hW : 0 ≤ W)
    (hH : ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (d : ℝ) ≤ Hb) (hn : (n : ℝ) ≤ nb) :
    ∑ d ∈ Finset.Icc 1 n, (c * (1 / (d : ℝ)) + W) ≤ c * Hb + nb * W := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
    Nat.add_sub_cancel]
  have h2 := mul_le_mul_of_nonneg_left hH hc
  have h3 := mul_le_mul_of_nonneg_right hn hW
  linarith

theorem typeI_alg_sum (A D R : Finset ℕ) (v κ : ℂ) (w1 : ℕ → ℂ) (w2 : ℕ → ℕ → ℂ)
    (s1 s1' s2 s2' : ℕ → ℕ → ℂ) :
    (v * ∑ a ∈ A, ∑ d ∈ D, w1 d * s1 a d -
          v * ∑ a ∈ A, ∑ d ∈ D, ∑ l ∈ R, w2 d l * s2 a (d * l)) -
        κ * (v * ∑ a ∈ A, ∑ d ∈ D, w1 d * s1' a d -
          v * ∑ a ∈ A, ∑ d ∈ D, ∑ l ∈ R, w2 d l * s2' a (d * l)) =
      v * ∑ a ∈ A, ((∑ d ∈ D, w1 d * (s1 a d - κ * s1' a d)) -
        ∑ d ∈ D, ∑ l ∈ R, w2 d l * (s2 a (d * l) - κ * s2' a (d * l))) := by
  have hX : ∀ a : ℕ, ∑ d ∈ D, w1 d * (s1 a d - κ * s1' a d) =
      (∑ d ∈ D, w1 d * s1 a d) - κ * ∑ d ∈ D, w1 d * s1' a d := fun a => by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hY : ∀ a : ℕ, ∑ d ∈ D, ∑ l ∈ R, w2 d l * (s2 a (d * l) - κ * s2' a (d * l)) =
      (∑ d ∈ D, ∑ l ∈ R, w2 d l * s2 a (d * l)) -
        κ * ∑ d ∈ D, ∑ l ∈ R, w2 d l * s2' a (d * l) := fun a => by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hZ : ∑ a ∈ A, ((∑ d ∈ D, w1 d * (s1 a d - κ * s1' a d)) -
        ∑ d ∈ D, ∑ l ∈ R, w2 d l * (s2 a (d * l) - κ * s2' a (d * l))) =
      ((∑ a ∈ A, ∑ d ∈ D, w1 d * s1 a d) - κ * ∑ a ∈ A, ∑ d ∈ D, w1 d * s1' a d) -
        ((∑ a ∈ A, ∑ d ∈ D, ∑ l ∈ R, w2 d l * s2 a (d * l)) -
          κ * ∑ a ∈ A, ∑ d ∈ D, ∑ l ∈ R, w2 d l * s2' a (d * l)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_congr rfl (fun a _ => hX a),
      Finset.sum_congr rfl (fun a _ => hY a), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hZ]; ring

theorem typeI_per_a {ζ : ℝ} (η : ℝ) (N a : ℕ) (κ : ℂ) (E W : ℝ) (hN : 1 ≤ N) (ha : 1 ≤ a)
    (hE : 0 ≤ E) (hW : 0 ≤ W)
    (h1 : ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ (N : ℝ) ^ ((23 : ℝ) / 50) →
      (∀ p ∈ h.primeFactors, zz ζ N < (p : ℝ)) →
      ‖S1 ζ η N a h (c1 N) - κ * S1 ζ η N a h (c2 N)‖ ≤ (N : ℝ) / ((a : ℝ) * (h : ℝ)) * E + W)
    (h2 : ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ (N : ℝ) ^ ((23 : ℝ) / 50) →
      (∀ p ∈ h.primeFactors, zz ζ N < (p : ℝ)) →
      ‖S2 ζ η N a h (c1 N) - κ * S2 ζ η N a h (c2 N)‖ ≤ (N : ℝ) / ((a : ℝ) * (h : ℝ)) * E + W) :
    ‖(∑ d ∈ Finset.Icc 1 (D0 N),
          nu (zz ζ N) d * (S1 ζ η N a d (c1 N) - κ * S1 ζ η N a d (c2 N))) -
        ∑ d ∈ Finset.Icc 1 (D0 N), ∑ l ∈ Finset.Icc 1 (R0 N),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
            ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) * Rz (zz ζ N) (d * l) *
              (S2 ζ η N a (d * l) (c1 N) - κ * S2 ζ η N a (d * l) (c2 N))‖ ≤
      1 / (a : ℝ) * ((N : ℝ) * E * ((1 + Real.log (N : ℝ)) +
          Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2)) +
        (N : ℝ) ^ ((3 : ℝ) / 50) * W * (1 + Real.log (N : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 5)) := by
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNr
  have hD : (D0 N : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 50) := by unfold D0 U0; exact Nat.floor_le (Real.rpow_nonneg hN0.le _)
  have hR : (R0 N : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 5) := by unfold R0 V0; exact Nat.floor_le (Real.rpow_nonneg hN0.le _)
  have hDN : (N : ℝ) ^ ((3 : ℝ) / 50) ≤ (N : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hNr (by norm_num)).trans_eq (Real.rpow_one _)
  have hRN : (N : ℝ) ^ ((2 : ℝ) / 5) ≤ (N : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hNr (by norm_num)).trans_eq (Real.rpow_one _)
  have hD23 : (N : ℝ) ^ ((3 : ℝ) / 50) ≤ (N : ℝ) ^ ((23 : ℝ) / 50) :=
    Real.rpow_le_rpow_of_exponent_le hNr (by norm_num)
  have hDR : (N : ℝ) ^ ((3 : ℝ) / 50) * (N : ℝ) ^ ((2 : ℝ) / 5) = (N : ℝ) ^ ((23 : ℝ) / 50) := by
    rw [← Real.rpow_add hN0]; norm_num
  have hHD := typeI_harmonic (D0 N) (N : ℝ) (hD.trans hDN) hNr
  have hHR := typeI_harmonic (R0 N) (N : ℝ) (hR.trans hRN) hNr
  have hfirst : ‖∑ d ∈ Finset.Icc 1 (D0 N),
        nu (zz ζ N) d * (S1 ζ η N a d (c1 N) - κ * S1 ζ η N a d (c2 N))‖ ≤
      (N : ℝ) * E / (a : ℝ) * (1 + Real.log (N : ℝ)) + (N : ℝ) ^ ((3 : ℝ) / 50) * W := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ d ∈ Finset.Icc 1 (D0 N),
          ‖nu (zz ζ N) d * (S1 ζ η N a d (c1 N) - κ * S1 ζ η N a d (c2 N))‖
        ≤ ∑ d ∈ Finset.Icc 1 (D0 N), ((N : ℝ) * E / (a : ℝ) * (1 / (d : ℝ)) + W) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [Finset.mem_Icc] at hd
          have hdD : (d : ℝ) ≤ (D0 N : ℝ) := by exact_mod_cast hd.2
          have h3 := typeI_term1 (zz ζ N) d (S1 ζ η N a d (c1 N) - κ * S1 ζ η N a d (c2 N))
            ((N : ℝ) / ((a : ℝ) * (d : ℝ)) * E + W) (by positivity)
            (fun hp => h1 d hd.1 ((hdD.trans hD).trans hD23) hp)
          exact h3.trans_eq (by ring)
      _ ≤ _ := typeI_sum_le (D0 N) ((N : ℝ) * E / (a : ℝ)) W (1 + Real.log (N : ℝ))
            ((N : ℝ) ^ ((3 : ℝ) / 50)) (by positivity) hW hHD hD
  have hsecond : ‖∑ d ∈ Finset.Icc 1 (D0 N), ∑ l ∈ Finset.Icc 1 (R0 N),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) * Rz (zz ζ N) (d * l) *
            (S2 ζ η N a (d * l) (c1 N) - κ * S2 ζ η N a (d * l) (c2 N))‖ ≤
      Real.log (N : ℝ) * ((N : ℝ) * E * (1 + Real.log (N : ℝ)) / (a : ℝ)) * (1 + Real.log (N : ℝ)) +
        (N : ℝ) ^ ((3 : ℝ) / 50) * (Real.log (N : ℝ) * ((N : ℝ) ^ ((2 : ℝ) / 5) * W)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ d ∈ Finset.Icc 1 (D0 N), ‖∑ l ∈ Finset.Icc 1 (R0 N),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
            ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) * Rz (zz ζ N) (d * l) *
              (S2 ζ η N a (d * l) (c1 N) - κ * S2 ζ η N a (d * l) (c2 N))‖
        ≤ ∑ d ∈ Finset.Icc 1 (D0 N),
            (Real.log (N : ℝ) * ((N : ℝ) * E * (1 + Real.log (N : ℝ)) / (a : ℝ)) * (1 / (d : ℝ)) +
              Real.log (N : ℝ) * ((N : ℝ) ^ ((2 : ℝ) / 5) * W)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [Finset.mem_Icc] at hd
          have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd.1
          have hdD : (d : ℝ) ≤ (D0 N : ℝ) := by exact_mod_cast hd.2
          refine (norm_sum_le _ _).trans ?_
          calc ∑ l ∈ Finset.Icc 1 (R0 N), ‖((ArithmeticFunction.moebius d : ℤ) : ℂ) *
                ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) * Rz (zz ζ N) (d * l) *
                  (S2 ζ η N a (d * l) (c1 N) - κ * S2 ζ η N a (d * l) (c2 N))‖
              ≤ ∑ l ∈ Finset.Icc 1 (R0 N), Real.log (N : ℝ) *
                  ((N : ℝ) * E / ((a : ℝ) * (d : ℝ)) * (1 / (l : ℝ)) + W) := by
                refine Finset.sum_le_sum fun l hl => ?_
                rw [Finset.mem_Icc] at hl
                have hl0 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl.1
                have hlR : (l : ℝ) ≤ (R0 N : ℝ) := by exact_mod_cast hl.2
                have hdl : ((d * l : ℕ) : ℝ) ≤ (N : ℝ) ^ ((23 : ℝ) / 50) := by
                  rw [Nat.cast_mul, ← hDR]
                  exact mul_le_mul (hdD.trans hD) (hlR.trans hR) hl0.le (Real.rpow_nonneg hN0.le _)
                have hB : 0 ≤ (N : ℝ) / ((a : ℝ) * ((d * l : ℕ) : ℝ)) * E + W := by positivity
                have h3 := typeI_term2 (zz ζ N) d l
                  (S2 ζ η N a (d * l) (c1 N) - κ * S2 ζ η N a (d * l) (c2 N)) _ hB
                  (fun hp => h2 (d * l) (Nat.mul_pos hd.1 hl.1) hdl hp)
                have hΛ : ArithmeticFunction.vonMangoldt l ≤ Real.log (N : ℝ) :=
                  ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hl0 ((hlR.trans hR).trans hRN))
                exact (h3.trans (mul_le_mul_of_nonneg_right hΛ hB)).trans_eq (by rw [Nat.cast_mul]; ring)
            _ = Real.log (N : ℝ) * ∑ l ∈ Finset.Icc 1 (R0 N),
                  ((N : ℝ) * E / ((a : ℝ) * (d : ℝ)) * (1 / (l : ℝ)) + W) := by rw [Finset.mul_sum]
            _ ≤ Real.log (N : ℝ) * ((N : ℝ) * E / ((a : ℝ) * (d : ℝ)) *
                  (1 + Real.log (N : ℝ)) + (N : ℝ) ^ ((2 : ℝ) / 5) * W) :=
                mul_le_mul_of_nonneg_left
                  (typeI_sum_le (R0 N) ((N : ℝ) * E / ((a : ℝ) * (d : ℝ))) W
                    (1 + Real.log (N : ℝ)) ((N : ℝ) ^ ((2 : ℝ) / 5)) (by positivity) hW hHR hR) hL
            _ = _ := by ring
      _ ≤ _ := typeI_sum_le (D0 N)
            (Real.log (N : ℝ) * ((N : ℝ) * E * (1 + Real.log (N : ℝ)) / (a : ℝ)))
            (Real.log (N : ℝ) * ((N : ℝ) ^ ((2 : ℝ) / 5) * W)) (1 + Real.log (N : ℝ))
            ((N : ℝ) ^ ((3 : ℝ) / 50)) (by positivity) (by positivity) hHD hD
  exact (norm_sub_le _ _).trans ((add_le_add hfirst hsecond).trans_eq (by ring))

private theorem typeI_eventually_log_pow (K : ℝ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    K * Real.log (N : ℝ) ^ 11 ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := by
  have h1 : Asymptotics.IsLittleO Filter.atTop (fun x : ℝ => Real.log x ^ (11 : ℝ))
      (fun x : ℝ => x ^ ((1 : ℝ) / 100)) := isLittleO_log_rpow_rpow_atTop 11 (by norm_num)
  have hK : (0 : ℝ) < |K| + 1 := by positivity
  have h3 := (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop).eventually
    (h1.bound (by positivity : (0 : ℝ) < 1 / (|K| + 1)))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp h3
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have h := hN₀ N (le_trans (le_max_left _ _) hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hN
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    show Real.log (N : ℝ) ^ (11 : ℝ) = Real.log (N : ℝ) ^ 11 from by exact_mod_cast Real.rpow_natCast (Real.log (N : ℝ)) 11] at h
  have h4 : (|K| + 1) * Real.log (N : ℝ) ^ 11 ≤ (N : ℝ) ^ ((1 : ℝ) / 100) :=
    (mul_le_mul_of_nonneg_left h hK.le).trans_eq (by field_simp)
  exact (mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (pow_nonneg hL 11)).trans h4

private theorem typeI_alg (K x L q : ℝ) (hK : 0 ≤ K) (hL : 2 ≤ L) (hq0 : 0 < q)
    (hq : q * L ^ 10 = 1) (hx : K * 4 * L ^ 11 ≤ x) (hx1 : 1 ≤ x) :
    x ^ 100 * (q * q) * ((1 + L) + L * (1 + L) ^ 2) +
        K * (x * (x ^ 6 * x ^ 52 * (1 + L * x ^ 40))) ≤ x ^ 100 * q := by
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < x := by linarith
  have hP : (1 + L) + L * (1 + L) ^ 2 ≤ 6 * L ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hL), mul_nonneg hL0.le (sub_nonneg.mpr hL)]
  have hL7 : (12 : ℝ) ≤ L ^ 7 := (by norm_num : (12 : ℝ) ≤ 2 ^ 7).trans (pow_le_pow_left₀ (by norm_num) hL 7)
  have hP2 : (1 + L) + L * (1 + L) ^ 2 ≤ 1 / 2 * L ^ 10 := by
    calc (1 + L) + L * (1 + L) ^ 2 ≤ 6 * L ^ 3 := hP
      _ = 1 / 2 * (L ^ 3 * 12) := by ring
      _ ≤ 1 / 2 * (L ^ 3 * L ^ 7) := by gcongr
      _ = 1 / 2 * L ^ 10 := by ring
  have hA : x ^ 100 * (q * q) * ((1 + L) + L * (1 + L) ^ 2) ≤ 1 / 2 * (x ^ 100 * q) := by
    calc x ^ 100 * (q * q) * ((1 + L) + L * (1 + L) ^ 2)
        ≤ x ^ 100 * (q * q) * (1 / 2 * L ^ 10) := by gcongr
      _ = 1 / 2 * (x ^ 100 * q) * (q * L ^ 10) := by ring
      _ = 1 / 2 * (x ^ 100 * q) := by rw [hq, mul_one]
  have h40 : 1 ≤ L * x ^ 40 := by have h1 : (1 : ℝ) ≤ x ^ 40 := one_le_pow₀ hx1; nlinarith
  have hLq : L ^ 11 * q = L := by
    rw [show L ^ 11 * q = L * (q * L ^ 10) by ring, hq, mul_one]
  have hB : K * (x * (x ^ 6 * x ^ 52 * (1 + L * x ^ 40))) ≤ 1 / 2 * (x ^ 100 * q) := by
    calc K * (x * (x ^ 6 * x ^ 52 * (1 + L * x ^ 40)))
        ≤ K * (x * (x ^ 6 * x ^ 52 * (2 * (L * x ^ 40)))) := by gcongr; linarith
      _ = 2 * K * x ^ 99 * (L ^ 11 * q) := by rw [hLq]; ring
      _ = 1 / 2 * (x ^ 99 * q) * (K * 4 * L ^ 11) := by ring
      _ ≤ 1 / 2 * (x ^ 99 * q) * x := by gcongr
      _ = 1 / 2 * (x ^ 100 * q) := by ring
  linarith

theorem typeI_final (k : ℕ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (N : ℝ) * Real.log (N : ℝ) ^ (-(20 : ℝ)) *
          ((1 + Real.log (N : ℝ)) + Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2) +
        (2 : ℝ) ^ k * ((N : ℝ) ^ ((1 : ℝ) / 100) *
          ((N : ℝ) ^ ((3 : ℝ) / 50) * (N : ℝ) ^ ((13 : ℝ) / 25) *
            (1 + Real.log (N : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 5)))) ≤
      (N : ℝ) * Real.log (N : ℝ) ^ (-(10 : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := typeI_eventually_log_pow ((2 : ℝ) ^ k * 4)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop (2 : ℝ)))
  refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
  have hNN₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNN₂ : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hL : 2 ≤ Real.log (N : ℝ) := hN₂ N hNN₂
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hx1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := Real.one_le_rpow hNr (by norm_num)
  have e6 : (N : ℝ) ^ ((3 : ℝ) / 50) = ((N : ℝ) ^ ((1 : ℝ) / 100)) ^ 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; norm_num
  have e52 : (N : ℝ) ^ ((13 : ℝ) / 25) = ((N : ℝ) ^ ((1 : ℝ) / 100)) ^ 52 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; norm_num
  have e40 : (N : ℝ) ^ ((2 : ℝ) / 5) = ((N : ℝ) ^ ((1 : ℝ) / 100)) ^ 40 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; norm_num
  have e100 : ((N : ℝ) ^ ((1 : ℝ) / 100)) ^ 100 = (N : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    rw [show (1 : ℝ) / 100 * ((100 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hq20 : Real.log (N : ℝ) ^ (-(20 : ℝ)) = Real.log (N : ℝ) ^ (-(10 : ℝ)) * Real.log (N : ℝ) ^ (-(10 : ℝ)) := by
    rw [← Real.rpow_add hL0]; norm_num
  have hq1 : Real.log (N : ℝ) ^ (-(10 : ℝ)) * Real.log (N : ℝ) ^ 10 = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hL0]; norm_num
  have key := typeI_alg ((2 : ℝ) ^ k) ((N : ℝ) ^ ((1 : ℝ) / 100)) (Real.log (N : ℝ))
    (Real.log (N : ℝ) ^ (-(10 : ℝ))) (by positivity) hL (Real.rpow_pos_of_pos hL0 _) hq1 (hN₁ N hNN₁) hx1
  rw [e100] at key; rw [hq20, e6, e52, e40]; exact key

theorem typeI_combine (V C1 C2 cd M K B : ℝ) (hV : 0 < V) (hC2 : 0 ≤ C2) (hcd0 : 0 ≤ cd)
    (hcd : cd ≤ M) (hK : 1 / V ≤ K) (hfin : C1 + K * (M * C2) ≤ B) :
    1 / V * (V * C1 + cd * C2) ≤ B := by
  have h1 : 1 / V * (V * C1 + cd * C2) = C1 + 1 / V * (cd * C2) := by field_simp
  have h2 := mul_le_mul hK (mul_le_mul_of_nonneg_right hcd hC2) (mul_nonneg hcd0 hC2)
    ((by positivity : 0 ≤ 1 / V).trans hK)
  rw [h1]; linarith

/-! ### Prime AP interval estimates (unified from `InteriorPrimeAP` & `PrimeAP`) -/

def PsiEstimate : Prop := ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
    |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
      C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2

theorem vonMangoldt_nonprime_sum (X : ℕ) (hX : 2 ≤ X) :
    ∑ v ∈ (Finset.Icc 1 X).filter (fun v => ¬ v.Prime), ArithmeticFunction.vonMangoldt v ≤
      4 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have h1 := Chebyshev.psi_sub_theta_le hX1
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h1
  have hs : 0 ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hX1)
  refine le_trans (le_of_eq ?_) (le_trans h1 (by linarith))
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext v; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  exact ⟨fun ⟨⟨hv1, hv2⟩, hv3⟩ => ⟨⟨by omega, hv2⟩, hv3⟩, fun ⟨⟨hv1, hv2⟩, hv3⟩ => ⟨⟨by omega, hv2⟩, hv3⟩⟩

private theorem primeAP_psi_theta (M r x : ℕ) (hx : 2 ≤ x) :
    0 ≤ (∑ k ∈ (Finset.range (x + 1)).filter (fun k => k % M = r % M),
          ArithmeticFunction.vonMangoldt k) -
        ∑ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ q % M = r % M),
          Real.log (q : ℝ) ∧
    (∑ k ∈ (Finset.range (x + 1)).filter (fun k => k % M = r % M),
          ArithmeticFunction.vonMangoldt k) -
        ∑ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ q % M = r % M),
          Real.log (q : ℝ) ≤
      4 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ((Finset.range (x + 1)).filter (fun k => k % M = r % M)) Nat.Prime
    (fun k => ArithmeticFunction.vonMangoldt k)
  have hprime : ∑ k ∈ ((Finset.range (x + 1)).filter (fun k => k % M = r % M)).filter Nat.Prime,
      ArithmeticFunction.vonMangoldt k =
      ∑ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ q % M = r % M), Real.log (q : ℝ) := by
    refine Finset.sum_congr ?_ (fun q hq => ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hq).2.1)
    ext k; simp only [Finset.mem_filter]; tauto
  have hnn : 0 ≤ ∑ k ∈ ((Finset.range (x + 1)).filter (fun k => k % M = r % M)).filter
      (fun k => ¬ k.Prime), ArithmeticFunction.vonMangoldt k :=
    Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hle : ∑ k ∈ ((Finset.range (x + 1)).filter (fun k => k % M = r % M)).filter
      (fun k => ¬ k.Prime), ArithmeticFunction.vonMangoldt k ≤
      ∑ v ∈ (Finset.Icc 1 x).filter (fun v => ¬ v.Prime), ArithmeticFunction.vonMangoldt v := by
    have hsub : ((Finset.range (x + 1)).filter (fun k => k % M = r % M)).filter
        (fun k => ¬ k.Prime) ⊆ insert 0 ((Finset.Icc 1 x).filter (fun v => ¬ v.Prime)) := by
      intro k hk
      obtain ⟨hk1, hk3⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk2, -⟩ := Finset.mem_filter.mp hk1
      have hkx := Finset.mem_range.mp hk2
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · exact Finset.mem_insert.mpr (Or.inl h0)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h0, by omega⟩, hk3⟩))
    have h0 : (0 : ℕ) ∉ (Finset.Icc 1 x).filter (fun v => ¬ v.Prime) := by
      intro h; have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1; omega
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans_eq ?_
    rw [Finset.sum_insert h0, ArithmeticFunction.map_zero, zero_add]
  have hB := vonMangoldt_nonprime_sum x hx
  constructor <;> linarith

private theorem primeAP_Icc_split (f : ℕ → ℝ) (P : ℕ → Prop) [DecidablePred P] (n₁ m : ℕ)
    (h : n₁ ≤ m + 1) :
    ∑ q ∈ (Finset.Icc n₁ m).filter P, f q =
      ∑ q ∈ (Finset.range (m + 1)).filter P, f q - ∑ q ∈ (Finset.range n₁).filter P, f q := by
  have hIcc : Finset.Icc n₁ m = Finset.Ico n₁ (m + 1) := by ext q; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have h3 := Finset.sum_range_add_sum_Ico (fun q => if P q then f q else 0) h
  rw [hIcc]; simp only [Finset.sum_filter]; linarith

private theorem primeAP_arith (C₀ s l a lx lg : ℝ) (hC₀ : 0 ≤ C₀) (hs1 : 1 ≤ s) (hl : 1 / 2 ≤ l)
    (ha : a ≤ s) (hlx0 : 0 ≤ lx) (hlx : lx ≤ l) (hlg0 : 0 ≤ lg) (hlg : lg ≤ 3 * l) :
    C₀ * a * lg ^ 2 + 4 * a * lx + 2 ≤ (9 * C₀ + 16) * s * l ^ 2 := by
  have hl0 : 0 ≤ l := by linarith
  have hs0 : 0 ≤ s := by linarith
  have h1 : a * lg ^ 2 ≤ s * (3 * l) ^ 2 := mul_le_mul ha (pow_le_pow_left₀ hlg0 hlg 2) (pow_nonneg hlg0 2) hs0
  have h2 : a * lx ≤ s * l := mul_le_mul ha hlx hlx0 hs0
  have h3 : 0 ≤ s * l * (2 * l - 1) := mul_nonneg (mul_nonneg hs0 hl0) (by linarith)
  have h4 : 0 ≤ (s - 1) * l ^ 2 := mul_nonneg (by linarith) (sq_nonneg l)
  have h5 : 0 ≤ (l - 1 / 2) * (l + 1 / 2) := mul_nonneg (by linarith) (by linarith)
  have h6 : C₀ * (a * lg ^ 2) ≤ C₀ * (s * (3 * l) ^ 2) := mul_le_mul_of_nonneg_left h1 hC₀
  linarith

private theorem primeAP_theta_initial (hΨ : PsiEstimate) : ∃ C : ℝ, 0 < C ∧ ∀ (M r y X : ℕ), 0 < M → Nat.Coprime r M →
    y ≤ X + 1 → M ≤ X → 2 ≤ X →
    |(∑ q ∈ (Finset.range y).filter (fun q => q.Prime ∧ q % M = r % M), Real.log (q : ℝ)) -
        (y : ℝ) / (Nat.totient M : ℝ)| ≤
      C * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C₀, hC₀, hψ⟩ := hΨ
  refine ⟨9 * C₀ + 16, by positivity, fun M r y X hM hr hy hMX hX => ?_⟩
  have hXr : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hs1 : 1 ≤ Real.sqrt (X : ℝ) := Real.one_le_sqrt.mpr (by linarith)
  have hl2 : (1 : ℝ) / 2 ≤ Real.log (X : ℝ) := by
    have h2 : Real.log 2 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) hXr
    linarith [Real.log_two_gt_d9]
  have hφ : (1 : ℝ) ≤ (Nat.totient M : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM
  have hφ0 : (0 : ℝ) < (Nat.totient M : ℝ) := by linarith
  have hsmall : (2 : ℝ) ≤ (9 * C₀ + 16) * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ^ 2 := by
    have h := primeAP_arith C₀ (Real.sqrt (X : ℝ)) (Real.log (X : ℝ)) 0 0 0 hC₀.le hs1 hl2
      (by linarith) le_rfl (by linarith) le_rfl (by linarith)
    linarith
  rcases Nat.eq_zero_or_pos y with rfl | hy0
  · simp only [Finset.range_zero, Finset.filter_empty, Finset.sum_empty, Nat.cast_zero, zero_div, sub_zero, abs_zero]
    linarith
  · obtain ⟨x, rfl⟩ : ∃ x, y = x + 1 := ⟨y - 1, by omega⟩
    have hxX : x ≤ X := by omega
    rw [show ((x + 1 : ℕ) : ℝ) / (Nat.totient M : ℝ) = (x : ℝ) / (Nat.totient M : ℝ) + 1 / (Nat.totient M : ℝ) by
      push_cast; ring]
    have hinv0 : 0 ≤ 1 / (Nat.totient M : ℝ) := by positivity
    have hinv1 : 1 / (Nat.totient M : ℝ) ≤ 1 := (div_le_one hφ0).mpr hφ
    rcases Nat.lt_or_ge x 2 with hx2 | hx2
    · have hzero : ∑ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ q % M = r % M), Real.log (q : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun q hq => ?_; exfalso
        obtain ⟨hq1, hq2, -⟩ := Finset.mem_filter.mp hq
        have := hq2.two_le; have := Finset.mem_range.mp hq1; omega
      have hx0 : 0 ≤ (x : ℝ) / (Nat.totient M : ℝ) := by positivity
      have hx1 : (x : ℝ) / (Nat.totient M : ℝ) ≤ 1 := by
        rw [div_le_one hφ0]
        have h : (x : ℝ) ≤ 1 := by exact_mod_cast (by omega : x ≤ 1)
        linarith
      rw [hzero, abs_le]; constructor <;> linarith
    · have hxr : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx2
      have hMr : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
      have hMX' : (M : ℝ) ≤ (X : ℝ) := by exact_mod_cast hMX
      have hxX' : (x : ℝ) ≤ (X : ℝ) := by exact_mod_cast hxX
      have hX0 : (0 : ℝ) ≤ (X : ℝ) := by linarith
      have hprod1 : (1 : ℝ) ≤ 2 * (M : ℝ) * (x : ℝ) := by
        have h := mul_le_mul (by linarith : (2 : ℝ) ≤ 2 * (M : ℝ)) hxr (by norm_num) (by linarith); linarith
      have hprod2 : 2 * (M : ℝ) * (x : ℝ) ≤ (X : ℝ) ^ 3 := by
        have h1 : 2 * (M : ℝ) ≤ (X : ℝ) * (X : ℝ) := mul_le_mul hXr hMX' (by linarith) hX0
        exact (mul_le_mul h1 hxX' (by linarith) (mul_nonneg hX0 hX0)).trans_eq (by ring)
      have hlg0 : 0 ≤ Real.log (2 * (M : ℝ) * (x : ℝ)) := Real.log_nonneg hprod1
      have hlg : Real.log (2 * (M : ℝ) * (x : ℝ)) ≤ 3 * Real.log (X : ℝ) := by
        have h := Real.log_le_log (by linarith) hprod2
        rw [Real.log_pow, show ((3 : ℕ) : ℝ) = 3 by norm_num] at h; exact h
      have hlx0 : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by linarith)
      have h1 := hψ M r x hM hr hx2
      obtain ⟨h0, h4⟩ := primeAP_psi_theta M r x hx2
      have hA := primeAP_arith C₀ (Real.sqrt (X : ℝ)) (Real.log (X : ℝ)) (Real.sqrt (x : ℝ))
        (Real.log (x : ℝ)) (Real.log (2 * (M : ℝ) * (x : ℝ))) hC₀.le hs1 hl2
        (Real.sqrt_le_sqrt hxX') hlx0 (Real.log_le_log (by linarith) hxX') hlg0 hlg
      obtain ⟨h1l, h1u⟩ := abs_le.mp h1
      rw [abs_le]; constructor <;> linarith

theorem progressionEstimate_of_psi (hΨ : PsiEstimate) : ∃ C : ℝ, 0 < C ∧ ProgressionEstimate C := by
  obtain ⟨C, hC, h⟩ := primeAP_theta_initial hΨ
  refine ⟨2 * C, by positivity, fun M r n₁ m X hM hr hn hm hMX hX => ?_⟩
  have h1 := h M r (m + 1) X hM hr (by omega) hMX hX
  have h2 := h M r n₁ X hM hr (by omega) hMX hX
  rw [primeAP_Icc_split (fun q : ℕ => Real.log (q : ℝ)) (fun q => q.Prime ∧ q % M = r % M) n₁ m hn,
    Nat.cast_sub hn, sub_div]
  obtain ⟨h1l, h1u⟩ := abs_le.mp h1
  obtain ⟨h2l, h2u⟩ := abs_le.mp h2
  rw [abs_le]; constructor <;> linarith

theorem theta_ap_interval : ∃ C : ℝ, 0 < C ∧ ∀ (M r n₁ m X : ℕ), 0 < M → Nat.Coprime r M →
    n₁ ≤ m + 1 → m ≤ X → M ≤ X → 2 ≤ X →
    |(∑ q ∈ (Finset.Icc n₁ m).filter (fun q => q.Prime ∧ q % M = r % M), Real.log (q : ℝ)) -
        ((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient M : ℝ)| ≤
      C * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 :=
  progressionEstimate_of_psi (Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re)

/-! ### Edge bound elementary helpers (from `KcTargetThm12Asymptotic.Edge`) -/

theorem edge_eventually_rpow_le (K δ s : ℝ) (hδ : 0 < δ) (hs : s < 1) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K * (N : ℝ) ^ s ≤ δ * (N : ℝ) := by
  have h1 : Filter.Tendsto (fun x : ℝ => x ^ (1 - s)) Filter.atTop Filter.atTop := tendsto_rpow_atTop (by linarith)
  have h2 : Filter.Tendsto (fun N : ℕ => (N : ℝ)) Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (((h1.comp h2).eventually (Filter.eventually_ge_atTop (K / δ))).and
      (h2.eventually (Filter.eventually_ge_atTop (1 : ℝ))))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hK, hN1⟩ := hN₀ N hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hs0 : 0 < (N : ℝ) ^ s := Real.rpow_pos_of_pos hN0 s
  have hK' : K ≤ δ * (N : ℝ) ^ (1 - s) := (div_le_iff₀' hδ).mp hK
  calc K * (N : ℝ) ^ s ≤ δ * (N : ℝ) ^ (1 - s) * (N : ℝ) ^ s := mul_le_mul_of_nonneg_right hK' hs0.le
    _ = δ * (N : ℝ) := by rw [mul_assoc, ← Real.rpow_add hN0, show 1 - s + s = 1 by ring, Real.rpow_one]

theorem edge_eventually_log_le (δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      2 * (N : ℝ) ^ ((1 : ℝ) / 100) * ((N : ℝ) ^ ((1 : ℝ) / 3) * Real.log (N : ℝ) ^ 2) ≤ δ * (N : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := edge_eventually_rpow_le 20000 δ ((109 : ℝ) / 300) hδ (by norm_num)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN1)
  have hlog : Real.log (N : ℝ) ≤ 100 * (N : ℝ) ^ ((1 : ℝ) / 100) := by
    have h := Real.log_le_rpow_div hN0.le (by norm_num : (0 : ℝ) < 1 / 100)
    rwa [show (N : ℝ) ^ ((1 : ℝ) / 100) / (1 / 100) = 100 * (N : ℝ) ^ ((1 : ℝ) / 100) by ring] at h
  have hsq : Real.log (N : ℝ) ^ 2 ≤ (100 * (N : ℝ) ^ ((1 : ℝ) / 100)) ^ 2 := pow_le_pow_left₀ hlog0 hlog 2
  have hpow : (N : ℝ) ^ ((109 : ℝ) / 300) =
      (N : ℝ) ^ ((1 : ℝ) / 100) * (N : ℝ) ^ ((1 : ℝ) / 3) *
        ((N : ℝ) ^ ((1 : ℝ) / 100) * (N : ℝ) ^ ((1 : ℝ) / 100)) := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; norm_num
  have hfin := hN₀ N (le_trans (le_max_left _ _) hN)
  rw [hpow] at hfin
  have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 100) * (N : ℝ) ^ ((1 : ℝ) / 3))
  linarith

theorem edge_term_le (N a p : ℕ) (hp1 : 1 ≤ p) (hpN : p ≤ N) (hq : ((N - p) / a).Prime) :
    Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) ≤ Real.log (N : ℝ) ^ 2 := by
  have hq1 : 1 ≤ (N - p) / a := le_trans (by norm_num) hq.two_le
  have hqN : (N - p) / a ≤ N := le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
  have h1 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hp1)
  have h2 : Real.log (p : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (Nat.cast_pos.mpr hp1) (Nat.cast_le.mpr hpN)
  have h3 : 0 ≤ Real.log (((N - p) / a : ℕ) : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hq1)
  have h4 : Real.log (((N - p) / a : ℕ) : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (Nat.cast_pos.mpr hq1) (Nat.cast_le.mpr hqN)
  exact (mul_le_mul h2 h4 h3 (le_trans h1 h2)).trans_eq (by ring)

theorem edge_rho_nonneg (a : ℕ) : 0 ≤ ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  refine Finset.prod_nonneg fun p hp => ?_
  have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  exact div_nonneg (by linarith) (by linarith)

theorem edge_rho_le (N a : ℕ) (hN : Even N) (hcop : Nat.Coprime a N) :
    ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ (2 : ℝ) ^ a.primeFactors.card := by
  have h3 : ∀ p ∈ a.primeFactors, (3 : ℝ) ≤ (p : ℝ) := fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpa := Nat.dvd_of_mem_primeFactors hp
    have hne : p ≠ 2 := fun h2 => by
      rw [h2] at hpa
      have h21 : (2 : ℕ) = 1 := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hpa hcop) hN.two_dvd
      omega
    have := hpp.two_le; exact_mod_cast (show 3 ≤ p by omega)
  calc ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)
      ≤ ∏ _p ∈ a.primeFactors, (2 : ℝ) := Finset.prod_le_prod₀
        (fun p hp => by have := h3 p hp; exact div_nonneg (by linarith) (by linarith))
        (fun p hp => by have := h3 p hp; rw [div_le_iff₀ (by linarith)]; linarith)
    _ = (2 : ℝ) ^ a.primeFactors.card := by rw [Finset.prod_const]

theorem edge_card_le (η : ℝ) (N a : ℕ) (ha : 1 ≤ a) :
    ((Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧
      (p < KcThm12.u0 η N ∨ KcThm12.v0 η N < p) ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime)).card ≤
    ((Finset.Ico ((N - KcThm12.u0 η N) / a + 1) ((N - KcThm12.u0 η N) / a + 1 + (KcThm12.u0 η N / a + 1))).filter
        (fun q => q.Prime ∧ (N - a * q).Prime)).card +
    ((Finset.Ico 0 (0 + ((N - KcThm12.v0 η N) / a + 1))).filter
        (fun q => q.Prime ∧ (N - a * q).Prime)).card := by
  have ha0 : 0 < a := ha
  refine le_trans (Finset.card_le_card_of_injOn (fun p => (N - p) / a) ?_ ?_) (Finset.card_union_le _ _)
  · intro p hp
    obtain ⟨hpI, hpp, hcase, hdvd, hq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    obtain ⟨hp1, hpN⟩ := Finset.mem_Icc.mp hpI
    have hmul : a * ((N - p) / a) = N - p := Nat.mul_div_cancel' hdvd
    have hNp : 2 ≤ N - p := le_trans hq.two_le (Nat.div_le_self _ _)
    have hpr : (N - a * ((N - p) / a)).Prime := by rw [show N - a * ((N - p) / a) = p by rw [hmul]; omega]; exact hpp
    refine Finset.mem_coe.mpr (Finset.mem_union.mpr ?_)
    rcases hcase with hlt | hgt
    · left; refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, hq, hpr⟩
      · dsimp only
        have h0 : (N - KcThm12.u0 η N) / a < (N - p) / a := by
          rw [Nat.div_lt_iff_lt_mul ha0, Nat.div_mul_cancel hdvd]; omega
        omega
      · dsimp only
        have h1 := Nat.lt_mul_div_succ (N - KcThm12.u0 η N) ha0
        have h2 := Nat.lt_mul_div_succ (KcThm12.u0 η N) ha0
        have h3 : a * ((N - p) / a) < a * ((N - KcThm12.u0 η N) / a + 1 + (KcThm12.u0 η N / a + 1)) := by
          rw [hmul, Nat.mul_add]; omega
        exact Nat.lt_of_mul_lt_mul_left h3
    · right; refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, ?_⟩, hq, hpr⟩
      dsimp only
      have h0 : (N - p) / a ≤ (N - KcThm12.v0 η N) / a := Nat.div_le_div_right (by omega)
      omega
  · intro p hp p' hp' h
    obtain ⟨hpI, _, _, hdvd, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    obtain ⟨hpI', _, _, hdvd', _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp')
    obtain ⟨_, hpN⟩ := Finset.mem_Icc.mp hpI
    obtain ⟨_, hpN'⟩ := Finset.mem_Icc.mp hpI'
    have h1 : N - p = N - p' := (Nat.div_left_inj hdvd hdvd').mp h
    omega

theorem edge_len_le (η : ℝ) (N a : ℕ) (hη : 0 ≤ η) (ha : 1 ≤ a) :
    (((KcThm12.u0 η N / a + 1 : ℕ) : ℝ)) + ((((N - KcThm12.v0 η N) / a + 1 : ℕ) : ℝ)) ≤
      (2 * η * (N : ℝ) + 2) * (1 / (a : ℝ)) + 2 := by
  have ha0 : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hu : ((KcThm12.u0 η N : ℕ) : ℝ) < η * (N : ℝ) + 1 := Nat.ceil_lt_add_one (mul_nonneg hη (Nat.cast_nonneg N))
  have hvN : KcThm12.v0 η N ≤ N := Nat.floor_le_of_le (by linarith [mul_nonneg hη (Nat.cast_nonneg N)])
  have hv : (1 - η) * (N : ℝ) < ((KcThm12.v0 η N : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hv' : (((N - KcThm12.v0 η N : ℕ)) : ℝ) ≤ η * (N : ℝ) + 1 := by rw [Nat.cast_sub hvN]; linarith
  have h1 : (((KcThm12.u0 η N / a : ℕ)) : ℝ) ≤ (η * (N : ℝ) + 1) / (a : ℝ) :=
    le_trans Nat.cast_div_le (div_le_div_of_nonneg_right hu.le ha0.le)
  have h2 : ((((N - KcThm12.v0 η N) / a : ℕ)) : ℝ) ≤ (η * (N : ℝ) + 1) / (a : ℝ) :=
    le_trans Nat.cast_div_le (div_le_div_of_nonneg_right hv' ha0.le)
  rw [Nat.cast_add_one, Nat.cast_add_one,
    show (2 * η * (N : ℝ) + 2) * (1 / (a : ℝ)) = (η * (N : ℝ) + 1) / (a : ℝ) + (η * (N : ℝ) + 1) / (a : ℝ) by ring]
  linarith

theorem edge_real_combine (card c1 c2 CS ρ S n1 n2 L M K B : ℝ)
    (h0 : card ≤ c1 + c2)
    (h1 : c1 ≤ CS * ρ * S * n1 / L ^ 2 + M) (h2 : c2 ≤ CS * ρ * S * n2 / L ^ 2 + M)
    (hL : 0 < L) (hCS : 0 ≤ CS) (hS : 0 ≤ S) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ K)
    (hn1 : 0 ≤ n1) (hn2 : 0 ≤ n2) (hB : n1 + n2 ≤ B) :
    card * L ^ 2 ≤ CS * K * S * B + 2 * M * L ^ 2 := by
  have hL2 : 0 < L ^ 2 := by positivity
  have a1 : CS * ρ * S * n1 / L ^ 2 * L ^ 2 = CS * ρ * S * n1 := div_mul_cancel₀ _ hL2.ne'
  have a2 : CS * ρ * S * n2 / L ^ 2 * L ^ 2 = CS * ρ * S * n2 := div_mul_cancel₀ _ hL2.ne'
  have e1 : (CS * ρ * S * n1 / L ^ 2 + M + (CS * ρ * S * n2 / L ^ 2 + M)) * L ^ 2 =
      CS * ρ * S * (n1 + n2) + 2 * M * L ^ 2 := by
    calc _ = CS * ρ * S * n1 / L ^ 2 * L ^ 2 + CS * ρ * S * n2 / L ^ 2 * L ^ 2 + 2 * M * L ^ 2 := by ring
      _ = _ := by rw [a1, a2]; ring
  have e2 : CS * ρ * S * (n1 + n2) ≤ CS * K * S * B := by
    have h3 : ρ * (n1 + n2) ≤ K * B := mul_le_mul hρ hB (by linarith) (le_trans hρ0 hρ)
    calc CS * ρ * S * (n1 + n2) = CS * S * (ρ * (n1 + n2)) := by ring
      _ ≤ CS * S * (K * B) := mul_le_mul_of_nonneg_left h3 (mul_nonneg hCS hS)
      _ = CS * K * S * B := by ring
  calc card * L ^ 2 ≤ (c1 + c2) * L ^ 2 := mul_le_mul_of_nonneg_right h0 hL2.le
    _ ≤ (CS * ρ * S * n1 / L ^ 2 + M + (CS * ρ * S * n2 / L ^ 2 + M)) * L ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) hL2.le
    _ = CS * ρ * S * (n1 + n2) + 2 * M * L ^ 2 := e1
    _ ≤ CS * K * S * B + 2 * M * L ^ 2 := by linarith

theorem edge_sum_affine (A : Finset ℕ) (c₁ c₂ : ℝ) :
    ∑ a ∈ A, (c₁ * (1 / (a : ℝ)) + c₂) =
      c₁ * ∑ a ∈ A, (1 : ℝ) / (a : ℝ) + (A.card : ℝ) * c₂ := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]

theorem edge_real_final (T K S X Y n η c : ℝ) (hK : 0 ≤ K) (hc : c ≤ S) (hS : 0 ≤ S)
    (hX : 1 ≤ X) (hn : 0 ≤ n) (hη : 0 ≤ η)
    (hT : T ≤ K * S * (2 * η * n + 2) + X * (2 * (K * S) + 2 * Y))
    (h2 : 4 * K * X ≤ η / 2 * n) (h3 : 2 * X * Y ≤ η * c / 2 * n) :
    T ≤ (2 * K + 1) * η * n * S := by
  have hKS : 0 ≤ K * S := mul_nonneg hK hS
  have e1 : 2 * (K * S) + 2 * (K * S) * X ≤ 4 * (K * S) * X := by nlinarith [mul_nonneg hKS (sub_nonneg.mpr hX)]
  have e2 : S * (4 * K * X) ≤ S * (η / 2 * n) := mul_le_mul_of_nonneg_left h2 hS
  have e3 : η * n * c ≤ η * n * S := mul_le_mul_of_nonneg_left hc (mul_nonneg hη hn)
  linarith

end

end KcRadWAsym.Loc
