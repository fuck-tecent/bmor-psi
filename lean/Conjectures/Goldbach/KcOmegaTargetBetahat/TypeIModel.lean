import Mathlib
import Main
import Conjectures.Goldbach.KcOmegaTargetBetahat.TypeIIChains
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.KcOmegaNestedWeightV2

/-! Unnormalized Type I comparison, model sum evaluation (`Phi c2`), link (`Tmid ↔ Phi c1`),
    and equivalence / disjointness / coverage of the nested multiplier sets `Mset` via
    `KcOmegaNestedWeightV2`. -/

namespace KcOmegaBH

open Complex Finset Filter
open scoped BigOperators Classical Topology

noncomputable section

/-! ### 1. Local Type I reindexing, per-`a` bounds, and prime AP interval estimates -/

private theorem reindex_inv (N a h g : ℕ) (hh : 0 < h) (hle : h * g ≤ N) (hd : a ∣ N - h * g) :
    (N - a * ((N - h * g) / a)) / h = g := by
  rw [Nat.mul_div_cancel' hd, Nat.sub_sub_self hle]
  exact Nat.mul_div_cancel_left g hh

private theorem reindex_core (N u v a h : ℕ) (c w : ℕ → ℂ) (hu : 1 ≤ u) (hv : v < N)
    (ha : 0 < a) (hh : 0 < h) :
    ∑ g ∈ Finset.Icc 1 N,
        (if (u ≤ h * g ∧ h * g ≤ v) ∧ a ∣ N - h * g then w g * c ((N - h * g) / a) else 0) =
      ∑ n ∈ Finset.Icc ((N - v + (a - 1)) / a) ((N - u) / a),
        (if h ∣ N - a * n then w ((N - a * n) / h) * c n else 0) := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun g => (N - h * g) / a) (fun n => (N - a * n) / h) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    rw [Finset.mem_filter, Finset.mem_Icc] at hg ⊢
    obtain ⟨n, hn⟩ := hg.2.2
    have hq : (N - h * g) / a = n := by rw [hn]; exact Nat.mul_div_cancel_left n ha
    have hback : N - a * n = h * g := by omega
    rw [hq]
    refine ⟨⟨(Nat.div_le_iff_le_mul_add_pred ha).mpr (by omega),
      (Nat.le_div_iff_mul_le ha).mpr (by rw [Nat.mul_comm]; omega)⟩, ?_⟩
    rw [hback]; exact Nat.dvd_mul_right h g
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    have hlo := (Nat.div_le_iff_le_mul_add_pred ha).mp hn.1.1
    have hhi := (Nat.le_div_iff_mul_le ha).mp hn.1.2
    rw [Nat.mul_comm n a] at hhi
    obtain ⟨g, hg⟩ := hn.2
    have hq : (N - a * n) / h = g := by rw [hg]; exact Nat.mul_div_cancel_left g hh
    have hg0 : 1 ≤ g := by
      by_contra h0; have : g = 0 := by omega
      rw [this, Nat.mul_zero] at hg; omega
    have hgle : g ≤ h * g := Nat.le_mul_of_pos_left g hh
    have hback : N - h * g = a * n := by omega
    rw [hq]
    refine ⟨⟨hg0, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
    rw [hback]; exact Nat.dvd_mul_right a n
  · intro g hg
    rw [Finset.mem_filter, Finset.mem_Icc] at hg
    exact reindex_inv N a h g hh (le_trans hg.2.1.2 (le_of_lt hv)) hg.2.2
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    have hhi := (Nat.le_div_iff_mul_le ha).mp hn.1.2
    rw [Nat.mul_comm n a] at hhi
    exact reindex_inv N h a n ha (le_trans hhi (Nat.sub_le N u)) hn.2
  · intro g hg
    rw [Finset.mem_filter, Finset.mem_Icc] at hg
    exact (congrArg (fun t => w t * c ((N - h * g) / a))
      (reindex_inv N a h g hh (le_trans hg.2.1.2 (le_of_lt hv)) hg.2.2)).symm

private theorem typeI_alg_sum (A D R : Finset ℕ) (κ : ℂ) (w1 : ℕ → ℂ) (w2 : ℕ → ℕ → ℂ)
    (s1 s1' s2 s2' : ℕ → ℕ → ℂ) :
    (∑ a ∈ A, ∑ d ∈ D, w1 d * s1 a d - ∑ a ∈ A, ∑ d ∈ D, ∑ l ∈ R, w2 d l * s2 a (d * l)) -
        κ * (∑ a ∈ A, ∑ d ∈ D, w1 d * s1' a d - ∑ a ∈ A, ∑ d ∈ D, ∑ l ∈ R, w2 d l * s2' a (d * l)) =
      ∑ a ∈ A, ((∑ d ∈ D, w1 d * (s1 a d - κ * s1' a d)) -
        ∑ d ∈ D, ∑ l ∈ R, w2 d l * (s2 a (d * l) - κ * s2' a (d * l))) := by
  have hX : ∀ a : ℕ, ∑ d ∈ D, w1 d * (s1 a d - κ * s1' a d) =
      (∑ d ∈ D, w1 d * s1 a d) - κ * ∑ d ∈ D, w1 d * s1' a d := fun a => by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hY : ∀ a : ℕ, ∑ d ∈ D, ∑ l ∈ R, w2 d l * (s2 a (d * l) - κ * s2' a (d * l)) =
      (∑ d ∈ D, ∑ l ∈ R, w2 d l * s2 a (d * l)) - κ * ∑ d ∈ D, ∑ l ∈ R, w2 d l * s2' a (d * l) := fun a => by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl (fun a _ => hX a),
    Finset.sum_congr rfl (fun a _ => hY a), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]; ring

private theorem typeI_per_a {ζ : ℝ} (η : ℝ) (N a : ℕ) (κ : ℂ) (E W : ℝ) (hN : 1 ≤ N) (ha : 1 ≤ a)
    (hE : 0 ≤ E) (hW : 0 ≤ W)
    (h1 : ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ (N : ℝ) ^ ((23 : ℝ) / 50) →
      (∀ p ∈ h.primeFactors, KcSieveInterior.zz ζ N < (p : ℝ)) →
      ‖KcSieveInterior.S1 ζ η N a h (KcSieveInterior.c1 N) - κ * KcSieveInterior.S1 ζ η N a h (KcSieveInterior.c2 N)‖ ≤
        (N : ℝ) / ((a : ℝ) * (h : ℝ)) * E + W)
    (h2 : ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ (N : ℝ) ^ ((23 : ℝ) / 50) →
      (∀ p ∈ h.primeFactors, KcSieveInterior.zz ζ N < (p : ℝ)) →
      ‖KcSieveInterior.S2 ζ η N a h (KcSieveInterior.c1 N) - κ * KcSieveInterior.S2 ζ η N a h (KcSieveInterior.c2 N)‖ ≤
        (N : ℝ) / ((a : ℝ) * (h : ℝ)) * E + W) :
    ‖(∑ d ∈ Finset.Icc 1 (KcSieveInterior.D0 N),
          KcSieveInterior.nu (KcSieveInterior.zz ζ N) d *
            (KcSieveInterior.S1 ζ η N a d (KcSieveInterior.c1 N) - κ * KcSieveInterior.S1 ζ η N a d (KcSieveInterior.c2 N))) -
        ∑ d ∈ Finset.Icc 1 (KcSieveInterior.D0 N), ∑ l ∈ Finset.Icc 1 (KcSieveInterior.R0 N),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) *
            KcSieveInterior.Rz (KcSieveInterior.zz ζ N) (d * l) *
            (KcSieveInterior.S2 ζ η N a (d * l) (KcSieveInterior.c1 N) - κ * KcSieveInterior.S2 ζ η N a (d * l) (KcSieveInterior.c2 N))‖ ≤
      1 / (a : ℝ) * ((N : ℝ) * E * ((1 + Real.log (N : ℝ)) + Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2)) +
        (N : ℝ) ^ ((3 : ℝ) / 50) * W * (1 + Real.log (N : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 5)) := by
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNr
  have hD : (KcSieveInterior.D0 N : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 50) := by
    unfold KcSieveInterior.D0 KcSieveInterior.U0; exact Nat.floor_le (Real.rpow_nonneg hN0.le _)
  have hR : (KcSieveInterior.R0 N : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 5) := by
    unfold KcSieveInterior.R0 KcSieveInterior.V0; exact Nat.floor_le (Real.rpow_nonneg hN0.le _)
  have hDN : (N : ℝ) ^ ((3 : ℝ) / 50) ≤ (N : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hNr (by norm_num)).trans_eq (Real.rpow_one _)
  have hRN : (N : ℝ) ^ ((2 : ℝ) / 5) ≤ (N : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hNr (by norm_num)).trans_eq (Real.rpow_one _)
  have hD23 : (N : ℝ) ^ ((3 : ℝ) / 50) ≤ (N : ℝ) ^ ((23 : ℝ) / 50) :=
    Real.rpow_le_rpow_of_exponent_le hNr (by norm_num)
  have hDR : (N : ℝ) ^ ((3 : ℝ) / 50) * (N : ℝ) ^ ((2 : ℝ) / 5) = (N : ℝ) ^ ((23 : ℝ) / 50) := by
    rw [← Real.rpow_add hN0]; norm_num
  have hharm : ∀ n : ℕ, (n : ℝ) ≤ (N : ℝ) → ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (N : ℝ) := by
    intro n hn
    have h := harmonic_le_one_add_log n
    simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
    have h1 : ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (d : ℝ) = ∑ d ∈ Finset.Icc 1 n, ((d : ℝ))⁻¹ :=
      Finset.sum_congr rfl fun _ _ => one_div _
    rw [h1]
    have h2 : Real.log (n : ℝ) ≤ Real.log (N : ℝ) := by
      rcases Nat.eq_zero_or_pos n with rfl | h0
      · simp [hL]
      · exact Real.log_le_log (by exact_mod_cast h0) hn
    linarith
  have hsum_le : ∀ (n : ℕ) (c W' Hb nb : ℝ), 0 ≤ c → 0 ≤ W' →
      ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (d : ℝ) ≤ Hb → (n : ℝ) ≤ nb →
      ∑ d ∈ Finset.Icc 1 n, (c * (1 / (d : ℝ)) + W') ≤ c * Hb + nb * W' := by
    intro n c W' Hb nb hc hW' hH hn
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    have := mul_le_mul_of_nonneg_left hH hc; have := mul_le_mul_of_nonneg_right hn hW'; linarith
  have hmoeb : ∀ d : ℕ, ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ≤ 1 := fun d => by
    rw [Complex.norm_intCast, ← Int.cast_abs]; exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  have hRz_le : ∀ n : ℕ, ‖KcSieveInterior.Rz (KcSieveInterior.zz ζ N) n‖ ≤ 1 := fun n => by
    unfold KcSieveInterior.Rz; split_ifs <;> simp
  have hfirst : ‖∑ d ∈ Finset.Icc 1 (KcSieveInterior.D0 N),
        KcSieveInterior.nu (KcSieveInterior.zz ζ N) d *
          (KcSieveInterior.S1 ζ η N a d (KcSieveInterior.c1 N) - κ * KcSieveInterior.S1 ζ η N a d (KcSieveInterior.c2 N))‖ ≤
      (N : ℝ) * E / (a : ℝ) * (1 + Real.log (N : ℝ)) + (N : ℝ) ^ ((3 : ℝ) / 50) * W := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ d ∈ Finset.Icc 1 (KcSieveInterior.D0 N), ((N : ℝ) * E / (a : ℝ) * (1 / (d : ℝ)) + W) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [Finset.mem_Icc] at hd
          by_cases hrough : ∀ p ∈ d.primeFactors, KcSieveInterior.zz ζ N < (p : ℝ)
          · have hnu1 : ‖KcSieveInterior.nu (KcSieveInterior.zz ζ N) d‖ ≤ 1 := by
              unfold KcSieveInterior.nu; rw [norm_mul]
              exact (mul_le_mul (hmoeb d) (hRz_le d) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
            have h3 := h1 d hd.1 (((by exact_mod_cast hd.2 : (d : ℝ) ≤ KcSieveInterior.D0 N).trans hD).trans hD23) hrough
            rw [norm_mul]
            exact ((mul_le_mul hnu1 h3 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)).trans_eq (by ring)
          · have h0 : KcSieveInterior.nu (KcSieveInterior.zz ζ N) d = 0 := by
              unfold KcSieveInterior.nu KcSieveInterior.Rz; rw [ite_eq_right hrough, mul_zero]
            rw [h0, zero_mul, norm_zero]; positivity
      _ ≤ _ := hsum_le (KcSieveInterior.D0 N) _ W (1 + Real.log (N : ℝ)) _ (by positivity) hW (hharm _ (hD.trans hDN)) hD
  have hsecond : ‖∑ d ∈ Finset.Icc 1 (KcSieveInterior.D0 N), ∑ l ∈ Finset.Icc 1 (KcSieveInterior.R0 N),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) *
          KcSieveInterior.Rz (KcSieveInterior.zz ζ N) (d * l) *
          (KcSieveInterior.S2 ζ η N a (d * l) (KcSieveInterior.c1 N) - κ * KcSieveInterior.S2 ζ η N a (d * l) (KcSieveInterior.c2 N))‖ ≤
      Real.log (N : ℝ) * ((N : ℝ) * E * (1 + Real.log (N : ℝ)) / (a : ℝ)) * (1 + Real.log (N : ℝ)) +
        (N : ℝ) ^ ((3 : ℝ) / 50) * (Real.log (N : ℝ) * ((N : ℝ) ^ ((2 : ℝ) / 5) * W)) := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ d ∈ Finset.Icc 1 (KcSieveInterior.D0 N),
            (Real.log (N : ℝ) * ((N : ℝ) * E * (1 + Real.log (N : ℝ)) / (a : ℝ)) * (1 / (d : ℝ)) +
              Real.log (N : ℝ) * ((N : ℝ) ^ ((2 : ℝ) / 5) * W)) := by
          refine Finset.sum_le_sum fun d hd => (norm_sum_le _ _).trans ?_
          rw [Finset.mem_Icc] at hd
          have hdD : (d : ℝ) ≤ (KcSieveInterior.D0 N : ℝ) := by exact_mod_cast hd.2
          calc _ ≤ ∑ l ∈ Finset.Icc 1 (KcSieveInterior.R0 N),
                  Real.log (N : ℝ) * ((N : ℝ) * E / ((a : ℝ) * (d : ℝ)) * (1 / (l : ℝ)) + W) := by
                refine Finset.sum_le_sum fun l hl => ?_
                rw [Finset.mem_Icc] at hl
                have hl0 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl.1
                have hlR : (l : ℝ) ≤ (KcSieveInterior.R0 N : ℝ) := by exact_mod_cast hl.2
                have hdl : ((d * l : ℕ) : ℝ) ≤ (N : ℝ) ^ ((23 : ℝ) / 50) := by
                  rw [Nat.cast_mul, ← hDR]
                  exact mul_le_mul (hdD.trans hD) (hlR.trans hR) hl0.le (Real.rpow_nonneg hN0.le _)
                by_cases hrough : ∀ p ∈ (d * l).primeFactors, KcSieveInterior.zz ζ N < (p : ℝ)
                · have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt l := ArithmeticFunction.vonMangoldt_nonneg
                  have hΛ : ArithmeticFunction.vonMangoldt l ≤ Real.log (N : ℝ) :=
                    ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hl0 ((hlR.trans hR).trans hRN))
                  have h3 := h2 (d * l) (Nat.mul_pos hd.1 hl.1) hdl hrough
                  rw [norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg hΛ0]
                  have hfac : ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ * ArithmeticFunction.vonMangoldt l *
                      ‖KcSieveInterior.Rz (KcSieveInterior.zz ζ N) (d * l)‖ ≤ Real.log (N : ℝ) := by
                    calc _ ≤ 1 * Real.log (N : ℝ) * 1 := mul_le_mul (mul_le_mul (hmoeb d) hΛ hΛ0 zero_le_one) (hRz_le _) (norm_nonneg _) (by linarith)
                      _ = Real.log (N : ℝ) := by ring
                  exact (mul_le_mul hfac h3 (norm_nonneg _) hL).trans_eq (by rw [Nat.cast_mul]; ring)
                · have h0 : KcSieveInterior.Rz (KcSieveInterior.zz ζ N) (d * l) = 0 := by
                    unfold KcSieveInterior.Rz; rw [ite_eq_right hrough]
                  rw [h0, mul_zero, zero_mul, norm_zero]; positivity
            _ = Real.log (N : ℝ) * ∑ l ∈ Finset.Icc 1 (KcSieveInterior.R0 N),
                  ((N : ℝ) * E / ((a : ℝ) * (d : ℝ)) * (1 / (l : ℝ)) + W) := (Finset.mul_sum _ _ _).symm
            _ ≤ _ := (mul_le_mul_of_nonneg_left (hsum_le (KcSieveInterior.R0 N) _ W (1 + Real.log (N : ℝ)) _
                  (by positivity) hW (hharm _ (hR.trans hRN)) hR) hL).trans_eq (by ring)
      _ ≤ _ := hsum_le (KcSieveInterior.D0 N) _ _ (1 + Real.log (N : ℝ)) _ (by positivity) (by positivity)
            (hharm _ (hD.trans hDN)) hD
  exact (norm_sub_le _ _).trans ((add_le_add hfirst hsecond).trans_eq (by ring))

private theorem vonMangoldt_nonprime_sum (X : ℕ) (hX : 2 ≤ X) :
    ∑ v ∈ (Finset.Icc 1 X).filter (fun v => ¬ v.Prime), ArithmeticFunction.vonMangoldt v ≤
      4 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have h1 := Chebyshev.psi_sub_theta_le hX1
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h1
  have hs : 0 ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) := mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hX1)
  refine le_trans (le_of_eq ?_) (le_trans h1 (by linarith))
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext v; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by omega, h2⟩, h3⟩

private theorem theta_ap_interval : ∃ C : ℝ, 0 < C ∧ ∀ (M r n₁ m X : ℕ), 0 < M → Nat.Coprime r M →
    n₁ ≤ m + 1 → m ≤ X → M ≤ X → 2 ≤ X →
    |(∑ q ∈ (Finset.Icc n₁ m).filter (fun q => q.Prime ∧ q % M = r % M), Real.log (q : ℝ)) -
        ((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient M : ℝ)| ≤
      C * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C₀, hC₀, hψ⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  have hinit : ∀ (M r y X : ℕ), 0 < M → Nat.Coprime r M → y ≤ X + 1 → M ≤ X → 2 ≤ X →
      |(∑ q ∈ (Finset.range y).filter (fun q => q.Prime ∧ q % M = r % M), Real.log (q : ℝ)) -
          (y : ℝ) / (Nat.totient M : ℝ)| ≤
        (9 * C₀ + 16) * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    intro M r y X hM hr hy hMX hX
    have hXr : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hs1 : 1 ≤ Real.sqrt (X : ℝ) := Real.one_le_sqrt.mpr (by linarith)
    have hl2 : (1 : ℝ) / 2 ≤ Real.log (X : ℝ) := by
      have h2 := Real.log_le_log (by norm_num) hXr; linarith [Real.log_two_gt_d9]
    have hφ : (1 : ℝ) ≤ (Nat.totient M : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM
    have hφ0 : (0 : ℝ) < (Nat.totient M : ℝ) := by linarith
    have hsmall : (2 : ℝ) ≤ (9 * C₀ + 16) * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ^ 2 := by
      have hsq : (1 / 4 : ℝ) ≤ Real.log (X : ℝ) ^ 2 := by nlinarith
      calc (2 : ℝ) ≤ (9 * C₀ + 16) * (1 * (1 / 4 : ℝ)) := by linarith
        _ ≤ (9 * C₀ + 16) * (Real.sqrt (X : ℝ) * Real.log (X : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hs1 hsq (by norm_num) (by linarith)) (by linarith)
        _ = (9 * C₀ + 16) * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ^ 2 := by ring
    rcases Nat.eq_zero_or_pos y with rfl | hy0
    · simp only [Finset.range_zero, Finset.filter_empty, Finset.sum_empty, Nat.cast_zero, zero_div, sub_zero, abs_zero]; linarith
    · obtain ⟨x, rfl⟩ : ∃ x, y = x + 1 := ⟨y - 1, by omega⟩
      have hxX : x ≤ X := by omega
      rw [show ((x + 1 : ℕ) : ℝ) / (Nat.totient M : ℝ) = (x : ℝ) / (Nat.totient M : ℝ) + 1 / (Nat.totient M : ℝ) by push_cast; ring]
      have hinv1 : 1 / (Nat.totient M : ℝ) ≤ 1 := (div_le_one hφ0).mpr hφ
      rcases Nat.lt_or_ge x 2 with hx2 | hx2
      · have hzero : ∑ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ q % M = r % M), Real.log (q : ℝ) = 0 :=
          Finset.sum_eq_zero fun q hq => by
            obtain ⟨hq1, hq2, -⟩ := Finset.mem_filter.mp hq
            have := hq2.two_le; have := Finset.mem_range.mp hq1; omega
        have hx1' : (x : ℝ) ≤ 1 := by exact_mod_cast (show x ≤ 1 by omega)
        have hx1 : (x : ℝ) / (Nat.totient M : ℝ) ≤ 1 := (div_le_one hφ0).mpr (by linarith)
        rw [hzero, abs_le]; constructor <;> linarith [div_nonneg (Nat.cast_nonneg x) hφ0.le, div_nonneg zero_le_one hφ0.le]
      · have h1 := hψ M r x hM hr hx2
        have hsplit := Finset.sum_filter_add_sum_filter_not ((Finset.range (x + 1)).filter (fun k => k % M = r % M)) Nat.Prime
          (fun k => ArithmeticFunction.vonMangoldt k)
        have hpr : ∑ k ∈ ((Finset.range (x + 1)).filter (fun k => k % M = r % M)).filter Nat.Prime, ArithmeticFunction.vonMangoldt k =
            ∑ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ q % M = r % M), Real.log (q : ℝ) :=
          Finset.sum_congr (by ext k; simp only [Finset.mem_filter]; tauto)
            (fun q hq => ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hq).2.1)
        have hnp_nn : 0 ≤ ∑ k ∈ ((Finset.range (x + 1)).filter (fun k => k % M = r % M)).filter (fun k => ¬ k.Prime),
            ArithmeticFunction.vonMangoldt k := Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
        have hnp_le : ∑ k ∈ ((Finset.range (x + 1)).filter (fun k => k % M = r % M)).filter (fun k => ¬ k.Prime),
            ArithmeticFunction.vonMangoldt k ≤ 4 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) := by
          have hsub : ((Finset.range (x + 1)).filter (fun k => k % M = r % M)).filter (fun k => ¬ k.Prime) ⊆
              insert 0 ((Finset.Icc 1 x).filter (fun v => ¬ v.Prime)) := fun k hk => by
            obtain ⟨hk1, hk3⟩ := Finset.mem_filter.mp hk
            have hkx := Finset.mem_range.mp (Finset.mem_filter.mp hk1).1
            rcases Nat.eq_zero_or_pos k with rfl | h0
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h0, by omega⟩, hk3⟩)
          have h0 : (0 : ℕ) ∉ (Finset.Icc 1 x).filter (fun v => ¬ v.Prime) := fun h => by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1; omega
          refine ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg).trans_eq
            (by rw [Finset.sum_insert h0, ArithmeticFunction.map_zero, zero_add])).trans (vonMangoldt_nonprime_sum x hx2)
        have hxr : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx2
        have hprod2 : 2 * (M : ℝ) * (x : ℝ) ≤ (X : ℝ) ^ 3 := by
          have hMX' : (M : ℝ) ≤ (X : ℝ) := by exact_mod_cast hMX
          have hxX' : (x : ℝ) ≤ (X : ℝ) := by exact_mod_cast hxX
          calc 2 * (M : ℝ) * (x : ℝ) ≤ (X : ℝ) * (X : ℝ) * (X : ℝ) :=
                mul_le_mul (mul_le_mul hXr hMX' (Nat.cast_nonneg M) (by linarith)) hxX' (Nat.cast_nonneg x) (by positivity)
            _ = (X : ℝ) ^ 3 := by ring
        have hlg : Real.log (2 * (M : ℝ) * (x : ℝ)) ≤ 3 * Real.log (X : ℝ) := by
          have h := Real.log_le_log (by positivity) hprod2
          rw [Real.log_pow, show ((3 : ℕ) : ℝ) = 3 by norm_num] at h; exact h
        have hlg0 : 0 ≤ Real.log (2 * (M : ℝ) * (x : ℝ)) := Real.log_nonneg (by
          have hMr : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
          nlinarith)
        have hsx : Real.sqrt (x : ℝ) ≤ Real.sqrt (X : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hxX)
        have hlx : Real.log (x : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log (by linarith) (by exact_mod_cast hxX)
        have hlx0 : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by linarith)
        have hB1 : C₀ * Real.sqrt (x : ℝ) * Real.log (2 * (M : ℝ) * (x : ℝ)) ^ 2 ≤
            9 * C₀ * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ^ 2 := by
          have ha : Real.sqrt (x : ℝ) * Real.log (2 * (M : ℝ) * (x : ℝ)) ^ 2 ≤
              Real.sqrt (X : ℝ) * (3 * Real.log (X : ℝ)) ^ 2 :=
            mul_le_mul hsx (pow_le_pow_left₀ hlg0 hlg 2) (sq_nonneg _) (Real.sqrt_nonneg _)
          nlinarith
        have hB2 : 4 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) + 1 ≤
            16 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ^ 2 := by
          have ha : Real.sqrt (x : ℝ) * Real.log (x : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
            mul_le_mul_of_nonneg_right hsx hlx0 |>.trans (mul_le_mul_of_nonneg_left hlx (Real.sqrt_nonneg _))
          have hb : Real.log (X : ℝ) ≤ 2 * Real.log (X : ℝ) ^ 2 := by nlinarith
          have hc : (1 : ℝ) ≤ 4 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ^ 2 := by nlinarith
          nlinarith
        obtain ⟨h1l, h1u⟩ := abs_le.mp h1
        rw [abs_le]; constructor <;> linarith [div_nonneg zero_le_one hφ0.le]
  refine ⟨2 * (9 * C₀ + 16), by positivity, fun M r n₁ m X hM hr hn hm hMX hX => ?_⟩
  have h1 := hinit M r (m + 1) X hM hr (by omega) hMX hX
  have h2 := hinit M r n₁ X hM hr (by omega) hMX hX
  have hsplit : ∑ q ∈ (Finset.Icc n₁ m).filter (fun q => q.Prime ∧ q % M = r % M), Real.log (q : ℝ) =
      (∑ q ∈ (Finset.range (m + 1)).filter (fun q => q.Prime ∧ q % M = r % M), Real.log (q : ℝ)) -
      ∑ q ∈ (Finset.range n₁).filter (fun q => q.Prime ∧ q % M = r % M), Real.log (q : ℝ) := by
    have hIcc : Finset.Icc n₁ m = Finset.Ico n₁ (m + 1) := by ext q; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    have h3 := Finset.sum_range_add_sum_Ico (fun q => if q.Prime ∧ q % M = r % M then Real.log (q : ℝ) else 0) hn
    rw [hIcc]; simp only [Finset.sum_filter]; linarith
  rw [hsplit, Nat.cast_sub hn, sub_div]
  obtain ⟨h1l, h1u⟩ := abs_le.mp h1
  obtain ⟨h2l, h2u⟩ := abs_le.mp h2
  rw [abs_le]; constructor <;> linarith

/-! ### 2. Unnormalized `MGood` interface: Type I, `Phi c2`, and `link_M` -/

structure MGood (ζ B : ℝ) (N r : ℕ) (M : Finset ℕ) : Prop where
  pos : ∀ a ∈ M, 1 ≤ a
  le_N : ∀ a ∈ M, a ≤ N
  sqf : ∀ a ∈ M, Squarefree a
  card_pf : ∀ a ∈ M, a.primeFactors.card = r
  cop : ∀ a ∈ M, Nat.Coprime a N
  pf_lo : ∀ a ∈ M, ∀ p ∈ a.primeFactors, (Real.log (N : ℝ)) ^ B < (p : ℝ)
  pf_hi : ∀ a ∈ M, ∀ p ∈ a.primeFactors, (p : ℝ) ≤ KcSieveInterior.zz ζ N
  card_le : (M.card : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100)
  sum_inv_le : (∑ a ∈ M, (1 : ℝ) / (a : ℝ)) ≤ (2 * Real.log (Real.log (N : ℝ))) ^ r

def FcM (η : ℝ) (N : ℕ) (M : Finset ℕ) (c : ℕ → ℂ) (v : ℕ) : ℂ :=
  if KcSieveInterior.u0 η N ≤ v ∧ v ≤ KcSieveInterior.v0 η N then
    ∑ a ∈ M.filter (fun a => a ∣ N - v), c ((N - v) / a)
  else 0

def TmidM (η : ℝ) (N : ℕ) (M : Finset ℕ) : ℝ :=
  ∑ a ∈ M, ∑ p ∈ (Finset.Icc (KcSieveInterior.u0 η N) (KcSieveInterior.v0 η N)).filter
    (fun p => p.Prime ∧ a ∣ N - p ∧ ((N - p) / a).Prime),
    Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)

private theorem reindex_FcM (η : ℝ) (N : ℕ) (M : Finset ℕ) (c : ℕ → ℂ) (x : ℂ) (m : ℕ) :
    x * FcM η N M c m = ∑ a ∈ M,
      (if (KcSieveInterior.u0 η N ≤ m ∧ m ≤ KcSieveInterior.v0 η N) ∧ a ∣ N - m then
        x * c ((N - m) / a) else 0) := by
  unfold FcM; rw [Finset.sum_filter]
  by_cases hm : KcSieveInterior.u0 η N ≤ m ∧ m ≤ KcSieveInterior.v0 η N
  · rw [ite_eq_left hm, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hd : a ∣ N - m
    · rw [ite_eq_left hd, ite_eq_left ⟨hm, hd⟩]
    · rw [ite_eq_right hd, ite_eq_right (fun h => hd h.2), mul_zero]
  · rw [ite_eq_right hm, mul_zero]; symm
    exact Finset.sum_eq_zero fun a _ => ite_eq_right (fun h => hm h.1)

private theorem T1_reindex_M (ζ η : ℝ) (N : ℕ) (M : Finset ℕ) (c : ℕ → ℂ)
    (hpos : ∀ a ∈ M, 1 ≤ a) (hu : 1 ≤ KcSieveInterior.u0 η N) (hv : KcSieveInterior.v0 η N < N) :
    KcSieveInterior.T1 ζ N (FcM η N M c) =
      ∑ a ∈ M, ∑ d ∈ Finset.Icc 1 (KcSieveInterior.D0 N),
        KcSieveInterior.nu (KcSieveInterior.zz ζ N) d * KcSieveInterior.S1 ζ η N a d c := by
  unfold KcSieveInterior.T1 KcSieveInterior.S1
  have h1 : ∀ d ∈ Finset.Icc 1 (KcSieveInterior.D0 N),
      ∑ g ∈ Finset.Icc 1 N, KcSieveInterior.nu (KcSieveInterior.zz ζ N) d *
        KcSieveInterior.Rz (KcSieveInterior.zz ζ N) g * ((Real.log (g : ℝ)) : ℂ) * FcM η N M c (d * g) =
      ∑ a ∈ M, KcSieveInterior.nu (KcSieveInterior.zz ζ N) d *
        ∑ n ∈ Finset.Icc (KcSieveInterior.nlo η N a) (KcSieveInterior.nhi η N a),
          if d ∣ N - a * n then
            KcSieveInterior.Rz (KcSieveInterior.zz ζ N) ((N - a * n) / d) *
              ((Real.log (((N - a * n) / d : ℕ) : ℝ)) : ℂ) * c n else 0 := by
    intro d hd
    have hd1 : 0 < d := (Finset.mem_Icc.mp hd).1
    have hstep : ∑ g ∈ Finset.Icc 1 N, KcSieveInterior.nu (KcSieveInterior.zz ζ N) d *
        KcSieveInterior.Rz (KcSieveInterior.zz ζ N) g * ((Real.log (g : ℝ)) : ℂ) * FcM η N M c (d * g) =
      ∑ a ∈ M, KcSieveInterior.nu (KcSieveInterior.zz ζ N) d *
        ∑ g ∈ Finset.Icc 1 N,
          if (KcSieveInterior.u0 η N ≤ d * g ∧ d * g ≤ KcSieveInterior.v0 η N) ∧ a ∣ N - d * g then
            (KcSieveInterior.Rz (KcSieveInterior.zz ζ N) g * ((Real.log (g : ℝ)) : ℂ)) * c ((N - d * g) / a) else 0 := by
      simp_rw [reindex_FcM η N M c]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => ?_; split_ifs <;> ring
    rw [hstep]; refine Finset.sum_congr rfl fun a ha => ?_; congr 1
    exact reindex_core N (KcSieveInterior.u0 η N) (KcSieveInterior.v0 η N) a d c
      (fun g => KcSieveInterior.Rz (KcSieveInterior.zz ζ N) g * ((Real.log (g : ℝ)) : ℂ)) hu hv (hpos a ha) hd1
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]

private theorem T2_reindex_M (ζ η : ℝ) (N : ℕ) (M : Finset ℕ) (c : ℕ → ℂ)
    (hpos : ∀ a ∈ M, 1 ≤ a) (hu : 1 ≤ KcSieveInterior.u0 η N) (hv : KcSieveInterior.v0 η N < N) :
    KcSieveInterior.T2 ζ N (FcM η N M c) =
      ∑ a ∈ M, ∑ d ∈ Finset.Icc 1 (KcSieveInterior.D0 N), ∑ l ∈ Finset.Icc 1 (KcSieveInterior.R0 N),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) *
          KcSieveInterior.Rz (KcSieveInterior.zz ζ N) (d * l) * KcSieveInterior.S2 ζ η N a (d * l) c := by
  unfold KcSieveInterior.T2 KcSieveInterior.S2
  have hswap1 : ∀ d ∈ Finset.Icc 1 (KcSieveInterior.D0 N),
      ∑ l ∈ Finset.Icc 1 (KcSieveInterior.R0 N), ∑ g ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) *
          KcSieveInterior.Rz (KcSieveInterior.zz ζ N) (d * l) *
          KcSieveInterior.Rz (KcSieveInterior.zz ζ N) g * FcM η N M c (d * l * g) =
      ∑ a ∈ M, ∑ l ∈ Finset.Icc 1 (KcSieveInterior.R0 N),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) *
          KcSieveInterior.Rz (KcSieveInterior.zz ζ N) (d * l) *
          ∑ n ∈ Finset.Icc (KcSieveInterior.nlo η N a) (KcSieveInterior.nhi η N a),
            if d * l ∣ N - a * n then KcSieveInterior.Rz (KcSieveInterior.zz ζ N) ((N - a * n) / (d * l)) * c n else 0 := by
    intro d hd
    have hinner : ∀ l ∈ Finset.Icc 1 (KcSieveInterior.R0 N),
        ∑ g ∈ Finset.Icc 1 N,
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) *
            KcSieveInterior.Rz (KcSieveInterior.zz ζ N) (d * l) *
            KcSieveInterior.Rz (KcSieveInterior.zz ζ N) g * FcM η N M c (d * l * g) =
        ∑ a ∈ M, ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) *
          KcSieveInterior.Rz (KcSieveInterior.zz ζ N) (d * l) *
          ∑ n ∈ Finset.Icc (KcSieveInterior.nlo η N a) (KcSieveInterior.nhi η N a),
            if d * l ∣ N - a * n then KcSieveInterior.Rz (KcSieveInterior.zz ζ N) ((N - a * n) / (d * l)) * c n else 0 := by
      intro l hl
      have hdl : 0 < d * l := Nat.mul_pos (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hl).1
      have hstep : ∑ g ∈ Finset.Icc 1 N,
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) *
            KcSieveInterior.Rz (KcSieveInterior.zz ζ N) (d * l) *
            KcSieveInterior.Rz (KcSieveInterior.zz ζ N) g * FcM η N M c (d * l * g) =
        ∑ a ∈ M, ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) *
          KcSieveInterior.Rz (KcSieveInterior.zz ζ N) (d * l) *
          ∑ g ∈ Finset.Icc 1 N,
            if (KcSieveInterior.u0 η N ≤ d * l * g ∧ d * l * g ≤ KcSieveInterior.v0 η N) ∧ a ∣ N - d * l * g then
              KcSieveInterior.Rz (KcSieveInterior.zz ζ N) g * c ((N - d * l * g) / a) else 0 := by
        simp_rw [reindex_FcM η N M c]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => ?_; split_ifs <;> ring
      rw [hstep]; refine Finset.sum_congr rfl fun a ha => ?_; congr 1
      exact reindex_core N (KcSieveInterior.u0 η N) (KcSieveInterior.v0 η N) a (d * l) c
        (fun g => KcSieveInterior.Rz (KcSieveInterior.zz ζ N) g) hu hv (hpos a ha) hdl
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  rw [Finset.sum_congr rfl hswap1, Finset.sum_comm]

private theorem compare_density_M {ζ B : ℝ} {N r : ℕ} {M : Finset ℕ} (hM : MGood ζ B N r M) (a : ℕ) (ha : a ∈ M) :
    KcSieveInterior.kappa ζ N * KcSieveInterior.V2 ζ N a =
      KcSieveInterior.V1 ζ N a * ∏ l ∈ a.primeFactors, KcSieveInterior.tw l := by
  have hsub : a.primeFactors ⊆ KcSieveInterior.PN ζ N := fun l hl => by
    obtain ⟨hlp, hla, _⟩ := Nat.mem_primeFactors.mp hl
    exact (KcSieveInterior.compare_mem_PN N l).mpr
      ⟨hlp, fun hlN => Nat.not_coprime_of_dvd_of_dvd hlp.one_lt hla hlN (hM.cop a ha), hM.pf_hi a ha l hl⟩
  have hPA : KcSieveInterior.PA ζ N a = KcSieveInterior.PN ζ N \ a.primeFactors := by
    ext l; simp only [Finset.mem_sdiff, KcSieveInterior.compare_mem_PA, KcSieveInterior.compare_mem_PN, Nat.mem_primeFactors, ne_eq]
    have ha0 : a ≠ 0 := by have := hM.pos a ha; omega
    tauto
  have h1 : (∏ l ∈ N.primeFactors, ((l : ℝ) / ((l : ℝ) - 1))) * (∏ l ∈ N.primeFactors, (1 - 1 / (l : ℝ))) = 1 := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_eq_one fun l hl => ?_
    have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hl).two_le
    have hl0 : (l : ℝ) ≠ 0 := by linarith
    have hl1 : (l : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have h2 : (∏ l ∈ KcSieveInterior.PA ζ N a, KcSieveInterior.tw l) *
      ∏ l ∈ a.primeFactors, KcSieveInterior.tw l = ∏ l ∈ KcSieveInterior.PN ζ N, KcSieveInterior.tw l := by
    rw [hPA]; exact Finset.prod_sdiff hsub
  have h3 : (∏ l ∈ KcSieveInterior.PA ζ N a, KcSieveInterior.tw l) *
      ∏ l ∈ KcSieveInterior.PA ζ N a, (1 - 1 / (l : ℝ)) = KcSieveInterior.V1 ζ N a := by
    unfold KcSieveInterior.V1; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l hl => ?_
    have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast ((KcSieveInterior.compare_mem_PA N a l).mp hl).1.two_le
    have hl0 : (l : ℝ) ≠ 0 := by linarith
    have hl1 : (l : ℝ) - 1 ≠ 0 := by linarith
    unfold KcSieveInterior.tw; field_simp; ring
  have alg : ∀ X T R Y W : ℝ, R * W = 1 → (X * T * R) * (Y * W) = (X * Y) * T :=
    fun X T R Y W hRW => by linear_combination (X * T * Y) * hRW
  unfold KcSieveInterior.kappa KcSieveInterior.V2
  rw [← h2, ← h3]; exact alg _ _ _ _ _ h1

private theorem compare_T_bounds_M {ζ B : ℝ} {N r : ℕ} {M : Finset ℕ} (hN : Even N) (hM : MGood ζ B N r M)
    (a : ℕ) (ha : a ∈ M) (hy2 : 2 ≤ (Real.log (N : ℝ)) ^ B) :
    1 - (r : ℝ) / ((Real.log (N : ℝ)) ^ B - 1) ^ 2 ≤ ∏ l ∈ a.primeFactors, KcSieveInterior.tw l ∧
      ∏ l ∈ a.primeFactors, KcSieveInterior.tw l ≤ 1 := by
  let y₀ : ℝ := (Real.log (N : ℝ)) ^ B
  have hl3 : ∀ l ∈ a.primeFactors, 3 ≤ l := fun l hl => by
    obtain ⟨hlp, hla, -⟩ := Nat.mem_primeFactors.mp hl
    exact KcSieveInterior.compare_three_le N l hN hlp (fun hlN => Nat.not_coprime_of_dvd_of_dvd hlp.one_lt hla hlN (hM.cop a ha))
  have hpos : (0 : ℝ) < (y₀ - 1) ^ 2 := pow_pos (by linarith) 2
  have hx : ∀ l ∈ a.primeFactors, 1 / ((l : ℝ) - 1) ^ 2 ≤ 1 / (y₀ - 1) ^ 2 := fun l hl =>
    one_div_le_one_div_of_le hpos (pow_le_pow_left₀ (by linarith) (by linarith [hM.pf_lo a ha l hl]) 2)
  constructor
  · have h1 := KcSieveInterior.compare_prod_one_sub_ge a.primeFactors (fun l => 1 / ((l : ℝ) - 1) ^ 2)
      (fun _ _ => by positivity)
      (fun l hl => by have h4 := (KcSieveInterior.compare_tw_bounds l (hl3 l hl)).1; unfold KcSieveInterior.tw at h4; linarith)
    have h2 : ∑ l ∈ a.primeFactors, 1 / ((l : ℝ) - 1) ^ 2 ≤ (r : ℝ) / (y₀ - 1) ^ 2 := by
      calc _ ≤ ∑ _l ∈ a.primeFactors, 1 / (y₀ - 1) ^ 2 := Finset.sum_le_sum hx
        _ = (r : ℝ) / (y₀ - 1) ^ 2 := by rw [Finset.sum_const, hM.card_pf a ha, nsmul_eq_mul, mul_one_div]
    have h3 : ∏ l ∈ a.primeFactors, KcSieveInterior.tw l = ∏ l ∈ a.primeFactors, (1 - 1 / ((l : ℝ) - 1) ^ 2) :=
      Finset.prod_congr rfl fun _ _ => rfl
    rw [h3]; linarith
  · exact Finset.prod_le_one₀ (fun l hl => (KcSieveInterior.compare_tw_bounds l (hl3 l hl)).1)
      (fun l hl => (KcSieveInterior.compare_tw_bounds l (hl3 l hl)).2)

private theorem typeI_main_M_dom {B : ℝ} (hB : 12 ≤ B) (r : ℕ) :
    ∃ N₆ : ℕ, ∀ N : ℕ, N₆ ≤ N →
      (2 * (r : ℝ) + 2) * Real.log (N : ℝ) ^ 10 ≤ Real.log (N : ℝ) ^ B ∧
      (2 * Real.log (Real.log (N : ℝ))) ^ r * (Real.log (N : ℝ) ^ (-(20 : ℝ)) *
        ((1 + Real.log (N : ℝ)) + Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2)) ≤
        (1 / 2 : ℝ) * Real.log (N : ℝ) ^ (-(10 : ℝ)) ∧
      (N : ℝ) ^ ((1 : ℝ) / 100) * ((N : ℝ) ^ ((3 : ℝ) / 50) * (N : ℝ) ^ ((13 : ℝ) / 25) *
        (1 + Real.log (N : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 5))) ≤ (1 / 2 : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ (-(10 : ℝ)) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hBpow : ∀ᶠ N : ℕ in atTop, (2 * (r : ℝ) + 2) * Real.log (N : ℝ) ^ 10 ≤ Real.log (N : ℝ) ^ B := by
    filter_upwards [(tendsto_rpow_atTop (show (0 : ℝ) < B - 10 by linarith)).comp hlog |>.eventually (eventually_ge_atTop (2 * (r : ℝ) + 2)),
      hlog.eventually (eventually_gt_atTop (1 : ℝ))] with N h1 hL1
    have hL0 : 0 < Real.log (N : ℝ) := by linarith
    calc (2 * (r : ℝ) + 2) * Real.log (N : ℝ) ^ 10
        ≤ Real.log (N : ℝ) ^ (B - 10) * Real.log (N : ℝ) ^ (10 : ℝ) := by
          rw [show Real.log (N : ℝ) ^ (10 : ℝ) = Real.log (N : ℝ) ^ (10 : ℕ) from Real.rpow_natCast _ 10]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Real.log (N : ℝ) ^ B := by rw [← Real.rpow_add hL0]; congr 1; ring
  have hdom : ∀ᶠ N : ℕ in atTop,
      (2 * Real.log (Real.log (N : ℝ))) ^ r * (Real.log (N : ℝ) ^ (-(20 : ℝ)) *
        ((1 + Real.log (N : ℝ)) + Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2)) ≤
        (1 / 2 : ℝ) * Real.log (N : ℝ) ^ (-(10 : ℝ)) ∧
      (N : ℝ) ^ ((1 : ℝ) / 100) * ((N : ℝ) ^ ((3 : ℝ) / 50) * (N : ℝ) ^ ((13 : ℝ) / 25) *
        (1 + Real.log (N : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 5))) ≤ (1 / 2 : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ (-(10 : ℝ)) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (r : ℝ) (by norm_num : (0 : ℝ) < 7)).bound
      (show (0 : ℝ) < 1 / (12 * (2 : ℝ) ^ r + 1) by positivity)
    have h2 := (isLittleO_log_rpow_rpow_atTop (11 : ℝ) (by norm_num : (0 : ℝ) < 1 / 100)).bound
      (show (0 : ℝ) < 1 / 5 by norm_num)
    filter_upwards [hlog.eventually h1, (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop).eventually h2,
      hlog.eventually (eventually_ge_atTop (2 : ℝ)), eventually_ge_atTop (1 : ℕ)] with N hb1 hb2 hL2 hN1
    have hL0 : 0 < Real.log (N : ℝ) := by linarith
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hll0 : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg (by linarith)
    constructor
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg hll0 _), Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _), Real.rpow_natCast] at hb1
      have hK1 : 12 * (2 * Real.log (Real.log (N : ℝ))) ^ r ≤ Real.log (N : ℝ) ^ (7 : ℝ) := by
        have hpos : 0 < 12 * (2 : ℝ) ^ r + 1 := by positivity
        have h' := mul_le_mul_of_nonneg_left hb1 hpos.le
        rw [← mul_assoc, mul_one_div_cancel hpos.ne', one_mul] at h'
        rw [mul_pow]; nlinarith [pow_nonneg hll0 r]
      have hpoly : (1 + Real.log (N : ℝ)) + Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 ≤ 6 * Real.log (N : ℝ) ^ 3 := by
        have hLsq : 4 ≤ Real.log (N : ℝ) ^ 2 := by nlinarith
        have hLcb : 2 * Real.log (N : ℝ) ^ 2 ≤ Real.log (N : ℝ) ^ 3 := by nlinarith
        have h1L : 1 + Real.log (N : ℝ) ≤ (3 / 2 : ℝ) * Real.log (N : ℝ) := by linarith
        have h1L2 : (1 + Real.log (N : ℝ)) ^ 2 ≤ (9 / 4 : ℝ) * Real.log (N : ℝ) ^ 2 := by nlinarith
        have hL1L2 : Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 ≤ (9 / 4 : ℝ) * Real.log (N : ℝ) ^ 3 := by
          have := mul_le_mul_of_nonneg_left h1L2 hL0.le; linarith [show Real.log (N : ℝ) * ((9 / 4 : ℝ) * Real.log (N : ℝ) ^ 2) = (9 / 4 : ℝ) * Real.log (N : ℝ) ^ 3 by ring]
        nlinarith
      have hpow : Real.log (N : ℝ) ^ (7 : ℝ) * Real.log (N : ℝ) ^ 3 * Real.log (N : ℝ) ^ (-(20 : ℝ)) = Real.log (N : ℝ) ^ (-(10 : ℝ)) := by
        rw [← Real.rpow_natCast (Real.log (N : ℝ)) 3, ← Real.rpow_add hL0, ← Real.rpow_add hL0]; congr 1; norm_num
      calc _ ≤ (2 * Real.log (Real.log (N : ℝ))) ^ r * (Real.log (N : ℝ) ^ (-(20 : ℝ)) * (6 * Real.log (N : ℝ) ^ 3)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpoly (Real.rpow_nonneg hL0.le _)) (by positivity)
        _ = (1 / 2 : ℝ) * (12 * (2 * Real.log (Real.log (N : ℝ))) ^ r) * Real.log (N : ℝ) ^ 3 * Real.log (N : ℝ) ^ (-(20 : ℝ)) := by ring
        _ ≤ (1 / 2 : ℝ) * Real.log (N : ℝ) ^ (7 : ℝ) * Real.log (N : ℝ) ^ 3 * Real.log (N : ℝ) ^ (-(20 : ℝ)) := by
            gcongr
        _ = (1 / 2 : ℝ) * Real.log (N : ℝ) ^ (-(10 : ℝ)) := by rw [mul_assoc, mul_assoc, ← mul_assoc (Real.log (N : ℝ) ^ (7 : ℝ)), hpow]
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _), Real.norm_of_nonneg (Real.rpow_nonneg hN0.le _)] at hb2
      have hL11 : 4 * Real.log (N : ℝ) ^ (11 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := by
        have h' := (mul_le_mul_of_nonneg_left hb2 (by norm_num : (0 : ℝ) ≤ 5)).trans_eq (by ring)
        linarith [Real.rpow_nonneg hL0.le (11 : ℝ)]
      have h140 : 1 ≤ Real.log (N : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 5) := by
        have : (1 : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 5) := Real.one_le_rpow (by exact_mod_cast hN1) (by norm_num)
        nlinarith
      have hNpow : (N : ℝ) ^ ((1 : ℝ) / 100) * ((N : ℝ) ^ ((3 : ℝ) / 50) * (N : ℝ) ^ ((13 : ℝ) / 25) * (N : ℝ) ^ ((2 : ℝ) / 5)) *
          (N : ℝ) ^ ((1 : ℝ) / 100) = (N : ℝ) := by
        rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
        norm_num
      have hLcancel : Real.log (N : ℝ) ^ (11 : ℝ) * Real.log (N : ℝ) ^ (-(10 : ℝ)) = Real.log (N : ℝ) := by
        rw [← Real.rpow_add hL0, show (11 : ℝ) + -(10 : ℝ) = 1 by norm_num, Real.rpow_one]
      calc _ ≤ (N : ℝ) ^ ((1 : ℝ) / 100) * ((N : ℝ) ^ ((3 : ℝ) / 50) * (N : ℝ) ^ ((13 : ℝ) / 25) * (2 * (Real.log (N : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 5)))) := by
            gcongr; linarith
        _ = (1 / 2 : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 100) * ((N : ℝ) ^ ((3 : ℝ) / 50) * (N : ℝ) ^ ((13 : ℝ) / 25) * (N : ℝ) ^ ((2 : ℝ) / 5))) *
            (4 * Real.log (N : ℝ) ^ (11 : ℝ)) * Real.log (N : ℝ) ^ (-(10 : ℝ)) := by
            calc _ = 2 * ((N : ℝ) ^ ((1 : ℝ) / 100) * ((N : ℝ) ^ ((3 : ℝ) / 50) * (N : ℝ) ^ ((13 : ℝ) / 25) * (N : ℝ) ^ ((2 : ℝ) / 5))) *
                    Real.log (N : ℝ) := by ring
              _ = 2 * ((N : ℝ) ^ ((1 : ℝ) / 100) * ((N : ℝ) ^ ((3 : ℝ) / 50) * (N : ℝ) ^ ((13 : ℝ) / 25) * (N : ℝ) ^ ((2 : ℝ) / 5))) *
                    (Real.log (N : ℝ) ^ (11 : ℝ) * Real.log (N : ℝ) ^ (-(10 : ℝ))) := by rw [hLcancel]
              _ = _ := by ring
        _ ≤ (1 / 2 : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 100) * ((N : ℝ) ^ ((3 : ℝ) / 50) * (N : ℝ) ^ ((13 : ℝ) / 25) * (N : ℝ) ^ ((2 : ℝ) / 5))) *
            (N : ℝ) ^ ((1 : ℝ) / 100) * Real.log (N : ℝ) ^ (-(10 : ℝ)) := by gcongr
        _ = (1 / 2 : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 100) * ((N : ℝ) ^ ((3 : ℝ) / 50) * (N : ℝ) ^ ((13 : ℝ) / 25) * (N : ℝ) ^ ((2 : ℝ) / 5)) *
            (N : ℝ) ^ ((1 : ℝ) / 100)) * Real.log (N : ℝ) ^ (-(10 : ℝ)) := by ring
        _ = (1 / 2 : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ (-(10 : ℝ)) := by rw [hNpow]
  exact eventually_atTop.mp (hBpow.and hdom)

theorem typeI_main_M {ζ B : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hB : 12 ≤ B) (r : ℕ) (η : ℝ)
    (hη : 0 < η) (hη4 : η ≤ 1 / 4) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∀ M : Finset ℕ, MGood ζ B N r M →
      ‖(KcSieveInterior.T1 ζ N (FcM η N M (KcSieveInterior.c1 N)) -
          KcSieveInterior.T2 ζ N (FcM η N M (KcSieveInterior.c1 N))) -
          ((KcSieveInterior.kappa ζ N / Real.log (N : ℝ) : ℝ) : ℂ) *
            (KcSieveInterior.T1 ζ N (FcM η N M (KcSieveInterior.c2 N)) -
              KcSieveInterior.T2 ζ N (FcM η N M (KcSieveInterior.c2 N)))‖ ≤
        (N : ℝ) * Real.log (N : ℝ) ^ (-(10 : ℝ)) := by
  obtain ⟨C, hC, hAP⟩ := theta_ap_interval
  obtain ⟨N₁, hN₁⟩ := KcSieveInterior.eventually_sieveP (ζ := ζ) hζ0 hζ1 22 C hC.le hAP
  obtain ⟨N₂, hN₂⟩ := KcSieveInterior.eventually_sieveM (ζ := ζ) hζ0 hζ1 (ν := 1 / 50) (by norm_num) 22
  obtain ⟨N₃, hN₃⟩ := KcSieveInterior.compare_ev_log_ge 18
  obtain ⟨N₄, hN₄⟩ := KcSieveInterior.compare_ev_exp ζ hζ0 22 1
  obtain ⟨N₅, hN₅⟩ := KcSieveInterior.compare_ev_log_le_rpow ((1 : ℝ) / 100) (by norm_num) 4
  obtain ⟨N₆, hN₆⟩ := typeI_main_M_dom hB r
  refine ⟨max (max (max N₁ N₂) (max N₃ N₄)) (max (max N₅ N₆) 3), fun N hN hev M hM => ?_⟩
  have hNN₁ : N₁ ≤ N := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hN
  have hNN₂ : N₂ ≤ N := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hN
  have hNN₃ : N₃ ≤ N := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hN
  have hNN₄ : N₄ ≤ N := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hN
  have hNN₅ : N₅ ≤ N := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hN
  have hNN₆ : N₆ ≤ N := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hN
  have hN3 : 3 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hL18 := hN₃ N hNN₃
  have hL : 1 ≤ Real.log (N : ℝ) := by linarith
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  obtain ⟨hY, hdom1, hdom2⟩ := hN₆ N hNN₆
  have h4 := hN₅ N hNN₅
  have hη1 : η ≤ 1 := by linarith
  have hu : 1 ≤ KcSieveInterior.u0 η N := by unfold KcSieveInterior.u0; rw [Nat.one_le_ceil_iff]; exact mul_pos hη hN0
  have hv : KcSieveInterior.v0 η N < N := by unfold KcSieveInterior.v0; rw [Nat.floor_lt (mul_nonneg (by linarith) hN0.le)]; nlinarith [mul_pos hη hN0]
  have hinit : ∀ a ∈ M, ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ (N : ℝ) ^ ((23 : ℝ) / 50) →
      (∀ p ∈ h.primeFactors, KcSieveInterior.zz ζ N < (p : ℝ)) →
      ∀ m : ℕ, KcSieveInterior.nlo η N a ≤ m → m ≤ KcSieveInterior.nhi η N a →
      |∑ n ∈ Finset.Icc (KcSieveInterior.nlo η N a) m, KcSieveInterior.compare_dl ζ N a h n| ≤
        (N : ℝ) / ((a : ℝ) * (h : ℝ)) * (Real.log (N : ℝ) ^ 21)⁻¹ + 4 * (N : ℝ) ^ ((51 : ℝ) / 100) := by
    intro a ha h hh hhN hz m hm1 hm2
    have ha1 := hM.pos a ha
    have haN := hM.cop a ha
    have hB0 := KcSieveInterior.compare_B_nonneg N a h (by linarith)
    have ham : a * m + KcSieveInterior.u0 η N ≤ N := KcSieveInterior.compare_range η hη1 N a m hm2
    rw [KcSieveInterior.compare_sum_eq η hη hη1 N a h m hN1 ha1 haN hz hm2]
    by_cases hcop : Nat.Coprime h N
    · have hP := hN₁ N hNN₁ a h (KcSieveInterior.nlo η N a) m ha1 (hM.pf_hi a ha) hh hhN hcop hz (by omega) (by omega)
      have hM' := hN₂ N hNN₂ a h (KcSieveInterior.nlo η N a) m ha1 (hM.pf_hi a ha) hh hcop hz (by omega) (by omega)
      have hcnt : ((m + 1 - KcSieveInterior.nlo η N a : ℕ) : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
        have h1 := KcSieveInterior.compare_nlo_pos η hη hη1 N hN1 a ha1
        have h3 : ((m + 1 - KcSieveInterior.nlo η N a : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : m + 1 - KcSieveInterior.nlo η N a ≤ m)
        have h4' : (a : ℝ) * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : a * m ≤ N)
        rw [le_div_iff₀ (by exact_mod_cast ha1 : (0 : ℝ) < a)]; nlinarith
      have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      have hh0 : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
      have e22 : (Real.log (N : ℝ)) ^ (-(22 : ℝ)) = (Real.log (N : ℝ) ^ 22)⁻¹ := by
        rw [Real.rpow_neg hL0.le]; congr 1; exact_mod_cast Real.rpow_natCast (Real.log (N : ℝ)) 22
      have hEu : 18 * (Real.log (N : ℝ)) ^ (-(22 : ℝ)) ≤ (Real.log (N : ℝ) ^ 21)⁻¹ := by
        rw [e22, show Real.log (N : ℝ) ^ 22 = Real.log (N : ℝ) ^ 21 * Real.log (N : ℝ) by ring, mul_inv]
        calc _ = (Real.log (N : ℝ) ^ 21)⁻¹ * (18 / Real.log (N : ℝ)) := by ring
          _ ≤ (Real.log (N : ℝ) ^ 21)⁻¹ * 1 := mul_le_mul_of_nonneg_left ((div_le_one hL0).mpr hL18) (by positivity)
          _ = _ := mul_one _
      obtain ⟨hy2, hys⟩ := KcSieveInterior.compare_small_y (Real.log (N : ℝ)) ((Real.log (N : ℝ)) ^ B) r hL hY
      have hE0 : 0 ≤ (Real.log (N : ℝ)) ^ (-(22 : ℝ)) := Real.rpow_nonneg hL0.le _
      have huL : (Real.log (N : ℝ) ^ 21)⁻¹ * Real.log (N : ℝ) = (Real.log (N : ℝ) ^ 20)⁻¹ := by
        rw [show Real.log (N : ℝ) ^ 21 = Real.log (N : ℝ) ^ 20 * Real.log (N : ℝ) by ring, mul_inv, mul_assoc, inv_mul_cancel₀ hL0.ne', mul_one]
      have h20 : (Real.log (N : ℝ) ^ 20)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
      have hx2 : 2 * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (-(22 : ℝ)) ≤ 1 / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hEu hL0.le; nlinarith
      have hZ : Real.log (N : ℝ) ^ 22 ≤ KcSieveInterior.zz ζ N := by
        simpa [KcSieveInterior.zz, KcSieveParameters.cutoff] using hN₄ N hNN₄
      have hEz : Real.exp (-(Real.log (N : ℝ) ^ ζ)) ≤ (Real.log (N : ℝ)) ^ (-(22 : ℝ)) := by
        rw [e22, Real.exp_neg]; exact inv_anti₀ (by positivity) hZ
      have hxZ := mul_le_mul_of_nonneg_left hEz (by positivity : 0 ≤ 2 * Real.log (N : ℝ))
      obtain ⟨hρ1, hρ2Z⟩ := KcSieveInterior.compare_rho_bounds N h hN1 hh hhN hz _ rfl (hxZ.trans hx2)
      have hρ2 : (h : ℝ) / (Nat.totient h : ℝ) ≤ 1 + 2 * (2 * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (-(22 : ℝ))) :=
        hρ2Z.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxZ (by norm_num : (0 : ℝ) ≤ 2)))
      obtain ⟨hV0, hV1⟩ := KcSieveInterior.compare_V1_bounds (ζ := ζ) N a hev
      obtain ⟨hκ0, hκ1⟩ := KcSieveInterior.compare_kappa_bounds (ζ := ζ) N hev hN1
      obtain ⟨hT0, hT1⟩ := compare_T_bounds_M hev hM a ha hy2
      have key := compare_density_M hM a ha
      have e1 : ((m + 1 - KcSieveInterior.nlo η N a : ℕ) : ℝ) / (Nat.totient h : ℝ) =
          ((m + 1 - KcSieveInterior.nlo η N a : ℕ) : ℝ) / (h : ℝ) * ((h : ℝ) / (Nat.totient h : ℝ)) := by field_simp
      rw [e1] at hP
      have hr0 : 0 ≤ ((m + 1 - KcSieveInterior.nlo η N a : ℕ) : ℝ) / (h : ℝ) := div_nonneg (Nat.cast_nonneg _) hh0.le
      have hr : ((m + 1 - KcSieveInterior.nlo η N a : ℕ) : ℝ) / (h : ℝ) ≤ (N : ℝ) / ((a : ℝ) * (h : ℝ)) := by
        rw [← div_div]; exact div_le_div_of_nonneg_right hcnt hh0.le
      have hcomb := KcSieveInterior.compare_combine _ _ _ ((h : ℝ) / (Nat.totient h : ℝ))
        (KcSieveInterior.V1 ζ N a) (KcSieveInterior.V2 ζ N a) (KcSieveInterior.kappa ζ N)
        (∏ l ∈ a.primeFactors, KcSieveInterior.tw l)
        ((Real.log (N : ℝ)) ^ (-(22 : ℝ))) (2 * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (-(22 : ℝ)))
        ((r : ℝ) / ((Real.log (N : ℝ)) ^ B - 1) ^ 2) ((N : ℝ) ^ ((51 : ℝ) / 100)) ((N : ℝ) ^ ((1 : ℝ) / 50))
        hP hM' key hV0 hV1 hκ0 hT0 hT1 hρ1 hρ2 hx2 hr0 hE0
      have hys' : 2 * ((r : ℝ) / ((Real.log (N : ℝ)) ^ B - 1) ^ 2) ≤ (Real.log (N : ℝ) ^ 21)⁻¹ * Real.log (N : ℝ) := by
        rw [huL]; exact hys
      have hnum := KcSieveInterior.compare_numeric (Real.log (N : ℝ)) _ ((N : ℝ) / ((a : ℝ) * (h : ℝ))) (KcSieveInterior.kappa ζ N)
        ((Real.log (N : ℝ)) ^ (-(22 : ℝ))) (2 * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (-(22 : ℝ)))
        ((r : ℝ) / ((Real.log (N : ℝ)) ^ B - 1) ^ 2) ((N : ℝ) ^ ((51 : ℝ) / 100)) ((N : ℝ) ^ ((1 : ℝ) / 50))
        ((Real.log (N : ℝ) ^ 21)⁻¹) hL hr0 hr hκ1 hE0 rfl hEu hys' (Real.rpow_nonneg (Nat.cast_nonneg N) _)
        (Real.rpow_le_rpow_of_exponent_le hNr (by norm_num))
      have e2 : ∀ P' M' : ℝ, P' / Real.log (N : ℝ) - KcSieveInterior.kappa ζ N / Real.log (N : ℝ) * M' =
          (P' - KcSieveInterior.kappa ζ N * M') / Real.log (N : ℝ) := fun P' M' => by ring
      rw [e2, abs_div, abs_of_pos hL0]
      exact (div_le_div_of_nonneg_right hcomb hL0.le).trans hnum
    · have hf1 : (Finset.Icc (KcSieveInterior.nlo η N a) m).filter (fun q => q.Prime ∧ ¬ q ∣ N ∧
          h ∣ N - a * q ∧ ∀ l ∈ KcSieveInterior.PA ζ N a, ¬ l ∣ N - a * q) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr; intro q hq hP
        obtain ⟨-, hlt, -⟩ := KcSieveInterior.compare_range_facts η hη hη1 N a m q hN1 ha1 hm2 hq
        exact KcSieveInterior.compare_not_dvd N a h q haN ((Nat.Prime.coprime_iff_not_dvd hP.1).mpr hP.2.1) hlt hcop hP.2.2.1
      have hf2 : (Finset.Icc (KcSieveInterior.nlo η N a) m).filter (fun n => Nat.Coprime n N ∧
          h ∣ N - a * n ∧ ∀ l ∈ KcSieveInterior.PA ζ N a, ¬ l ∣ N - a * n) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr; intro q hq hP
        obtain ⟨-, hlt, -⟩ := KcSieveInterior.compare_range_facts η hη hη1 N a m q hN1 ha1 hm2 hq
        exact KcSieveInterior.compare_not_dvd N a h q haN hP.1 hlt hcop hP.2.1
      rw [hf1, hf2, Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_div, mul_zero, sub_zero, abs_zero]
      exact hB0
  have hS1 : ∀ a ∈ M, ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ (N : ℝ) ^ ((23 : ℝ) / 50) →
      (∀ p ∈ h.primeFactors, KcSieveInterior.zz ζ N < (p : ℝ)) →
      ‖KcSieveInterior.S1 ζ η N a h (KcSieveInterior.c1 N) -
          ((KcSieveInterior.kappa ζ N / Real.log (N : ℝ) : ℝ) : ℂ) * KcSieveInterior.S1 ζ η N a h (KcSieveInterior.c2 N)‖ ≤
        (N : ℝ) / ((a : ℝ) * (h : ℝ)) * Real.log (N : ℝ) ^ (-(20 : ℝ)) + (N : ℝ) ^ ((13 : ℝ) / 25) := by
    intro a ha h hh hhN hz
    have hB0 := KcSieveInterior.compare_B_nonneg N a h (by linarith)
    obtain ⟨-, hfin⟩ := KcSieveInterior.compare_target N a h hN1 hL h4
    rw [KcSieveInterior.compare_S1_eq, Complex.norm_real, Real.norm_eq_abs]
    have hab := KcSieveInterior.compare_abel (fun n => KcSieveInterior.compare_dl ζ N a h n)
      (fun n => Real.log (((N - a * n) / h : ℕ) : ℝ)) _ (KcSieveInterior.nlo η N a) (KcSieveInterior.nhi η N a)
      (fun _ => Real.log_natCast_nonneg _)
      (fun n => KcSieveInterior.compare_log_mono _ _ (Nat.div_le_div_right (Nat.sub_le_sub_left (Nat.mul_le_mul_left a (Nat.le_succ n)) N))) hB0
      (fun m hm1 hm2 => hinit a ha h hh hhN hz m hm1 hm2)
    have hw : Real.log (((N - a * KcSieveInterior.nlo η N a) / h : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
      KcSieveInterior.compare_log_mono _ _ ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
    exact hab.trans ((mul_le_mul_of_nonneg_right hw hB0).trans hfin)
  have hS2 : ∀ a ∈ M, ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ (N : ℝ) ^ ((23 : ℝ) / 50) →
      (∀ p ∈ h.primeFactors, KcSieveInterior.zz ζ N < (p : ℝ)) →
      ‖KcSieveInterior.S2 ζ η N a h (KcSieveInterior.c1 N) -
          ((KcSieveInterior.kappa ζ N / Real.log (N : ℝ) : ℝ) : ℂ) * KcSieveInterior.S2 ζ η N a h (KcSieveInterior.c2 N)‖ ≤
        (N : ℝ) / ((a : ℝ) * (h : ℝ)) * Real.log (N : ℝ) ^ (-(20 : ℝ)) + (N : ℝ) ^ ((13 : ℝ) / 25) := by
    intro a ha h hh hhN hz
    have hB0 := KcSieveInterior.compare_B_nonneg N a h (by linarith)
    obtain ⟨hfin, -⟩ := KcSieveInterior.compare_target N a h hN1 hL h4
    rw [KcSieveInterior.compare_S2_eq, Complex.norm_real, Real.norm_eq_abs]
    rcases Nat.lt_or_ge (KcSieveInterior.nhi η N a) (KcSieveInterior.nlo η N a) with hlt | hle
    · rw [Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty, abs_zero]; exact hB0.trans hfin
    · exact (hinit a ha h hh hhN hz (KcSieveInterior.nhi η N a) hle le_rfl).trans hfin
  have halg := typeI_alg_sum M (Finset.Icc 1 (KcSieveInterior.D0 N)) (Finset.Icc 1 (KcSieveInterior.R0 N))
    ((KcSieveInterior.kappa ζ N / Real.log (N : ℝ) : ℝ) : ℂ)
    (fun d => KcSieveInterior.nu (KcSieveInterior.zz ζ N) d)
    (fun d l => ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) *
      KcSieveInterior.Rz (KcSieveInterior.zz ζ N) (d * l))
    (fun a d => KcSieveInterior.S1 ζ η N a d (KcSieveInterior.c1 N))
    (fun a d => KcSieveInterior.S1 ζ η N a d (KcSieveInterior.c2 N))
    (fun a h => KcSieveInterior.S2 ζ η N a h (KcSieveInterior.c1 N))
    (fun a h => KcSieveInterior.S2 ζ η N a h (KcSieveInterior.c2 N))
  rw [T1_reindex_M ζ η N M _ hM.pos hu hv, T1_reindex_M ζ η N M _ hM.pos hu hv,
    T2_reindex_M ζ η N M _ hM.pos hu hv, T2_reindex_M ζ η N M _ hM.pos hu hv, halg]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha =>
    typeI_per_a η N a _ (Real.log (N : ℝ) ^ (-(20 : ℝ))) ((N : ℝ) ^ ((13 : ℝ) / 25))
      hN1 (hM.pos a ha) (Real.rpow_nonneg hL0.le _) (Real.rpow_nonneg hN0.le _)
      (hS1 a ha) (hS2 a ha))).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
  have hterm1 : (∑ a ∈ M, 1 / (a : ℝ)) * ((N : ℝ) * Real.log (N : ℝ) ^ (-(20 : ℝ)) *
      ((1 + Real.log (N : ℝ)) + Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2)) ≤
      (1 / 2 : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ (-(10 : ℝ)) := by
    calc _ ≤ (2 * Real.log (Real.log (N : ℝ))) ^ r * ((N : ℝ) * Real.log (N : ℝ) ^ (-(20 : ℝ)) *
            ((1 + Real.log (N : ℝ)) + Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_right hM.sum_inv_le (by positivity)
      _ = (N : ℝ) * ((2 * Real.log (Real.log (N : ℝ))) ^ r * (Real.log (N : ℝ) ^ (-(20 : ℝ)) *
            ((1 + Real.log (N : ℝ)) + Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2))) := by ring
      _ ≤ (N : ℝ) * ((1 / 2 : ℝ) * Real.log (N : ℝ) ^ (-(10 : ℝ))) := mul_le_mul_of_nonneg_left hdom1 hN0.le
      _ = (1 / 2 : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ (-(10 : ℝ)) := by ring
  have hterm2 : (M.card : ℝ) * ((N : ℝ) ^ ((3 : ℝ) / 50) * (N : ℝ) ^ ((13 : ℝ) / 25) *
      (1 + Real.log (N : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 5))) ≤ (1 / 2 : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ (-(10 : ℝ)) :=
    (mul_le_mul_of_nonneg_right hM.card_le (by positivity)).trans hdom2
  linarith

private theorem eventually_zz_lt_eta {ζ η : ℝ} (hζ1 : ζ < 1) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → KcSieveInterior.zz ζ N < η * (N : ℝ) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdec := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 - ζ by linarith)).comp hlog
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((hlog.eventually (eventually_gt_atTop (1 : ℝ))).and
    ((hdec.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)).and
      (hlog.eventually (eventually_ge_atTop (2 * (|Real.log η| + 1))))))
  refine ⟨max N₁ 3, fun N hN => ?_⟩
  obtain ⟨hL1, hLneg, hLbig⟩ := hN₁ N ((le_max_left _ _).trans hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hζle : Real.log (N : ℝ) ^ ζ ≤ Real.log (N : ℝ) / 2 := by
    dsimp only [Function.comp_def] at hLneg
    have heq : Real.log (N : ℝ) ^ ζ = Real.log (N : ℝ) * Real.log (N : ℝ) ^ (-(1 - ζ)) := by
      nth_rw 2 [← Real.rpow_one (Real.log (N : ℝ))]; rw [← Real.rpow_add hL0]; congr 1; ring
    rw [heq]; nlinarith
  have hlt : Real.log (N : ℝ) ^ ζ < Real.log η + Real.log (N : ℝ) := by
    have := neg_abs_le (Real.log η); linarith
  unfold KcSieveInterior.zz KcSieveParameters.cutoff
  calc Real.exp (Real.log (N : ℝ) ^ ζ) < Real.exp (Real.log η + Real.log (N : ℝ)) := Real.exp_lt_exp.mpr hlt
    _ = Real.exp (Real.log η) * Real.exp (Real.log (N : ℝ)) := Real.exp_add _ _
    _ = η * (N : ℝ) := by rw [Real.exp_log hη, Real.exp_log hNpos]

private theorem eventually_N_pow_35 (K : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      K * ((N : ℝ) ^ ((1 : ℝ) / 100) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2)) ≤ (N : ℝ) ^ ((3 : ℝ) / 5) := by
  have hK : (0 : ℝ) < |K| + 1 := by positivity
  have h1 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 9 / 100)).bound
    (by positivity : (0 : ℝ) < 1 / (|K| + 1))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (((tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop).eventually h1).and (eventually_ge_atTop 1))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hlog, hN1⟩ := hN₀ N hN
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hN1r) _),
    Real.norm_of_nonneg (Real.rpow_nonneg hNpos.le _), Real.rpow_two] at hlog
  have h4 : (|K| + 1) * Real.log (N : ℝ) ^ 2 ≤ (N : ℝ) ^ ((9 : ℝ) / 100) :=
    (mul_le_mul_of_nonneg_left hlog hK.le).trans_eq (by field_simp)
  have h5 : (N : ℝ) ^ ((3 : ℝ) / 5) = (N : ℝ) ^ ((1 : ℝ) / 100) * (Real.sqrt (N : ℝ) * (N : ℝ) ^ ((9 : ℝ) / 100)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; norm_num
  rw [h5]
  calc K * ((N : ℝ) ^ ((1 : ℝ) / 100) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2))
      ≤ (|K| + 1) * ((N : ℝ) ^ ((1 : ℝ) / 100) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (by positivity)
    _ = (N : ℝ) ^ ((1 : ℝ) / 100) * (Real.sqrt (N : ℝ) * ((|K| + 1) * Real.log (N : ℝ) ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _)) (Real.rpow_nonneg hNpos.le _)

theorem phi2_eval_M {ζ B : ℝ} (hζ1 : ζ < 1) (r : ℕ) (η : ℝ) (hη : 0 < η) (hη4 : η ≤ 1 / 4) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∀ M : Finset ℕ, MGood ζ B N r M →
      ‖KcSieveInterior.Phi ζ N (FcM η N M (KcSieveInterior.c2 N)) -
          ((((KcSieveInterior.v0 η N + 1 - KcSieveInterior.u0 η N : ℕ) : ℝ) *
            ∑ a ∈ M, (1 : ℝ) / (Nat.totient a : ℝ) : ℝ) : ℂ)‖ ≤ (N : ℝ) ^ ((3 : ℝ) / 5) := by
  obtain ⟨C, hC, hAP⟩ := theta_ap_interval
  obtain ⟨N₁, hN₁⟩ := eventually_zz_lt_eta hζ1 hη
  obtain ⟨N₂, hN₂⟩ := eventually_N_pow_35 (C + 5)
  refine ⟨max 3 (max N₁ N₂), fun N hN _ M hM => ?_⟩
  have hN3 : 3 ≤ N := (le_max_left _ _).trans hN
  have hz := hN₁ N (((le_max_left _ _).trans (le_max_right _ _)).trans hN)
  have hfin := hN₂ N (((le_max_right _ _).trans (le_max_right _ _)).trans hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hu1 : 1 ≤ KcSieveInterior.u0 η N := by unfold KcSieveInterior.u0; rw [Nat.one_le_ceil_iff]; exact mul_pos hη hNpos
  have hvN : KcSieveInterior.v0 η N < N := by unfold KcSieveInterior.v0; rw [Nat.floor_lt (mul_nonneg (by linarith) hNpos.le)]; nlinarith
  have huv : KcSieveInterior.u0 η N ≤ KcSieveInterior.v0 η N + 1 := by
    have h1 : (KcSieveInterior.u0 η N : ℝ) < η * (N : ℝ) + 1 := Nat.ceil_lt_add_one (mul_nonneg hη.le hNpos.le)
    have h2 : (1 - η) * (N : ℝ) < (KcSieveInterior.v0 η N : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : (KcSieveInterior.u0 η N : ℝ) < (KcSieveInterior.v0 η N : ℝ) + 2 := by nlinarith
    have h4 : KcSieveInterior.u0 η N < KcSieveInterior.v0 η N + 2 := by exact_mod_cast h3
    omega
  let rz : ℕ → ℝ := fun n => if ∀ p ∈ n.primeFactors, KcSieveInterior.zz ζ N < (p : ℝ) then 1 else 0
  let W : ℕ → ℝ := fun v => ∑ a ∈ M.filter (fun a => a ∣ N - v),
    if Nat.Coprime ((N - v) / a) N ∧ 1 ≤ (N - v) / a ∧ (N - v) / a ≤ N then 1 else 0
  have hPhiReal : KcSieveInterior.Phi ζ N (FcM η N M (KcSieveInterior.c2 N)) =
      ((∑ v ∈ Finset.Icc (KcSieveInterior.u0 η N) (KcSieveInterior.v0 η N),
        ArithmeticFunction.vonMangoldt v * rz v * W v : ℝ) : ℂ) := by
    unfold KcSieveInterior.Phi
    rw [Complex.ofReal_sum]
    have hsub : Finset.Icc (KcSieveInterior.u0 η N) (KcSieveInterior.v0 η N) ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc hu1 hvN.le
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun v hv => ?_
      have hvin := Finset.mem_Icc.mp hv
      simp only [FcM, ite_eq_left hvin, KcSieveInterior.Rz, KcSieveInterior.c2, rz, W]
      push_cast; rw [Finset.mul_sum, Finset.mul_sum]
      split_ifs
      · simp only [mul_one, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
      · simp
    · intro v _ hv; simp only [FcM, if_neg (fun h => hv (Finset.mem_Icc.mpr h)), mul_zero]
  have hpt : ∀ v ∈ Finset.Icc (KcSieveInterior.u0 η N) (KcSieveInterior.v0 η N),
      |ArithmeticFunction.vonMangoldt v * rz v * W v -
        ∑ a ∈ M, (if v.Prime ∧ v % a = N % a then Real.log (v : ℝ) else 0)| ≤
      (M.card : ℝ) * (if v.Prime ∧ ¬ v ∣ N then 0 else ArithmeticFunction.vonMangoldt v) := by
    intro v hv
    obtain ⟨hvu, hvv⟩ := Finset.mem_Icc.mp hv
    have hvlt : v < N := lt_of_le_of_lt hvv hvN
    by_cases h : v.Prime ∧ ¬ v ∣ N
    · rw [if_pos h, mul_zero]
      have hvgtz : KcSieveInterior.zz ζ N < (v : ℝ) := hz.trans_le ((Nat.le_ceil _).trans (by exact_mod_cast hvu))
      have hrz : rz v = 1 := by
        dsimp only [rz]; rw [if_pos]; intro p hp; rw [h.1.primeFactors, Finset.mem_singleton] at hp; subst hp; exact hvgtz
      have hcopv : Nat.Coprime (N - v) N := (Nat.coprime_self_sub_left hvlt.le).mpr (h.1.coprime_iff_not_dvd.mpr h.2)
      have hW : W v = ∑ a ∈ M, (if v % a = N % a then (1 : ℝ) else 0) := by
        dsimp only [W]; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hdiv_iff : a ∣ N - v ↔ v % a = N % a := (Nat.modEq_iff_dvd' hvlt.le).symm
        by_cases hd : a ∣ N - v
        · have hqpos : 1 ≤ (N - v) / a := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (hM.pos a ha)
          have hqle : (N - v) / a ≤ N := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
          have hqcop : Nat.Coprime ((N - v) / a) N := hcopv.coprime_dvd_left (Nat.div_dvd_of_dvd hd)
          rw [if_pos hd, if_pos ⟨hqcop, hqpos, hqle⟩, if_pos (hdiv_iff.mp hd)]
        · rw [if_neg hd, if_neg (fun hm => hd (hdiv_iff.mpr hm))]
      rw [hrz, hW, ArithmeticFunction.vonMangoldt_apply_prime h.1, mul_one, Finset.mul_sum]
      have hsum : ∑ a ∈ M, Real.log (v : ℝ) * (if v % a = N % a then (1 : ℝ) else 0) =
          ∑ a ∈ M, (if v.Prime ∧ v % a = N % a then Real.log (v : ℝ) else 0) :=
        Finset.sum_congr rfl fun a _ => by by_cases hm : v % a = N % a <;> simp [h.1, hm]
      rw [hsum, sub_self, abs_zero]
    · rw [if_neg h]
      have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt v := ArithmeticFunction.vonMangoldt_nonneg
      have hrz1 : rz v ≤ 1 := by dsimp [rz]; split_ifs <;> norm_num
      have hW0 : 0 ≤ W v := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have hW1 : W v ≤ (M.card : ℝ) := by
        calc W v ≤ ∑ _a ∈ M.filter (fun a => a ∣ N - v), (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
          _ ≤ (M.card : ℝ) := by simp; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have hY0 : 0 ≤ ∑ a ∈ M, (if v.Prime ∧ v % a = N % a then Real.log (v : ℝ) else 0) :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact Real.log_natCast_nonneg _; exact le_rfl]
      have hY1 : ∑ a ∈ M, (if v.Prime ∧ v % a = N % a then Real.log (v : ℝ) else 0) ≤ (M.card : ℝ) * ArithmeticFunction.vonMangoldt v := by
        calc _ ≤ ∑ _a ∈ M, ArithmeticFunction.vonMangoldt v := Finset.sum_le_sum fun a _ => by
              by_cases hp : v.Prime ∧ v % a = N % a
              · rw [if_pos hp, ArithmeticFunction.vonMangoldt_apply_prime hp.1]
              · rw [if_neg hp]; exact hΛ
          _ = _ := by simp
      have hX0 : 0 ≤ ArithmeticFunction.vonMangoldt v * rz v * W v := by
        have : 0 ≤ rz v := by dsimp [rz]; split_ifs <;> norm_num
        positivity
      have hX1 : ArithmeticFunction.vonMangoldt v * rz v * W v ≤ (M.card : ℝ) * ArithmeticFunction.vonMangoldt v := by
        calc _ ≤ ArithmeticFunction.vonMangoldt v * 1 * (M.card : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hrz1 hΛ) hW1 hW0 (by linarith)
          _ = _ := by ring
      rw [abs_le]; constructor <;> linarith
  have h1 : |(∑ v ∈ Finset.Icc (KcSieveInterior.u0 η N) (KcSieveInterior.v0 η N), ArithmeticFunction.vonMangoldt v * rz v * W v) -
      ∑ v ∈ Finset.Icc (KcSieveInterior.u0 η N) (KcSieveInterior.v0 η N), ∑ a ∈ M,
        (if v.Prime ∧ v % a = N % a then Real.log (v : ℝ) else 0)| ≤
      (M.card : ℝ) * (4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) + Real.log (N : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ (M.card : ℝ) * ∑ v ∈ Finset.Icc (KcSieveInterior.u0 η N) (KcSieveInterior.v0 η N),
            (if v.Prime ∧ ¬ v ∣ N then 0 else ArithmeticFunction.vonMangoldt v) := by
          rw [Finset.mul_sum]; exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt)
      _ ≤ (M.card : ℝ) * ∑ v ∈ Finset.Icc 1 N, (if v.Prime ∧ ¬ v ∣ N then 0 else ArithmeticFunction.vonMangoldt v) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc hu1 hvN.le)
            fun _ _ _ => by split_ifs <;> [exact le_rfl; exact ArithmeticFunction.vonMangoldt_nonneg]) (Nat.cast_nonneg _)
      _ ≤ (M.card : ℝ) * (4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) + Real.log (N : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hsplit : ∀ v ∈ Finset.Icc 1 N, (if v.Prime ∧ ¬ v ∣ N then 0 else ArithmeticFunction.vonMangoldt v) ≤
              (if ¬ v.Prime then ArithmeticFunction.vonMangoldt v else 0) + (if v ∣ N then ArithmeticFunction.vonMangoldt v else 0) :=
            fun v _ => by by_cases hp : v.Prime <;> by_cases hd : v ∣ N <;> simp [hp, hd, ArithmeticFunction.vonMangoldt_nonneg]
          refine (Finset.sum_le_sum hsplit).trans ?_
          rw [Finset.sum_add_distrib]
          refine add_le_add (by rw [← Finset.sum_filter]; exact vonMangoldt_nonprime_sum N (by omega)) ?_
          rw [← Finset.sum_filter, ← ArithmeticFunction.vonMangoldt_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hv).2, by omega⟩)
            (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have h2 : |(∑ v ∈ Finset.Icc (KcSieveInterior.u0 η N) (KcSieveInterior.v0 η N), ∑ a ∈ M,
          (if v.Prime ∧ v % a = N % a then Real.log (v : ℝ) else 0)) -
        ((KcSieveInterior.v0 η N + 1 - KcSieveInterior.u0 η N : ℕ) : ℝ) * ∑ a ∈ M, (1 : ℝ) / (Nat.totient a : ℝ)| ≤
      (M.card : ℝ) * (C * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2) := by
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ a ∈ M, |(∑ q ∈ (Finset.Icc (KcSieveInterior.u0 η N) (KcSieveInterior.v0 η N)).filter (fun q => q.Prime ∧ q % a = N % a),
              Real.log (q : ℝ)) - ((KcSieveInterior.v0 η N + 1 - KcSieveInterior.u0 η N : ℕ) : ℝ) / (Nat.totient a : ℝ)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => by rw [Finset.sum_filter, mul_one_div]))
      _ ≤ ∑ _a ∈ M, C * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 :=
          Finset.sum_le_sum fun a ha => hAP a N (KcSieveInterior.u0 η N) (KcSieveInterior.v0 η N) N
            (hM.pos a ha) (hM.cop a ha).symm huv hvN.le (hM.le_N a ha) (by omega)
      _ = _ := by simp
  have hL1 : 1 ≤ Real.log (N : ℝ) := by
    have h3 : Real.exp 1 ≤ (N : ℝ) := Real.exp_one_lt_three.le.trans (by exact_mod_cast hN3)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h3
  have hs1 : 1 ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast show 1 ≤ N by omega)
  have hbr : 4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) + Real.log (N : ℝ) + C * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 ≤
      (C + 5) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2) := by
    have hLL : Real.log (N : ℝ) ≤ Real.log (N : ℝ) ^ 2 := by nlinarith
    have h2' := mul_le_mul_of_nonneg_left hLL (by linarith : 0 ≤ Real.sqrt (N : ℝ))
    nlinarith
  rw [hPhiReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have htri := (abs_sub_le _ _ _).trans (add_le_add h1 h2)
  calc |_ - _| ≤ (M.card : ℝ) * ((C + 5) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2)) := by
        have := mul_le_mul_of_nonneg_left hbr (Nat.cast_nonneg M.card); linarith
    _ ≤ (N : ℝ) ^ ((1 : ℝ) / 100) * ((C + 5) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hM.card_le (by positivity)
    _ = (C + 5) * ((N : ℝ) ^ ((1 : ℝ) / 100) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2)) := by ring
    _ ≤ (N : ℝ) ^ ((3 : ℝ) / 5) := hfin

theorem link_M {ζ B : ℝ} (hζ1 : ζ < 1) (r : ℕ) (η : ℝ) (hη : 0 < η) (hη4 : η ≤ 1 / 4) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∀ M : Finset ℕ, MGood ζ B N r M →
      |TmidM η N M - Real.log (N : ℝ) * (KcSieveInterior.Phi ζ N (FcM η N M (KcSieveInterior.c1 N))).re| ≤
        (N : ℝ) ^ ((3 : ℝ) / 5) := by
  obtain ⟨N₁, hN₁⟩ := eventually_zz_lt_eta hζ1 hη
  obtain ⟨N₂, hN₂⟩ := eventually_N_pow_35 5
  refine ⟨max 3 (max N₁ N₂), fun N hN _ M hM => ?_⟩
  have hN3 : 3 ≤ N := (le_max_left _ _).trans hN
  have hz := hN₁ N (((le_max_left _ _).trans (le_max_right _ _)).trans hN)
  have hfin := hN₂ N (((le_max_right _ _).trans (le_max_right _ _)).trans hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL1 : 1 ≤ Real.log (N : ℝ) := by
    have h3 : Real.exp 1 ≤ (N : ℝ) := Real.exp_one_lt_three.le.trans (by exact_mod_cast hN3)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h3
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hzu : KcSieveInterior.zz ζ N < (KcSieveInterior.u0 η N : ℝ) := hz.trans_le (Nat.le_ceil _)
  let rz : ℕ → ℝ := fun n => if ∀ p ∈ n.primeFactors, KcSieveInterior.zz ζ N < (p : ℝ) then 1 else 0
  let wq : ℕ → ℝ := fun q => if q.Prime ∧ ¬ q ∣ N ∧ q ≤ N then Real.log (q : ℝ) else 0
  have hPhi : Real.log (N : ℝ) * (KcSieveInterior.Phi ζ N (FcM η N M (KcSieveInterior.c1 N))).re =
      ∑ a ∈ M, ∑ v ∈ Finset.Icc 1 N,
        if KcSieveInterior.u0 η N ≤ v ∧ v ≤ KcSieveInterior.v0 η N ∧ a ∣ N - v then
          ArithmeticFunction.vonMangoldt v * rz v * wq ((N - v) / a) else 0 := by
    have hRe : (KcSieveInterior.Phi ζ N (FcM η N M (KcSieveInterior.c1 N))).re =
        (1 / Real.log (N : ℝ)) * ∑ v ∈ Finset.Icc 1 N, ∑ a ∈ M,
          if KcSieveInterior.u0 η N ≤ v ∧ v ≤ KcSieveInterior.v0 η N ∧ a ∣ N - v then
            ArithmeticFunction.vonMangoldt v * rz v * wq ((N - v) / a) else 0 := by
      unfold KcSieveInterior.Phi; rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [FcM, KcSieveInterior.Rz, KcSieveInterior.c1, rz, wq]
      by_cases hwin : KcSieveInterior.u0 η N ≤ v ∧ v ≤ KcSieveInterior.v0 η N
      · rw [if_pos hwin, Finset.sum_filter]
        have h1 : ∀ a ∈ M,
            (if KcSieveInterior.u0 η N ≤ v ∧ v ≤ KcSieveInterior.v0 η N ∧ a ∣ N - v then
              ArithmeticFunction.vonMangoldt v *
                (if ∀ p ∈ v.primeFactors, KcSieveInterior.zz ζ N < (p : ℝ) then (1 : ℝ) else 0) *
                (if ((N - v) / a).Prime ∧ ¬ (N - v) / a ∣ N ∧ (N - v) / a ≤ N then Real.log (((N - v) / a : ℕ) : ℝ) else 0) else 0) =
            ArithmeticFunction.vonMangoldt v *
              (if ∀ p ∈ v.primeFactors, KcSieveInterior.zz ζ N < (p : ℝ) then (1 : ℝ) else 0) *
              (if a ∣ N - v then (if ((N - v) / a).Prime ∧ ¬ (N - v) / a ∣ N ∧ (N - v) / a ≤ N then
                Real.log (((N - v) / a : ℕ) : ℝ) else 0) else 0) :=
          fun a _ => by by_cases hd : a ∣ N - v <;> simp [hwin, hd]
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
        have hre_sum : (∑ a ∈ M, if a ∣ N - v then
            if ((N - v) / a).Prime ∧ ¬ (N - v) / a ∣ N ∧ (N - v) / a ≤ N then
              ((Real.log (((N - v) / a : ℕ) : ℝ) / Real.log (N : ℝ) : ℝ) : ℂ) else 0 else 0) =
          (((1 / Real.log (N : ℝ)) * ∑ a ∈ M, if a ∣ N - v then
            if ((N - v) / a).Prime ∧ ¬ (N - v) / a ∣ N ∧ (N - v) / a ≤ N then
              Real.log (((N - v) / a : ℕ) : ℝ) else 0 else 0 : ℝ) : ℂ) := by
          rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp [div_eq_mul_inv, mul_comm]
        rw [hre_sum]
        by_cases hrz' : ∀ p ∈ v.primeFactors, KcSieveInterior.zz ζ N < (p : ℝ)
        · rw [ite_eq_left hrz', ite_eq_left hrz']; simp only [mul_one, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
        · rw [ite_eq_right hrz', ite_eq_right hrz']; simp
      · rw [if_neg hwin, mul_zero, Complex.zero_re]; symm; rw [mul_eq_zero]; right
        exact Finset.sum_eq_zero fun a _ => if_neg (fun h => hwin ⟨h.1, h.2.1⟩)
    rw [hRe, ← mul_assoc, mul_one_div_cancel hL0.ne', one_mul, Finset.sum_comm]
  have hu1 : 1 ≤ KcSieveInterior.u0 η N := by unfold KcSieveInterior.u0; rw [Nat.one_le_ceil_iff]; exact mul_pos hη hNpos
  have hvN : KcSieveInterior.v0 η N < N := by unfold KcSieveInterior.v0; rw [Nat.floor_lt (mul_nonneg (by linarith) hNpos.le)]; nlinarith
  have hTmid : TmidM η N M = ∑ a ∈ M, ∑ v ∈ Finset.Icc 1 N,
      if KcSieveInterior.u0 η N ≤ v ∧ v ≤ KcSieveInterior.v0 η N ∧ a ∣ N - v then
        if v.Prime ∧ ((N - v) / a).Prime then Real.log (v : ℝ) * Real.log (((N - v) / a : ℕ) : ℝ) else 0 else 0 := by
    unfold TmidM
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_filter, ← Finset.sum_subset (Finset.Icc_subset_Icc hu1 hvN.le)]
    · refine Finset.sum_congr rfl fun v hv => by
        have hvin := Finset.mem_Icc.mp hv; split_ifs <;> first | rfl | tauto
    · intro v _ hv; exact if_neg (fun h => hv (Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩))
  rw [hTmid, hPhi, ← Finset.sum_sub_distrib]
  have hper_a : ∀ a ∈ M,
      |∑ v ∈ Finset.Icc 1 N,
        ((if KcSieveInterior.u0 η N ≤ v ∧ v ≤ KcSieveInterior.v0 η N ∧ a ∣ N - v then
            if v.Prime ∧ ((N - v) / a).Prime then Real.log (v : ℝ) * Real.log (((N - v) / a : ℕ) : ℝ) else 0 else 0) -
         (if KcSieveInterior.u0 η N ≤ v ∧ v ≤ KcSieveInterior.v0 η N ∧ a ∣ N - v then
            ArithmeticFunction.vonMangoldt v * rz v * wq ((N - v) / a) else 0))| ≤
      5 * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2) := by
    intro a _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hptv : ∀ v ∈ Finset.Icc 1 N,
        |(if KcSieveInterior.u0 η N ≤ v ∧ v ≤ KcSieveInterior.v0 η N ∧ a ∣ N - v then
            if v.Prime ∧ ((N - v) / a).Prime then Real.log (v : ℝ) * Real.log (((N - v) / a : ℕ) : ℝ) else 0 else 0) -
         (if KcSieveInterior.u0 η N ≤ v ∧ v ≤ KcSieveInterior.v0 η N ∧ a ∣ N - v then
            ArithmeticFunction.vonMangoldt v * rz v * wq ((N - v) / a) else 0)| ≤
        Real.log (N : ℝ) * ((if ¬ v.Prime then ArithmeticFunction.vonMangoldt v else 0) +
          (if v ∣ N then ArithmeticFunction.vonMangoldt v else 0)) := by
      intro v hv
      have hvN' := (Finset.mem_Icc.mp hv).2
      have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt v := ArithmeticFunction.vonMangoldt_nonneg
      have hrhs0 : 0 ≤ Real.log (N : ℝ) * ((if ¬ v.Prime then ArithmeticFunction.vonMangoldt v else 0) +
          (if v ∣ N then ArithmeticFunction.vonMangoldt v else 0)) :=
        mul_nonneg hL0.le (add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith))
      by_cases hwin : KcSieveInterior.u0 η N ≤ v ∧ v ≤ KcSieveInterior.v0 η N ∧ a ∣ N - v
      · rw [if_pos hwin, if_pos hwin]
        have hqle : (N - v) / a ≤ N := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
        by_cases hvp : v.Prime
        · have hrz1 : rz v = 1 := by
            dsimp only [rz]; rw [if_pos]; intro p hp
            rw [hvp.primeFactors, Finset.mem_singleton] at hp; subst hp
            exact hzu.trans_le (by exact_mod_cast hwin.1)
          rw [hrz1, mul_one, ArithmeticFunction.vonMangoldt_apply_prime hvp]
          rw [ArithmeticFunction.vonMangoldt_apply_prime hvp] at hrhs0
          by_cases hqp : ((N - v) / a).Prime
          · by_cases hqdvd : (N - v) / a ∣ N
            · have hvdvd : v ∣ N := by
                have hq_dvd_v : (N - v) / a ∣ v := (Nat.dvd_sub_iff_right hvN' hqdvd).mp (Nat.div_dvd_of_dvd hwin.2.2)
                rwa [← (Nat.prime_dvd_prime_iff_eq hqp hvp).mp hq_dvd_v]
              rw [ite_eq_left ⟨hvp, hqp⟩, show wq ((N - v) / a) = 0 from by dsimp [wq]; rw [ite_eq_right]; tauto,
                mul_zero, sub_zero, ite_eq_right (not_not.mpr hvp), ite_eq_left hvdvd, zero_add,
                abs_of_nonneg (mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))]
              have hlogq : Real.log (((N - v) / a : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
                Real.log_le_log (by exact_mod_cast hqp.pos) (by exact_mod_cast hqle)
              calc Real.log (v : ℝ) * Real.log (((N - v) / a : ℕ) : ℝ) ≤ Real.log (v : ℝ) * Real.log (N : ℝ) :=
                    mul_le_mul_of_nonneg_left hlogq (Real.log_natCast_nonneg _)
                _ = Real.log (N : ℝ) * Real.log (v : ℝ) := mul_comm _ _
            · rw [if_pos ⟨hvp, hqp⟩, show wq ((N - v) / a) = Real.log (((N - v) / a : ℕ) : ℝ) from by dsimp [wq]; rw [if_pos ⟨hqp, hqdvd, hqle⟩],
                sub_self, abs_zero]; exact hrhs0
          · rw [if_neg (fun h => hqp h.2), show wq ((N - v) / a) = 0 from by dsimp [wq]; rw [if_neg]; tauto,
              mul_zero, sub_self, abs_zero]; exact hrhs0
        · rw [if_neg (fun h => hvp h.1), zero_sub, abs_neg, if_pos hvp]
          have hrz0 : 0 ≤ rz v := by dsimp [rz]; split_ifs <;> norm_num
          have hrz1 : rz v ≤ 1 := by dsimp [rz]; split_ifs <;> norm_num
          have hwq0 : 0 ≤ wq ((N - v) / a) := by dsimp [wq]; split_ifs <;> [exact Real.log_natCast_nonneg _; exact le_rfl]
          have hwq1 : wq ((N - v) / a) ≤ Real.log (N : ℝ) := by
            dsimp [wq]; split_ifs with hq
            · exact Real.log_le_log (by exact_mod_cast hq.1.pos) (by exact_mod_cast hq.2.2)
            · exact hL0.le
          rw [abs_of_nonneg (by positivity)]
          have h1 : ArithmeticFunction.vonMangoldt v * rz v * wq ((N - v) / a) ≤ Real.log (N : ℝ) * ArithmeticFunction.vonMangoldt v := by
            calc _ ≤ ArithmeticFunction.vonMangoldt v * 1 * Real.log (N : ℝ) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hrz1 hΛ0) hwq1 hwq0 (by linarith)
              _ = _ := by ring
          have h2 : 0 ≤ Real.log (N : ℝ) * (if v ∣ N then ArithmeticFunction.vonMangoldt v else 0) :=
            mul_nonneg hL0.le (by split_ifs <;> [exact hΛ0; exact le_rfl])
          linarith
      · rw [if_neg hwin, if_neg hwin, sub_self, abs_zero]; exact hrhs0
    calc _ ≤ Real.log (N : ℝ) * ((∑ v ∈ Finset.Icc 1 N, if ¬ v.Prime then ArithmeticFunction.vonMangoldt v else 0) +
            ∑ v ∈ Finset.Icc 1 N, if v ∣ N then ArithmeticFunction.vonMangoldt v else 0) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_le_sum hptv
      _ ≤ Real.log (N : ℝ) * (4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) + Real.log (N : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (by rw [← Finset.sum_filter]; exact vonMangoldt_nonprime_sum N (by omega)) ?_) hL0.le
          rw [← Finset.sum_filter, ← ArithmeticFunction.vonMangoldt_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hv).2, by omega⟩)
            (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ 5 * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2) := by
          have hs1 : 1 ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast show 1 ≤ N by omega)
          nlinarith
  calc |∑ a ∈ M, _| ≤ ∑ a ∈ M, |∑ v ∈ Finset.Icc 1 N, _| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => by rw [Finset.sum_sub_distrib]))
    _ ≤ (M.card : ℝ) * (5 * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2)) := by
        simpa using Finset.sum_le_sum hper_a
    _ ≤ 5 * ((N : ℝ) ^ ((1 : ℝ) / 100) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2)) := by
        have := mul_le_mul_of_nonneg_right hM.card_le (by positivity : 0 ≤ 5 * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2)); linarith
    _ ≤ (N : ℝ) ^ ((3 : ℝ) / 5) := hfin


end

end KcOmegaBH
