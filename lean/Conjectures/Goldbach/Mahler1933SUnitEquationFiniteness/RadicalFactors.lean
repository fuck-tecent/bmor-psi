import Mathlib
import Conjectures.Goldbach.Mahler1933SUnitEquationFiniteness.SlabHeight

/- Adapted from laoshucike, SquarefullRadicalSingleLog3 (8300ef3e), and
   Miyamoto-Renya/ABC-RESEARCH (799aa19f), Apache License 2.0.
   Split into modules and renamed the helper namespace. -/

namespace Mahler1933RadicalAux

open Nat Finset BigOperators Matrix


/-! ## Section 4 (Part 4): 무조건적 전역 단일-$\log_3 R$ 부다항식 `abc` 정리 (`UnconditionalGlobalSingleLog3Abc`) -/


/-! ### Sub-part 4A: 초등 체비셰프 구간 소수 하계 및 실수 페예르 핵 원주 균등분포 -/

def primesInBand130 (A B : ℕ) : Finset ℕ :=
  (Finset.Icc A B).filter Nat.Prime

lemma card_primes_le_ge_130 {X : ℕ} (hX : 10 ≤ X) :
    ((X : ℝ) * Real.log 2) / Real.log (X : ℝ) - 2 ≤ ((primesInBand130 1 X).card : ℝ) := by
  set n : ℕ := X / 2
  have hn_ge4 : 4 ≤ n := by omega
  have h2n_le : 2 * n ≤ X := Nat.mul_div_le X 2
  have hX_le : X ≤ 2 * n + 1 := by omega
  have hcb_pos : 0 < n.centralBinom := Nat.centralBinom_pos n
  have hpf_sub : n.centralBinom.primeFactors ⊆ primesInBand130 1 X := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ (2 * n).choose n := Nat.dvd_of_mem_primeFactors hp
    have hp_le : p ≤ 2 * n := by
      have hdvd_fac : p ∣ (2 * n).factorial := by
        have hmul := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
        exact dvd_trans hdvd ⟨n.factorial * (2 * n - n).factorial, by linarith only [hmul]⟩
      exact (hpr.dvd_factorial).mp hdvd_fac
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le, by omega⟩, hpr⟩
  have hcb_le_pow : n.centralBinom ≤ X ^ (primesInBand130 1 X).card := by
    calc n.centralBinom
        = ∏ p ∈ n.centralBinom.primeFactors, p ^ n.centralBinom.factorization p :=
          Nat.prod_primeFactors_pow_factorization hcb_pos.ne'
      _ ≤ ∏ _p ∈ n.centralBinom.primeFactors, X := by
          refine Finset.prod_le_prod fun p hp => ?_
          have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hle_log : n.centralBinom.factorization p ≤ Nat.log p (2 * n) :=
            Nat.factorization_choose_le_log
          calc p ^ n.centralBinom.factorization p
              ≤ p ^ Nat.log p (2 * n) := Nat.pow_le_pow_right hpr.pos hle_log
            _ ≤ 2 * n := Nat.pow_log_le_self p (by omega)
            _ ≤ X := h2n_le
      _ = X ^ n.centralBinom.primeFactors.card := by simp
      _ ≤ X ^ (primesInBand130 1 X).card :=
          Nat.pow_le_pow_right (by omega) (Finset.card_le_card hpf_sub)
  have h4n : 4 ^ n < n * n.centralBinom := Nat.four_pow_lt_mul_centralBinom n hn_ge4
  have h4n_le : (4 : ℝ) ^ n ≤ (X : ℝ) * (X : ℝ) ^ (primesInBand130 1 X).card := by
    have h1 : 4 ^ n ≤ X * X ^ (primesInBand130 1 X).card :=
      le_trans h4n.le (Nat.mul_le_mul (by omega) hcb_le_pow)
    exact_mod_cast h1
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hX_ne0 : (X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_ineq := Real.log_le_log (by positivity) h4n_le
  rw [Real.log_pow, Real.log_mul hX_ne0 (pow_ne_zero _ hX_ne0), Real.log_pow] at hlog_ineq
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  rw [hlog4] at hlog_ineq
  have h2n_ge : (X : ℝ) - 1 ≤ 2 * (n : ℝ) := by
    have h1 : (X : ℝ) ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast hX_le
    linarith only [h1]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le_logX : Real.log 2 ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ X))
  rw [sub_le_iff_le_add, div_le_iff₀ hlogX_pos]
  nlinarith only [hlog_ineq, h2n_ge, hlog2_pos, hlog2_le_logX, hlogX_pos]

lemma card_primes_le_le_130 {Y : ℕ} (hY : 16 ≤ Y) :
    ((primesInBand130 1 Y).card : ℝ) ≤ Real.sqrt (Y : ℝ) + 4 * (Y : ℝ) * Real.log 2 / Real.log (Y : ℝ) := by
  set S_lo : Finset ℕ := (primesInBand130 1 Y).filter (fun p : ℕ => (p : ℝ) ≤ Real.sqrt (Y : ℝ))
  set S_hi : Finset ℕ := (primesInBand130 1 Y).filter (fun p : ℕ => Real.sqrt (Y : ℝ) < (p : ℝ))
  have hcard_split : (primesInBand130 1 Y).card = S_lo.card + S_hi.card := by
    have hnot : S_hi = (primesInBand130 1 Y).filter (fun p : ℕ => ¬ (p : ℝ) ≤ Real.sqrt (Y : ℝ)) := by
      ext p; simp [S_hi, not_le]
    rw [hnot, Finset.card_filter_add_card_filter_not]
  have hlo_le : (S_lo.card : ℝ) ≤ Real.sqrt (Y : ℝ) := by
    have hsub : S_lo ⊆ Finset.Icc 1 ⌊Real.sqrt (Y : ℝ)⌋₊ := by
      intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hpIcc := (Finset.mem_filter.mp hp1.1).1
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hpIcc).1, Nat.le_floor hp1.2⟩
    have h1 : S_lo.card ≤ ⌊Real.sqrt (Y : ℝ)⌋₊ := by
      simpa using Finset.card_le_card hsub
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le (Real.sqrt_nonneg _))
  have hhi_le : (S_hi.card : ℝ) ≤ 4 * (Y : ℝ) * Real.log 2 / Real.log (Y : ℝ) := by
    have hsub_prim : S_hi ⊆ (Finset.range (Y + 1)).filter Nat.Prime := by
      intro p hp
      have hp1 := (Finset.mem_filter.mp hp).1
      have hpIcc := (Finset.mem_filter.mp hp1).1
      have hpr := (Finset.mem_filter.mp hp1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hpIcc).2; omega), hpr⟩
    have hprod_le : (∏ p ∈ S_hi, p) ≤ 4 ^ Y := by
      calc ∏ p ∈ S_hi, p
          ≤ ∏ p ∈ (Finset.range (Y + 1)).filter Nat.Prime, p :=
            Finset.prod_le_prod_of_subset_of_one_le' hsub_prim fun p hp _ =>
              (Finset.mem_filter.mp hp).2.one_lt.le
        _ = primorial Y := rfl
        _ ≤ 4 ^ Y := primorial_le_four_pow Y
    have hsqrt_pos : 0 < Real.sqrt (Y : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < Y))
    have hpow_le : (Real.sqrt (Y : ℝ)) ^ S_hi.card ≤ (4 : ℝ) ^ Y := by
      calc (Real.sqrt (Y : ℝ)) ^ S_hi.card
          = ∏ _p ∈ S_hi, Real.sqrt (Y : ℝ) := by simp
        _ ≤ ∏ p ∈ S_hi, (p : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ => hsqrt_pos.le) fun p hp => (Finset.mem_filter.mp hp).2.le
        _ = ((∏ p ∈ S_hi, p : ℕ) : ℝ) := by rw [Nat.cast_prod]
        _ ≤ (4 : ℝ) ^ Y := by exact_mod_cast hprod_le
    have hlog := Real.log_le_log (pow_pos hsqrt_pos _) hpow_le
    rw [Real.log_pow, Real.log_pow, Real.log_sqrt (by exact_mod_cast (by omega : 0 ≤ Y))] at hlog
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
    rw [hlog4] at hlog
    have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
    rw [le_div_iff₀ hlogY_pos]
    linarith only [hlog]
  rw [hcard_split, Nat.cast_add]
  linarith only [hlo_le, hhi_le]

lemma card_primes_in_band_ge_130 {X : ℕ} (hX : 10 ^ 6 ≤ X) :
    (X : ℝ) / (4 * Real.log (X : ℝ)) ≤ ((primesInBand130 (X / 16 + 1) X).card : ℝ) := by
  set Y : ℕ := X / 16
  have hY_ge : 16 ≤ Y := by omega
  have hdisj : Disjoint (primesInBand130 1 Y) (primesInBand130 (Y + 1) X) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
    have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1
    omega
  have hunion : primesInBand130 1 X = primesInBand130 1 Y ∪ primesInBand130 (Y + 1) X := by
    ext p; simp only [primesInBand130, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hpr⟩
      by_cases hle : p ≤ Y
      · exact Or.inl ⟨⟨h1, hle⟩, hpr⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hpr⟩
    · rintro (⟨⟨h1, h2⟩, hpr⟩ | ⟨⟨h1, h2⟩, hpr⟩)
      · exact ⟨⟨h1, by omega⟩, hpr⟩
      · exact ⟨⟨by omega, h2⟩, hpr⟩
  have hcard_eq : (primesInBand130 1 X).card = (primesInBand130 1 Y).card + (primesInBand130 (Y + 1) X).card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hlo := card_primes_le_ge_130 (by omega : 10 ≤ X)
  have hhi := card_primes_le_le_130 hY_ge
  have hX_r : (10 ^ 6 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hY_r_le : (Y : ℝ) ≤ (X : ℝ) / 16 := by
    have h1 : 16 * Y ≤ X := Nat.mul_div_le X 16
    have h2 : 16 * (Y : ℝ) ≤ (X : ℝ) := by exact_mod_cast h1
    linarith only [h2]
  have hY_r_ge : (X : ℝ) / 32 ≤ (Y : ℝ) := by
    have h1 : X ≤ 32 * Y := by omega
    have h2 : (X : ℝ) ≤ 32 * (Y : ℝ) := by exact_mod_cast h1
    linarith only [h2]
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith only [hX_r])
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  have hlog2_ge : (0.69 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog2_le : Real.log 2 ≤ 0.70 := by linarith only [Real.log_two_lt_d9]
  have hlogX_ge12 : (12 : ℝ) ≤ Real.log (X : ℝ) := by
    have h2_18 : (2 : ℝ) ^ (18 : ℕ) ≤ (X : ℝ) := by
      calc (2 : ℝ) ^ (18 : ℕ) = 262144 := by norm_num
        _ ≤ (10 ^ 6 : ℝ) := by norm_num
        _ ≤ (X : ℝ) := hX_r
    have h1 := Real.log_le_log (by positivity) h2_18
    rw [Real.log_pow] at h1
    push_cast at h1; linarith only [h1, hlog2_ge]
  have hlogY_ge : (7 : ℝ) / 10 * Real.log (X : ℝ) ≤ Real.log (Y : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hY_r_ge
    rw [Real.log_div (by positivity) (by norm_num)] at h1
    have hlog32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]; ring
    rw [hlog32] at h1
    linarith only [h1, hlog2_le, hlogX_ge12]
  have hterm_hi : 4 * (Y : ℝ) * Real.log 2 / Real.log (Y : ℝ) ≤
      (5 : ℝ) / 14 * ((X : ℝ) * Real.log 2 / Real.log (X : ℝ)) := by
    have hnum : 4 * (Y : ℝ) * Real.log 2 ≤ ((X : ℝ) * Real.log 2) / 4 := by
      have hlog2_pos : 0 < Real.log 2 := by linarith only [hlog2_ge]
      nlinarith only [hY_r_le, hlog2_pos]
    calc 4 * (Y : ℝ) * Real.log 2 / Real.log (Y : ℝ)
        ≤ (((X : ℝ) * Real.log 2) / 4) / ((7 : ℝ) / 10 * Real.log (X : ℝ)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hlogY_ge
      _ = (5 : ℝ) / 14 * ((X : ℝ) * Real.log 2 / Real.log (X : ℝ)) := by ring
  have hsqrtY_le : Real.sqrt (Y : ℝ) + 2 ≤ (X : ℝ) / (10 * Real.log (X : ℝ)) := by
    have hsqrt_le : Real.sqrt (Y : ℝ) ≤ Real.sqrt (X : ℝ) / 4 := by
      calc Real.sqrt (Y : ℝ) ≤ Real.sqrt ((X : ℝ) / 16) := Real.sqrt_le_sqrt hY_r_le
        _ = Real.sqrt (X : ℝ) / Real.sqrt 16 := Real.sqrt_div (by positivity) 16
        _ = Real.sqrt (X : ℝ) / 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt_ge : (1000 : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [show (1000 : ℝ) = Real.sqrt (10 ^ 6) by rw [show (10 ^ 6 : ℝ) = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hX_r
    have hlog_le_sqrt : Real.log (X : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (X : ℝ)) := by
      have h1 : Real.log (Real.sqrt (Real.sqrt (X : ℝ))) ≤ Real.sqrt (Real.sqrt (X : ℝ)) :=
        le_trans (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity)))) (by linarith)
      rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt (by positivity)] at h1
      linarith only [h1]
    have hmul_le : (Real.sqrt (X : ℝ) / 4 + 2) * (10 * Real.log (X : ℝ)) ≤ (X : ℝ) := by
      set s := Real.sqrt (X : ℝ)
      have hs_sq : s * s = (X : ℝ) := Real.mul_self_sqrt (by positivity)
      have hs_ge : 1000 ≤ s := hsqrt_ge
      have hss_le : Real.sqrt s ≤ s / 30 := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith only [hs_ge]
      have hlog_le_s : Real.log (X : ℝ) ≤ 4 * (s / 30) := by linarith only [hlog_le_sqrt, hss_le]
      nlinarith only [hs_sq, hs_ge, hlog_le_s, hlogX_pos]
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hsqrt_le, hmul_le, hlogX_pos]
  have hcard_r : ((primesInBand130 (Y + 1) X).card : ℝ) =
      ((primesInBand130 1 X).card : ℝ) - ((primesInBand130 1 Y).card : ℝ) := by
    have : ((primesInBand130 1 X).card : ℝ) = ((primesInBand130 1 Y).card : ℝ) + ((primesInBand130 (Y + 1) X).card : ℝ) := by
      exact_mod_cast hcard_eq
    linarith only [this]
  rw [hcard_r]
  have hmain : (X : ℝ) / (4 * Real.log (X : ℝ)) + (X : ℝ) / (10 * Real.log (X : ℝ)) ≤
      (9 : ℝ) / 14 * ((X : ℝ) * Real.log 2 / Real.log (X : ℝ)) := by
    have hlhs : (X : ℝ) / (4 * Real.log (X : ℝ)) + (X : ℝ) / (10 * Real.log (X : ℝ)) =
        (7 : ℝ) / 20 * ((X : ℝ) / Real.log (X : ℝ)) := by field_simp [hlogX_pos.ne']; ring
    have hrhs : (9 : ℝ) / 14 * ((X : ℝ) * Real.log 2 / Real.log (X : ℝ)) =
        ((9 : ℝ) / 14 * Real.log 2) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
    rw [hlhs, hrhs]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith only [hlog2_ge]
  linarith only [hlo, hhi, hterm_hi, hsqrtY_le, hmain]

lemma two_sin_mul_sum_cos_Icc_130 (A B : ℕ) (hAB : A ≤ B) (θ : ℝ) :
    2 * Real.sin (Real.pi * θ) * (∑ n ∈ Finset.Icc A B, Real.cos (2 * Real.pi * (n : ℝ) * θ)) =
      Real.sin (Real.pi * (2 * (B : ℝ) + 1) * θ) - Real.sin (Real.pi * (2 * (A : ℝ) - 1) * θ) := by
  have hstep : ∀ n : ℕ,
      2 * Real.sin (Real.pi * θ) * Real.cos (2 * Real.pi * (n : ℝ) * θ) =
        Real.sin (Real.pi * (2 * (n : ℝ) + 1) * θ) - Real.sin (Real.pi * (2 * (n : ℝ) - 1) * θ) := fun n => by
    have h1 := Real.sin_add (2 * Real.pi * (n : ℝ) * θ) (Real.pi * θ)
    have h2 := Real.sin_sub (2 * Real.pi * (n : ℝ) * θ) (Real.pi * θ)
    have ha1 : 2 * Real.pi * (n : ℝ) * θ + Real.pi * θ = Real.pi * (2 * (n : ℝ) + 1) * θ := by ring
    have ha2 : 2 * Real.pi * (n : ℝ) * θ - Real.pi * θ = Real.pi * (2 * (n : ℝ) - 1) * θ := by ring
    rw [ha1] at h1; rw [ha2] at h2
    linarith only [h1, h2]
  rw [Finset.mul_sum, Finset.sum_congr rfl fun n _ => hstep n]
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    have hIcc : Finset.Icc A (k + 1) = insert (k + 1) (Finset.Icc A k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc A k := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]
    have hmatch : Real.pi * (2 * ((k + 1 : ℕ) : ℝ) - 1) * θ = Real.pi * (2 * (k : ℝ) + 1) * θ := by
      push_cast; ring
    rw [hmatch]; ring

lemma two_sin_mul_sum_sin_Icc_130 (A B : ℕ) (hAB : A ≤ B) (θ : ℝ) :
    2 * Real.sin (Real.pi * θ) * (∑ n ∈ Finset.Icc A B, Real.sin (2 * Real.pi * (n : ℝ) * θ)) =
      Real.cos (Real.pi * (2 * (A : ℝ) - 1) * θ) - Real.cos (Real.pi * (2 * (B : ℝ) + 1) * θ) := by
  have hstep : ∀ n : ℕ,
      2 * Real.sin (Real.pi * θ) * Real.sin (2 * Real.pi * (n : ℝ) * θ) =
        Real.cos (Real.pi * (2 * (n : ℝ) - 1) * θ) - Real.cos (Real.pi * (2 * (n : ℝ) + 1) * θ) := fun n => by
    have h1 := Real.cos_add (2 * Real.pi * (n : ℝ) * θ) (Real.pi * θ)
    have h2 := Real.cos_sub (2 * Real.pi * (n : ℝ) * θ) (Real.pi * θ)
    have ha1 : 2 * Real.pi * (n : ℝ) * θ + Real.pi * θ = Real.pi * (2 * (n : ℝ) + 1) * θ := by ring
    have ha2 : 2 * Real.pi * (n : ℝ) * θ - Real.pi * θ = Real.pi * (2 * (n : ℝ) - 1) * θ := by ring
    rw [ha1] at h1; rw [ha2] at h2
    linarith only [h1, h2]
  rw [Finset.mul_sum, Finset.sum_congr rfl fun n _ => hstep n]
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    have hIcc : Finset.Icc A (k + 1) = insert (k + 1) (Finset.Icc A k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc A k := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]
    have hmatch : Real.pi * (2 * ((k + 1 : ℕ) : ℝ) - 1) * θ = Real.pi * (2 * (k : ℝ) + 1) * θ := by
      push_cast; ring
    rw [hmatch]; ring

lemma abs_sum_cos_Icc_le_130 (A B : ℕ) (hAB : A ≤ B) (θ : ℝ) (hsin : Real.sin (Real.pi * θ) ≠ 0) :
    |∑ n ∈ Finset.Icc A B, Real.cos (2 * Real.pi * (n : ℝ) * θ)| ≤ 1 / |Real.sin (Real.pi * θ)| := by
  have h1 := congrArg abs (two_sin_mul_sum_cos_Icc_130 A B hAB θ)
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
  have h2 : |Real.sin (Real.pi * (2 * (B : ℝ) + 1) * θ) - Real.sin (Real.pi * (2 * (A : ℝ) - 1) * θ)| ≤ 2 := by
    calc _ ≤ |Real.sin (Real.pi * (2 * (B : ℝ) + 1) * θ)| + |Real.sin (Real.pi * (2 * (A : ℝ) - 1) * θ)| :=
          abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num
  have h3 : 2 * |Real.sin (Real.pi * θ)| * |∑ n ∈ Finset.Icc A B, Real.cos (2 * Real.pi * (n : ℝ) * θ)| ≤ 2 := by
    linarith only [h1, h2]
  have hpos : 0 < |Real.sin (Real.pi * θ)| := abs_pos.mpr hsin
  rw [le_div_iff₀ hpos]; linarith only [h3]

lemma fejer_kernel_identity_130 (M : ℕ) (θ : ℝ) :
    (∑ j ∈ Finset.range (M + 1), Real.cos (2 * Real.pi * (j : ℝ) * θ)) ^ 2 +
    (∑ j ∈ Finset.range (M + 1), Real.sin (2 * Real.pi * (j : ℝ) * θ)) ^ 2 =
      ((M + 1 : ℕ) : ℝ) +
      2 * ∑ k ∈ Finset.Icc 1 M, (((M + 1 - k : ℕ) : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) * θ)) := by
  have hexp :
      (∑ j ∈ Finset.range (M + 1), Real.cos (2 * Real.pi * (j : ℝ) * θ)) ^ 2 +
      (∑ j ∈ Finset.range (M + 1), Real.sin (2 * Real.pi * (j : ℝ) * θ)) ^ 2 =
      ∑ j ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1),
        Real.cos (2 * Real.pi * ((j : ℝ) - (l : ℝ)) * θ) := by
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hsub := Real.cos_sub (2 * Real.pi * (j : ℝ) * θ) (2 * Real.pi * (l : ℝ) * θ)
    have harg : 2 * Real.pi * (j : ℝ) * θ - 2 * Real.pi * (l : ℝ) * θ =
        2 * Real.pi * ((j : ℝ) - (l : ℝ)) * θ := by ring
    rw [harg] at hsub; linarith only [hsub]
  rw [hexp]; clear hexp
  induction M with
  | zero => simp
  | succ M ih =>
    have hsplit : ∑ j ∈ Finset.range (M + 2), ∑ l ∈ Finset.range (M + 2),
          Real.cos (2 * Real.pi * ((j : ℝ) - (l : ℝ)) * θ) =
        (∑ j ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1),
          Real.cos (2 * Real.pi * ((j : ℝ) - (l : ℝ)) * θ)) +
        1 + 2 * ∑ k ∈ Finset.Icc 1 (M + 1), Real.cos (2 * Real.pi * (k : ℝ) * θ) := by
      rw [Finset.sum_range_succ]
      have hinner : ∀ j ∈ Finset.range (M + 1),
          ∑ l ∈ Finset.range (M + 2), Real.cos (2 * Real.pi * ((j : ℝ) - (l : ℝ)) * θ) =
          (∑ l ∈ Finset.range (M + 1), Real.cos (2 * Real.pi * ((j : ℝ) - (l : ℝ)) * θ)) +
          Real.cos (2 * Real.pi * ((M + 1 - j : ℕ) : ℝ) * θ) := fun j hj => by
        rw [Finset.sum_range_succ]
        have hjle : j ≤ M + 1 := by have := Finset.mem_range.mp hj; omega
        have harg : 2 * Real.pi * ((j : ℝ) - ((M + 1 : ℕ) : ℝ)) * θ =
            -(2 * Real.pi * ((M + 1 - j : ℕ) : ℝ) * θ) := by
          rw [Nat.cast_sub hjle]; ring
        rw [harg, Real.cos_neg]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
      rw [Finset.sum_range_succ (f := fun l => Real.cos (2 * Real.pi * (((M + 1 : ℕ) : ℝ) - (l : ℝ)) * θ))]
      have hdiag : Real.cos (2 * Real.pi * (((M + 1 : ℕ) : ℝ) - ((M + 1 : ℕ) : ℝ)) * θ) = 1 := by simp
      rw [hdiag]
      have hbij : ∑ j ∈ Finset.range (M + 1), Real.cos (2 * Real.pi * ((M + 1 - j : ℕ) : ℝ) * θ) =
          ∑ k ∈ Finset.Icc 1 (M + 1), Real.cos (2 * Real.pi * (k : ℝ) * θ) := by
        refine Finset.sum_bij (fun j _ => M + 1 - j) ?_ ?_ ?_ ?_
        · intro j hj; have := Finset.mem_range.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro j₁ hj₁ j₂ hj₂ h; have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega
        · intro k hk; have := Finset.mem_Icc.mp hk
          exact ⟨M + 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl
      have hbij2 : ∑ l ∈ Finset.range (M + 1),
            Real.cos (2 * Real.pi * (((M + 1 : ℕ) : ℝ) - (l : ℝ)) * θ) =
          ∑ j ∈ Finset.range (M + 1), Real.cos (2 * Real.pi * ((M + 1 - j : ℕ) : ℝ) * θ) := by
        refine Finset.sum_congr rfl fun l hl => ?_
        have hle : l ≤ M + 1 := by have := Finset.mem_range.mp hl; omega
        rw [Nat.cast_sub hle]
      rw [hbij2, hbij]; ring
    rw [hsplit, ih]
    have hIcc_succ : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
    rw [hIcc_succ, Finset.sum_insert hnot, Finset.sum_insert hnot]
    have hterm : ∀ k ∈ Finset.Icc 1 M,
        (((M + 2 - k : ℕ) : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) * θ)) =
        (((M + 1 - k : ℕ) : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) * θ)) +
        Real.cos (2 * Real.pi * (k : ℝ) * θ) := fun k hk => by
      have hk_le : k ≤ M := (Finset.mem_Icc.mp hk).2
      have hsub : M + 2 - k = (M + 1 - k) + 1 := by omega
      rw [hsub]; push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    simp only [show M + 2 - (M + 1) = 1 by omega, Nat.cast_one, one_mul]
    push_cast; ring

lemma fejer_kernel_le_130 (M : ℕ) (θ : ℝ) (hsin : Real.sin (Real.pi * θ) ≠ 0) :
    1 + 2 * ∑ k ∈ Finset.Icc 1 M, (1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) * θ) ≤
      2 / (((M + 1 : ℕ) : ℝ) * Real.sin (Real.pi * θ) ^ 2) := by
  have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hident := fejer_kernel_identity_130 M θ
  have hlhs_eq :
      1 + 2 * ∑ k ∈ Finset.Icc 1 M, (1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) * θ) =
      (((M + 1 : ℕ) : ℝ) +
        2 * ∑ k ∈ Finset.Icc 1 M, (((M + 1 - k : ℕ) : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) * θ))) /
        ((M + 1 : ℕ) : ℝ) := by
    rw [add_div, div_self hM1_pos.ne', mul_div_assoc, Finset.sum_div]
    congr 2; refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ M + 1 := by have := (Finset.mem_Icc.mp hk).2; omega
    rw [Nat.cast_sub hk_le]; field_simp [hM1_pos.ne']
  rw [hlhs_eq, ← hident]
  have hIcc_eq : Finset.range (M + 1) = Finset.Icc 0 M := by ext j; simp
  rw [hIcc_eq]
  have hcos_bd : |2 * Real.sin (Real.pi * θ) * ∑ j ∈ Finset.Icc 0 M, Real.cos (2 * Real.pi * (j : ℝ) * θ)| ≤ 2 := by
    rw [two_sin_mul_sum_cos_Icc_130 0 M (Nat.zero_le M) θ]
    calc _ ≤ |Real.sin (Real.pi * (2 * (M : ℝ) + 1) * θ)| + |Real.sin (Real.pi * (2 * (0 : ℝ) - 1) * θ)| :=
          abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num
  have hsin_bd : |2 * Real.sin (Real.pi * θ) * ∑ j ∈ Finset.Icc 0 M, Real.sin (2 * Real.pi * (j : ℝ) * θ)| ≤ 2 := by
    rw [two_sin_mul_sum_sin_Icc_130 0 M (Nat.zero_le M) θ]
    calc _ ≤ |Real.cos (Real.pi * (2 * (0 : ℝ) - 1) * θ)| + |Real.cos (Real.pi * (2 * (M : ℝ) + 1) * θ)| :=
          abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      _ = 2 := by norm_num
  have hsq1 : (2 * Real.sin (Real.pi * θ) * ∑ j ∈ Finset.Icc 0 M, Real.cos (2 * Real.pi * (j : ℝ) * θ)) ^ 2 ≤ 4 := by
    have := sq_le_sq.mpr (show |2 * Real.sin (Real.pi * θ) * ∑ j ∈ Finset.Icc 0 M, Real.cos (2 * Real.pi * (j : ℝ) * θ)| ≤ |2| by simpa using hcos_bd)
    linarith only [this]
  have hsq2 : (2 * Real.sin (Real.pi * θ) * ∑ j ∈ Finset.Icc 0 M, Real.sin (2 * Real.pi * (j : ℝ) * θ)) ^ 2 ≤ 4 := by
    have := sq_le_sq.mpr (show |2 * Real.sin (Real.pi * θ) * ∑ j ∈ Finset.Icc 0 M, Real.sin (2 * Real.pi * (j : ℝ) * θ)| ≤ |2| by simpa using hsin_bd)
    linarith only [this]
  have hsin2_pos : 0 < Real.sin (Real.pi * θ) ^ 2 := sq_pos_of_ne_zero hsin
  have hsum_le :
      (∑ j ∈ Finset.Icc 0 M, Real.cos (2 * Real.pi * (j : ℝ) * θ)) ^ 2 +
      (∑ j ∈ Finset.Icc 0 M, Real.sin (2 * Real.pi * (j : ℝ) * θ)) ^ 2 ≤
      2 / Real.sin (Real.pi * θ) ^ 2 := by
    rw [le_div_iff₀ hsin2_pos]
    have hexp1 : 4 * Real.sin (Real.pi * θ) ^ 2 *
        ((∑ j ∈ Finset.Icc 0 M, Real.cos (2 * Real.pi * (j : ℝ) * θ)) ^ 2 +
         (∑ j ∈ Finset.Icc 0 M, Real.sin (2 * Real.pi * (j : ℝ) * θ)) ^ 2) =
        (2 * Real.sin (Real.pi * θ) * ∑ j ∈ Finset.Icc 0 M, Real.cos (2 * Real.pi * (j : ℝ) * θ)) ^ 2 +
        (2 * Real.sin (Real.pi * θ) * ∑ j ∈ Finset.Icc 0 M, Real.sin (2 * Real.pi * (j : ℝ) * θ)) ^ 2 := by ring
    linarith only [hexp1, hsq1, hsq2]
  calc ((∑ j ∈ Finset.Icc 0 M, Real.cos (2 * Real.pi * (j : ℝ) * θ)) ^ 2 +
        (∑ j ∈ Finset.Icc 0 M, Real.sin (2 * Real.pi * (j : ℝ) * θ)) ^ 2) / ((M + 1 : ℕ) : ℝ)
      ≤ (2 / Real.sin (Real.pi * θ) ^ 2) / ((M + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hsum_le hM1_pos.le
    _ = 2 / (((M + 1 : ℕ) : ℝ) * Real.sin (Real.pi * θ) ^ 2) := by ring

lemma two_mul_le_abs_sin_pi_130 (x d : ℝ) (hd0 : 0 ≤ d) (hd_le : d ≤ 1 / 2)
    (hdist : ∀ m : ℤ, d ≤ |x - (m : ℝ)|) :
    2 * d ≤ |Real.sin (Real.pi * x)| := by
  set m : ℤ := ⌊x + 1 / 2⌋
  set y : ℝ := x - (m : ℝ)
  have hy_lo : -(1 / 2 : ℝ) ≤ y := by
    have h1 : (m : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
    dsimp only [y]; linarith only [h1]
  have hy_hi : y ≤ 1 / 2 := by
    have h1 : x + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
    dsimp only [y]; linarith only [h1]
  have hy_abs_le : |y| ≤ 1 / 2 := abs_le.mpr ⟨hy_lo, hy_hi⟩
  have hy_abs_ge : d ≤ |y| := hdist m
  have hsin_eq : |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * y)| := by
    have hx : Real.pi * x = Real.pi * y + (m : ℝ) * Real.pi := by dsimp only [y]; ring
    rw [hx, Real.sin_add_int_mul_pi, abs_mul]
    have h1 : |((-1 : ℝ) ^ m)| = 1 := by
      rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk, show (k + k : ℤ) = 2 * k by ring, m_zpow_mul]; norm_num
      · rw [hk, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), m_zpow_mul]; norm_num
    rw [h1, one_mul]
  rw [hsin_eq]
  have hsin_abs : |Real.sin (Real.pi * y)| = Real.sin (Real.pi * |y|) := by
    rcases le_total 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith only [Real.pi_pos, hy_hi]))]
    · have hnn : 0 ≤ -y := by linarith only [hy0]
      have hle : -y ≤ 1 / 2 := by linarith only [hy_lo]
      have hsin_nn : 0 ≤ Real.sin (Real.pi * (-y)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith only [Real.pi_pos, hle])
      have hneg_sin : Real.sin (Real.pi * y) = -Real.sin (Real.pi * (-y)) := by
        rw [← Real.sin_neg]; congr 1; ring
      rw [abs_of_nonpos hy0, hneg_sin, abs_neg, abs_of_nonneg hsin_nn]
  rw [hsin_abs]
  have h1 := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * |y|)
    (by nlinarith only [Real.pi_pos, hy_abs_le] : Real.pi * |y| ≤ Real.pi / 2)
  have hsimp : 2 / Real.pi * (Real.pi * |y|) = 2 * |y| := by field_simp [Real.pi_pos.ne']
  rw [hsimp] at h1
  linarith only [h1, hy_abs_ge]

lemma harmonic_sum_le_one_add_log_130 (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) / ((k + 1 : ℕ) : ℝ) by positivity)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [(by linarith only [hk_pos] : (k : ℝ) + 1 ≠ 0)]; ring
      linarith only [hlog, hsub]
    linarith only [ih, hstep]

lemma sum_inv_inj_le_130 {α : Type*} (S : Finset α) (N : ℕ) (hN : 1 ≤ N)
    (hcard : S.card ≤ N) (d : α → ℕ) (hd_pos : ∀ x ∈ S, 1 ≤ d x)
    (hd_inj : Set.InjOn d S) :
    ∑ x ∈ S, (1 : ℝ) / (d x : ℝ) ≤ 2 + Real.log (N : ℝ) := by
  classical
  set S_le := S.filter (fun x => d x ≤ N)
  set S_gt := S.filter (fun x => ¬ d x ≤ N)
  have hsplit : ∑ x ∈ S, (1 : ℝ) / (d x : ℝ) =
      (∑ x ∈ S_le, (1 : ℝ) / (d x : ℝ)) + (∑ x ∈ S_gt, (1 : ℝ) / (d x : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not S (fun x => d x ≤ N) (fun x => (1 : ℝ) / (d x : ℝ))).symm
  have hle1 : ∑ x ∈ S_le, (1 : ℝ) / (d x : ℝ) ≤ 1 + Real.log (N : ℝ) := by
    have himg : ∑ x ∈ S_le, (1 : ℝ) / (d x : ℝ) = ∑ m ∈ S_le.image d, (1 : ℝ) / (m : ℝ) := by
      rw [Finset.sum_image]
      intro x hx y hy hxy
      exact hd_inj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
    rw [himg]
    have hsub : S_le.image d ⊆ Finset.Icc 1 N := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
      have hx1 := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨hd_pos x hx1.1, hx1.2⟩
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
      (harmonic_sum_le_one_add_log_130 N hN)
  have hle2 : ∑ x ∈ S_gt, (1 : ℝ) / (d x : ℝ) ≤ 1 := by
    calc ∑ x ∈ S_gt, (1 : ℝ) / (d x : ℝ)
        ≤ ∑ _x ∈ S_gt, (1 : ℝ) / (N : ℝ) := Finset.sum_le_sum fun x hx => by
          have hgt : N < d x := not_le.mp (Finset.mem_filter.mp hx).2
          exact one_div_le_one_div_of_le (by exact_mod_cast hN) (by exact_mod_cast hgt.le)
      _ = (S_gt.card : ℝ) * (1 / (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast le_trans (Finset.card_filter_le _ _) hcard) (by positivity)
      _ = 1 := by field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0)]
  linarith only [hsplit, hle1, hle2]

lemma sum_comm4_130 {α β γ δ : Type*} (s₁ : Finset α) (s₂ : Finset β) (s₃ : Finset γ) (s₄ : Finset δ)
    (g : α → β → γ → δ → ℝ) :
    ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, g a b c d =
      ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, ∑ a ∈ s₁, g a b c d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]

lemma exists_prime_hit_all_buckets_130 {r e₀ U X : ℕ} (hr : 2 ≤ r) (he0 : 1 ≤ e₀) (hX : 10 ^ 6 ≤ X)
    (H : Finset ℕ) (hH_ne : H.Nonempty) (hH_sub : ∀ h ∈ H, 1 ≤ h ∧ h ≤ U)
    (hMU_lt : 2 * (32 * r ^ 2) * U < e₀)
    (hN_big : 64 * ((32 * r ^ 2 : ℕ) : ℝ) ^ 2 *
      ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (H.card : ℝ))) * Real.log (X : ℝ) <
      (H.card : ℝ) * (X : ℝ)) :
    ∃ q ∈ primesInBand130 (X / 16 + 1) X,
      ∀ b : Fin r, ∃ h ∈ H,
        (b.val : ℝ) / (r : ℝ) ≤ Int.fract ((q : ℝ) * (h : ℝ) / (e₀ : ℝ)) ∧
        Int.fract ((q : ℝ) * (h : ℝ) / (e₀ : ℝ)) < ((b.val : ℝ) + 1) / (r : ℝ) := by
  set M : ℕ := 32 * r ^ 2
  set N : ℕ := H.card
  have hN_pos : 1 ≤ N := Finset.card_pos.mpr hH_ne
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hr_rpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hM_pos : 1 ≤ M := by dsimp only [M]; nlinarith
  have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  set Qset := primesInBand130 (X / 16 + 1) X
  have hQ_ge := card_primes_in_band_ge_130 hX
  let E_fn : ℕ → ℝ := fun n =>
    ∑ k ∈ Finset.Icc 1 M,
      (((∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) * (h : ℝ) / (e₀ : ℝ))) / (N : ℝ)) ^ 2 +
       ((∑ h ∈ H, Real.sin (2 * Real.pi * (k : ℝ) * (n : ℝ) * (h : ℝ) / (e₀ : ℝ))) / (N : ℝ)) ^ 2)
  have hE_nn : ∀ n, 0 ≤ E_fn n := fun n =>
    Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hmiss_lb : ∀ q ∈ Qset,
      (¬ ∀ b : Fin r, ∃ h ∈ H,
        (b.val : ℝ) / (r : ℝ) ≤ Int.fract ((q : ℝ) * (h : ℝ) / (e₀ : ℝ)) ∧
        Int.fract ((q : ℝ) * (h : ℝ) / (e₀ : ℝ)) < ((b.val : ℝ) + 1) / (r : ℝ)) →
      1 / (16 * (M : ℝ)) ≤ E_fn q := fun q _ hmiss => by
    push Not at hmiss
    obtain ⟨b, hb⟩ := hmiss
    set phi : ℝ := ((b.val : ℝ) + 1 / 2) / (r : ℝ)
    have hdist : ∀ h ∈ H, ∀ m : ℤ, 1 / (2 * (r : ℝ)) ≤ |(q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi - (m : ℝ)| := fun h hh m => by
      set x : ℝ := (q : ℝ) * (h : ℝ) / (e₀ : ℝ)
      set fx : ℝ := Int.fract x
      have hfx0 : 0 ≤ fx := Int.fract_nonneg x
      have hfx1 : fx < 1 := Int.fract_lt_one x
      have hfx_out : fx < (b.val : ℝ) / (r : ℝ) ∨ ((b.val : ℝ) + 1) / (r : ℝ) ≤ fx := by
        by_contra hnot; push Not at hnot
        exact absurd (hb h hh hnot.1) (not_le.mpr hnot.2)
      set k : ℤ := ⌊x⌋ - m
      have hdiff_eq : x - phi - (m : ℝ) = fx - phi + (k : ℝ) := by
        dsimp only [fx, k, Int.fract]; push_cast; ring
      rw [hdiff_eq]
      have hb_hi : ((b.val : ℝ) + 1) / (r : ℝ) ≤ 1 := by
        rw [div_le_one hr_rpos]; exact_mod_cast b.isLt
      have hphi_lo : 1 / (2 * (r : ℝ)) ≤ phi := by
        dsimp only [phi]
        rw [div_le_div_iff₀ (by positivity) hr_rpos]
        have hb0 : (0 : ℝ) ≤ (b.val : ℝ) := Nat.cast_nonneg _
        nlinarith only [hb0, hr_rpos]
      have hphi_hi : phi ≤ 1 - 1 / (2 * (r : ℝ)) := by
        have h1 : phi + 1 / (2 * (r : ℝ)) = ((b.val : ℝ) + 1) / (r : ℝ) := by
          dsimp only [phi]; field_simp [hr_rpos.ne']; ring
        linarith only [h1, hb_hi]
      have h2r_pos : (0 : ℝ) < 1 / (2 * (r : ℝ)) := by positivity
      rcases lt_trichotomy k 0 with hk_neg | hk_zero | hk_pos
      · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
        have hneg : fx - phi + (k : ℝ) ≤ -(1 / (2 * (r : ℝ))) := by linarith only [hfx1, hphi_lo, hk_le]
        rw [abs_of_nonpos (by linarith only [hneg, h2r_pos])]; linarith only [hneg]
      · rw [hk_zero, Int.cast_zero, add_zero]
        rcases hfx_out with hlt | hge
        · have h1 : fx - phi ≤ -(1 / (2 * (r : ℝ))) := by
            have h2 : phi - (b.val : ℝ) / (r : ℝ) = 1 / (2 * (r : ℝ)) := by
              dsimp only [phi]; field_simp [hr_rpos.ne']; ring
            linarith only [hlt, h2]
          rw [abs_of_nonpos (by linarith only [h1, h2r_pos])]; linarith only [h1]
        · have h1 : 1 / (2 * (r : ℝ)) ≤ fx - phi := by
            have h2 : ((b.val : ℝ) + 1) / (r : ℝ) - phi = 1 / (2 * (r : ℝ)) := by
              dsimp only [phi]; field_simp [hr_rpos.ne']; ring
            linarith only [hge, h2]
          rw [abs_of_nonneg (by linarith only [h1, h2r_pos])]; exact h1
      · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
        have hpos : 1 / (2 * (r : ℝ)) ≤ fx - phi + (k : ℝ) := by linarith only [hfx0, hphi_hi, hk_ge]
        rw [abs_of_nonneg (by linarith only [hpos, h2r_pos])]; exact hpos
    have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hfejer_h : ∀ h ∈ H,
        1 + 2 * ∑ k ∈ Finset.Icc 1 M,
          (1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi)) ≤
        1 / 16 := fun h hh => by
      have hsin_ge : 1 / (r : ℝ) ≤ |Real.sin (Real.pi * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi))| := by
        have h1 := two_mul_le_abs_sin_pi_130 ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi) (1 / (2 * (r : ℝ)))
          (by positivity) (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hr_ge2])
          (hdist h hh)
        have h2 : 2 * (1 / (2 * (r : ℝ))) = 1 / (r : ℝ) := by field_simp [hr_rpos.ne']
        linarith only [h1, h2]
      have hsin_ne : Real.sin (Real.pi * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi)) ≠ 0 :=
        abs_pos.mp (lt_of_lt_of_le (by positivity) hsin_ge)
      have hfk := fejer_kernel_le_130 M ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi) hsin_ne
      have hsq : (1 / (r : ℝ)) ^ 2 ≤ Real.sin (Real.pi * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi)) ^ 2 := by
        rw [← sq_abs (Real.sin _)]
        exact pow_le_pow_left₀ (by positivity) hsin_ge 2
      have hden_ge : 32 ≤ ((M + 1 : ℕ) : ℝ) * Real.sin (Real.pi * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi)) ^ 2 := by
        have hM_ge : 32 * (r : ℝ) ^ 2 ≤ ((M + 1 : ℕ) : ℝ) := by dsimp only [M]; push_cast; linarith
        calc (32 : ℝ) = 32 * (r : ℝ) ^ 2 * (1 / (r : ℝ)) ^ 2 := by field_simp [hr_rpos.ne']
          _ ≤ ((M + 1 : ℕ) : ℝ) * Real.sin (Real.pi * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi)) ^ 2 :=
              mul_le_mul hM_ge hsq (by positivity) (by positivity)
      calc _ ≤ 2 / (((M + 1 : ℕ) : ℝ) * Real.sin (Real.pi * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi)) ^ 2) := hfk
        _ ≤ 2 / 32 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge
        _ = 1 / 16 := by norm_num
    have havg : (15 : ℝ) / 16 ≤
        -2 * ∑ k ∈ Finset.Icc 1 M,
          (1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) *
          ((∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi))) / (N : ℝ)) := by
      have hsum := Finset.sum_le_sum hfejer_h
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_comm] at hsum
      have hcomm : ∑ k ∈ Finset.Icc 1 M, ∑ h ∈ H,
            (1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi)) =
          ∑ k ∈ Finset.Icc 1 M,
            (1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) *
            ∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi)) :=
        Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      rw [hcomm] at hsum
      have hdiv := div_le_div_of_nonneg_right hsum hN_rpos.le
      rw [add_div, div_self hN_rpos.ne', mul_div_assoc, Finset.sum_div, mul_div_cancel_left₀ _ hN_rpos.ne'] at hdiv
      have hterm_div : ∑ k ∈ Finset.Icc 1 M,
            ((1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) *
              ∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi))) / (N : ℝ) =
          ∑ k ∈ Finset.Icc 1 M,
            (1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) *
            ((∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi))) / (N : ℝ)) :=
        Finset.sum_congr rfl fun _ _ => mul_div_assoc _ _ _
      rw [hterm_div] at hdiv
      linarith only [hdiv]
    let Ck : ℕ → ℝ := fun k => (∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * (q : ℝ) * (h : ℝ) / (e₀ : ℝ))) / (N : ℝ)
    let Sk : ℕ → ℝ := fun k => (∑ h ∈ H, Real.sin (2 * Real.pi * (k : ℝ) * (q : ℝ) * (h : ℝ) / (e₀ : ℝ))) / (N : ℝ)
    have hterm_le : ∀ k ∈ Finset.Icc 1 M,
        |(1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) *
          ((∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi))) / (N : ℝ))| ≤
        Real.sqrt (Ck k ^ 2 + Sk k ^ 2) := fun k hk => by
      have hk_le : (k : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (show k ≤ M + 1 by have := (Finset.mem_Icc.mp hk).2; omega)
      have hw0 : 0 ≤ 1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ) := by
        rw [sub_nonneg, div_le_one (by positivity)]; exact hk_le
      have hw1 : 1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ 1 := by
        have : (0 : ℝ) ≤ (k : ℝ) / ((M + 1 : ℕ) : ℝ) := by positivity
        linarith only [this]
      have hcos_exp : (∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi))) / (N : ℝ) =
          Ck k * Real.cos (2 * Real.pi * (k : ℝ) * phi) + Sk k * Real.sin (2 * Real.pi * (k : ℝ) * phi) := by
        have h1 : ∀ h ∈ H,
            Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi)) =
            Real.cos (2 * Real.pi * (k : ℝ) * (q : ℝ) * (h : ℝ) / (e₀ : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) * phi) +
            Real.sin (2 * Real.pi * (k : ℝ) * (q : ℝ) * (h : ℝ) / (e₀ : ℝ)) * Real.sin (2 * Real.pi * (k : ℝ) * phi) := fun h _ => by
          have ha : 2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi) =
              2 * Real.pi * (k : ℝ) * (q : ℝ) * (h : ℝ) / (e₀ : ℝ) - 2 * Real.pi * (k : ℝ) * phi := by ring
          rw [ha, Real.cos_sub]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, add_div]
        dsimp only [Ck, Sk]; ring
      rw [abs_mul, abs_of_nonneg hw0, hcos_exp]
      have hcs : |Ck k * Real.cos (2 * Real.pi * (k : ℝ) * phi) + Sk k * Real.sin (2 * Real.pi * (k : ℝ) * phi)| ≤
          Real.sqrt (Ck k ^ 2 + Sk k ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        refine Real.sqrt_le_sqrt ?_
        have htrig : Real.cos (2 * Real.pi * (k : ℝ) * phi) ^ 2 + Real.sin (2 * Real.pi * (k : ℝ) * phi) ^ 2 = 1 :=
          Real.cos_sq_add_sin_sq _
        have hsq_nn : 0 ≤ (Ck k * Real.sin (2 * Real.pi * (k : ℝ) * phi) - Sk k * Real.cos (2 * Real.pi * (k : ℝ) * phi)) ^ 2 :=
          sq_nonneg _
        nlinarith only [htrig, hsq_nn]
      calc (1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) *
              |Ck k * Real.cos (2 * Real.pi * (k : ℝ) * phi) + Sk k * Real.sin (2 * Real.pi * (k : ℝ) * phi)|
          ≤ 1 * Real.sqrt (Ck k ^ 2 + Sk k ^ 2) := mul_le_mul hw1 hcs (abs_nonneg _) (by norm_num)
        _ = Real.sqrt (Ck k ^ 2 + Sk k ^ 2) := one_mul _
    have hsum_sqrt : (15 : ℝ) / 32 ≤ ∑ k ∈ Finset.Icc 1 M, Real.sqrt (Ck k ^ 2 + Sk k ^ 2) := by
      have h1 : (15 : ℝ) / 32 ≤ |∑ k ∈ Finset.Icc 1 M,
          (1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) *
          ((∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi))) / (N : ℝ))| := by
        have h2 : (15 : ℝ) / 32 ≤ -(∑ k ∈ Finset.Icc 1 M,
            (1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) *
            ((∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi))) / (N : ℝ))) := by
          linarith only [havg]
        exact le_trans h2 (neg_le_abs _)
      exact le_trans h1 (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hterm_le))
    have hcs_M := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 M) (f := fun k => Real.sqrt (Ck k ^ 2 + Sk k ^ 2))
    have hcard_Icc : (Finset.Icc 1 M).card = M := by simp
    rw [hcard_Icc] at hcs_M
    have hsq_eq : ∑ k ∈ Finset.Icc 1 M, Real.sqrt (Ck k ^ 2 + Sk k ^ 2) ^ 2 = E_fn q :=
      Finset.sum_congr rfl fun k _ => Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [hsq_eq] at hcs_M
    have hsq_lb : ((15 : ℝ) / 32) ^ 2 ≤ (M : ℝ) * E_fn q :=
      le_trans (pow_le_pow_left₀ (by norm_num) hsum_sqrt 2) hcs_M
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hsq_lb, hM_rpos]
  set A_lo : ℕ := X / 16 + 1
  have hAX : A_lo ≤ X := by dsimp only [A_lo]; omega
  have hQ_sub : Qset ⊆ Finset.Icc A_lo X := Finset.filter_subset _ _
  have hsum_le_Icc : ∑ q ∈ Qset, E_fn q ≤ ∑ n ∈ Finset.Icc A_lo X, E_fn n :=
    Finset.sum_le_sum_of_subset_of_nonneg hQ_sub fun n _ _ => hE_nn n
  have hsum_Icc_ub : ∑ n ∈ Finset.Icc A_lo X, E_fn n ≤
      ((M : ℝ) / (N : ℝ)) * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ))) := by
    have hrew : ∑ n ∈ Finset.Icc A_lo X, E_fn n =
        (1 / ((N : ℝ) ^ 2)) * ∑ k ∈ Finset.Icc 1 M, ∑ h₁ ∈ H, ∑ h₂ ∈ H,
          ∑ n ∈ Finset.Icc A_lo X, Real.cos (2 * Real.pi * (n : ℝ) * ((k : ℝ) * ((h₁ : ℝ) - (h₂ : ℝ)) / (e₀ : ℝ))) := by
      let g : ℕ → ℕ → ℕ → ℕ → ℝ := fun n k h₁ h₂ =>
        Real.cos (2 * Real.pi * (n : ℝ) * ((k : ℝ) * ((h₁ : ℝ) - (h₂ : ℝ)) / (e₀ : ℝ)))
      have hstep : ∀ n ∈ Finset.Icc A_lo X, E_fn n =
          (1 / ((N : ℝ) ^ 2)) * ∑ k ∈ Finset.Icc 1 M, ∑ h₁ ∈ H, ∑ h₂ ∈ H, g n k h₁ h₂ := fun n _ => by
        dsimp only [E_fn, g]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hdiv : ((∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) * (h : ℝ) / (e₀ : ℝ))) / (N : ℝ)) ^ 2 +
            ((∑ h ∈ H, Real.sin (2 * Real.pi * (k : ℝ) * (n : ℝ) * (h : ℝ) / (e₀ : ℝ))) / (N : ℝ)) ^ 2 =
            (1 / ((N : ℝ) ^ 2)) *
              ((∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) * (h : ℝ) / (e₀ : ℝ))) ^ 2 +
               (∑ h ∈ H, Real.sin (2 * Real.pi * (k : ℝ) * (n : ℝ) * (h : ℝ) / (e₀ : ℝ))) ^ 2) := by ring
        rw [hdiv]
        congr 1
        rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h₂ _ => ?_
        have hsub := Real.cos_sub (2 * Real.pi * (k : ℝ) * (n : ℝ) * (h₁ : ℝ) / (e₀ : ℝ))
          (2 * Real.pi * (k : ℝ) * (n : ℝ) * (h₂ : ℝ) / (e₀ : ℝ))
        have harg : 2 * Real.pi * (k : ℝ) * (n : ℝ) * (h₁ : ℝ) / (e₀ : ℝ) -
            2 * Real.pi * (k : ℝ) * (n : ℝ) * (h₂ : ℝ) / (e₀ : ℝ) =
            2 * Real.pi * (n : ℝ) * ((k : ℝ) * ((h₁ : ℝ) - (h₂ : ℝ)) / (e₀ : ℝ)) := by ring
        rw [harg] at hsub; linarith only [hsub]
      calc ∑ n ∈ Finset.Icc A_lo X, E_fn n
          = ∑ n ∈ Finset.Icc A_lo X, (1 / ((N : ℝ) ^ 2)) * ∑ k ∈ Finset.Icc 1 M, ∑ h₁ ∈ H, ∑ h₂ ∈ H, g n k h₁ h₂ :=
            Finset.sum_congr rfl hstep
        _ = (1 / ((N : ℝ) ^ 2)) * ∑ n ∈ Finset.Icc A_lo X, ∑ k ∈ Finset.Icc 1 M, ∑ h₁ ∈ H, ∑ h₂ ∈ H, g n k h₁ h₂ :=
            (Finset.mul_sum _ _ _).symm
        _ = (1 / ((N : ℝ) ^ 2)) * ∑ k ∈ Finset.Icc 1 M, ∑ h₁ ∈ H, ∑ h₂ ∈ H, ∑ n ∈ Finset.Icc A_lo X, g n k h₁ h₂ := by
            rw [sum_comm4_130]
    rw [hrew]
    have hinner_h1 : ∀ k ∈ Finset.Icc 1 M, ∀ h₁ ∈ H,
        ∑ h₂ ∈ H, ∑ n ∈ Finset.Icc A_lo X,
          Real.cos (2 * Real.pi * (n : ℝ) * ((k : ℝ) * ((h₁ : ℝ) - (h₂ : ℝ)) / (e₀ : ℝ))) ≤
        (X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ)) := fun k hk h₁ hh₁ => by
      have hk_lo : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_hi : k ≤ M := (Finset.mem_Icc.mp hk).2
      have hsplit : ∑ h₂ ∈ H, ∑ n ∈ Finset.Icc A_lo X,
            Real.cos (2 * Real.pi * (n : ℝ) * ((k : ℝ) * ((h₁ : ℝ) - (h₂ : ℝ)) / (e₀ : ℝ))) =
          (∑ n ∈ Finset.Icc A_lo X, Real.cos (2 * Real.pi * (n : ℝ) * ((k : ℝ) * ((h₁ : ℝ) - (h₁ : ℝ)) / (e₀ : ℝ)))) +
          ∑ h₂ ∈ H.erase h₁, ∑ n ∈ Finset.Icc A_lo X,
            Real.cos (2 * Real.pi * (n : ℝ) * ((k : ℝ) * ((h₁ : ℝ) - (h₂ : ℝ)) / (e₀ : ℝ))) :=
        (Finset.add_sum_erase H _ hh₁).symm
      rw [hsplit]
      have hdiag : ∑ n ∈ Finset.Icc A_lo X,
            Real.cos (2 * Real.pi * (n : ℝ) * ((k : ℝ) * ((h₁ : ℝ) - (h₁ : ℝ)) / (e₀ : ℝ))) ≤ (X : ℝ) := by
        simp only [sub_self, mul_zero, zero_div, Real.cos_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard_le : (Finset.Icc A_lo X).card ≤ X := by rw [Nat.card_Icc]; dsimp only [A_lo]; omega
        exact_mod_cast hcard_le
      have hoff : ∀ h₂ ∈ H.erase h₁,
          ∑ n ∈ Finset.Icc A_lo X,
            Real.cos (2 * Real.pi * (n : ℝ) * ((k : ℝ) * ((h₁ : ℝ) - (h₂ : ℝ)) / (e₀ : ℝ))) ≤
          (e₀ : ℝ) / ((Int.natAbs ((h₁ : ℤ) - (h₂ : ℤ)) : ℕ) : ℝ) := fun h₂ hh₂ => by
        have hne : h₂ ≠ h₁ := (Finset.mem_erase.mp hh₂).1
        have hh₂_H : h₂ ∈ H := (Finset.mem_erase.mp hh₂).2
        set d_nat : ℕ := Int.natAbs ((h₁ : ℤ) - (h₂ : ℤ))
        have hd_pos : 1 ≤ d_nat := by dsimp only [d_nat]; omega
        have hd_le_U : d_nat ≤ U := by
          have h1 := hH_sub h₁ hh₁; have h2 := hH_sub h₂ hh₂_H
          dsimp only [d_nat]; omega
        have hd_cast : |(h₁ : ℝ) - (h₂ : ℝ)| = (d_nat : ℝ) := by
          rcases le_total h₁ h₂ with hle | hle
          · have hd_eq : d_nat = h₂ - h₁ := by dsimp only [d_nat]; omega
            rw [hd_eq, Nat.cast_sub hle, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hle))]; ring
          · have hd_eq : d_nat = h₁ - h₂ := by dsimp only [d_nat]; omega
            rw [hd_eq, Nat.cast_sub hle, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
        set θ : ℝ := (k : ℝ) * ((h₁ : ℝ) - (h₂ : ℝ)) / (e₀ : ℝ)
        have hθ_abs : |θ| = (k : ℝ) * (d_nat : ℝ) / (e₀ : ℝ) := by
          dsimp only [θ]
          rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), hd_cast, abs_of_pos (by exact_mod_cast he0)]
        have hθ_lt_half : |θ| < 1 / 2 := by
          rw [hθ_abs, div_lt_iff₀ (by exact_mod_cast he0 : (0 : ℝ) < (e₀ : ℝ))]
          have hprod_le : 2 * (k * d_nat) < e₀ := by
            calc 2 * (k * d_nat) ≤ 2 * (M * U) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hk_hi hd_le_U)
              _ = 2 * M * U := by ring
              _ < e₀ := hMU_lt
          have hprod_r : 2 * ((k : ℝ) * (d_nat : ℝ)) < (e₀ : ℝ) := by exact_mod_cast hprod_le
          linarith only [hprod_r]
        have hθ_pos : 0 < |θ| := by rw [hθ_abs]; positivity
        have hsin_ge : 2 * |θ| ≤ |Real.sin (Real.pi * θ)| := by
          refine two_mul_le_abs_sin_pi_130 θ |θ| hθ_pos.le hθ_lt_half.le fun m => ?_
          rcases lt_trichotomy m 0 with hm | hm | hm
          · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
            have hlo : 1 - |θ| ≤ θ - (m : ℝ) := by have := neg_abs_le θ; linarith only [this, hm1]
            have : |θ| ≤ 1 - |θ| := by linarith only [hθ_lt_half]
            exact le_trans (by linarith only [this]) (le_trans hlo (le_abs_self _))
          · rw [hm, Int.cast_zero, sub_zero]
          · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            have hhi : θ - (m : ℝ) ≤ -(1 - |θ|) := by have := le_abs_self θ; linarith only [this, hm1]
            have : |θ| ≤ 1 - |θ| := by linarith only [hθ_lt_half]
            have hneg : 1 - |θ| ≤ |θ - (m : ℝ)| := le_trans (by linarith only [hhi]) (neg_le_abs _)
            linarith only [this, hneg]
        have hsin_ne : Real.sin (Real.pi * θ) ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hsin_ge)
        have hcos_le := le_trans (le_abs_self _) (abs_sum_cos_Icc_le_130 A_lo X hAX θ hsin_ne)
        have hinv_le : 1 / |Real.sin (Real.pi * θ)| ≤ (e₀ : ℝ) / (d_nat : ℝ) := by
          have h2θ_ge : (d_nat : ℝ) / (e₀ : ℝ) ≤ 2 * |θ| := by
            rw [hθ_abs]
            have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_lo
            have h1 : (d_nat : ℝ) ≤ 2 * ((k : ℝ) * (d_nat : ℝ)) := by nlinarith only [hk_ge1, show (0 : ℝ) ≤ (d_nat : ℝ) by positivity]
            have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (e₀ : ℝ))
            rwa [mul_div_assoc] at h2
          calc 1 / |Real.sin (Real.pi * θ)|
              ≤ 1 / ((d_nat : ℝ) / (e₀ : ℝ)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (le_trans h2θ_ge hsin_ge)
            _ = (e₀ : ℝ) / (d_nat : ℝ) := by field_simp [(by exact_mod_cast hd_pos : (0 : ℝ) < (d_nat : ℝ)).ne',
                (by exact_mod_cast he0 : (0 : ℝ) < (e₀ : ℝ)).ne']
        exact le_trans hcos_le hinv_le
      set H_lt := (H.erase h₁).filter (fun h₂ => h₂ < h₁)
      set H_gt := (H.erase h₁).filter (fun h₂ => ¬ h₂ < h₁)
      have hsum_er : ∑ h₂ ∈ H.erase h₁, (e₀ : ℝ) / ((Int.natAbs ((h₁ : ℤ) - (h₂ : ℤ)) : ℕ) : ℝ) ≤
          4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ)) := by
        have hsp : ∑ h₂ ∈ H.erase h₁, (e₀ : ℝ) / ((Int.natAbs ((h₁ : ℤ) - (h₂ : ℤ)) : ℕ) : ℝ) =
            (e₀ : ℝ) * (∑ h₂ ∈ H_lt, (1 : ℝ) / ((Int.natAbs ((h₁ : ℤ) - (h₂ : ℤ)) : ℕ) : ℝ)) +
            (e₀ : ℝ) * (∑ h₂ ∈ H_gt, (1 : ℝ) / ((Int.natAbs ((h₁ : ℤ) - (h₂ : ℤ)) : ℕ) : ℝ)) := by
          rw [← Finset.sum_filter_add_sum_filter_not (H.erase h₁) (fun h₂ => h₂ < h₁),
              Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hsp]
        have hlt_bd : ∑ h₂ ∈ H_lt, (1 : ℝ) / ((Int.natAbs ((h₁ : ℤ) - (h₂ : ℤ)) : ℕ) : ℝ) ≤ 2 + Real.log (N : ℝ) := by
          refine sum_inv_inj_le_130 H_lt N hN_pos
            (le_trans (Finset.card_filter_le _ _) (Finset.card_erase_le))
            (fun h₂ => Int.natAbs ((h₁ : ℤ) - (h₂ : ℤ)))
            (fun h₂ hh₂ => by have := (Finset.mem_filter.mp hh₂).2; omega)
            (fun x hx y hy hxy => by
              have hx1 := (Finset.mem_filter.mp hx).2; have hy1 := (Finset.mem_filter.mp hy).2
              dsimp only at hxy; omega)
        have hgt_bd : ∑ h₂ ∈ H_gt, (1 : ℝ) / ((Int.natAbs ((h₁ : ℤ) - (h₂ : ℤ)) : ℕ) : ℝ) ≤ 2 + Real.log (N : ℝ) := by
          refine sum_inv_inj_le_130 H_gt N hN_pos
            (le_trans (Finset.card_filter_le _ _) (Finset.card_erase_le))
            (fun h₂ => Int.natAbs ((h₁ : ℤ) - (h₂ : ℤ)))
            (fun h₂ hh₂ => by
              have hne := (Finset.mem_erase.mp (Finset.mem_filter.mp hh₂).1).1
              have hge := not_lt.mp (Finset.mem_filter.mp hh₂).2
              omega)
            (fun x hx y hy hxy => by
              have hnx := (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1
              have hgx := not_lt.mp (Finset.mem_filter.mp hx).2
              have hny := (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).1
              have hgy := not_lt.mp (Finset.mem_filter.mp hy).2
              dsimp only at hxy; omega)
        have he0_nn : (0 : ℝ) ≤ (e₀ : ℝ) := Nat.cast_nonneg _
        have hlog_nn : 0 ≤ 2 + Real.log (N : ℝ) := by
          have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN_pos)
          linarith only [this]
        nlinarith only [hlt_bd, hgt_bd, he0_nn, hlog_nn]
      linarith only [hdiag, le_trans (Finset.sum_le_sum hoff) hsum_er]
    have htot : ∑ k ∈ Finset.Icc 1 M, ∑ h₁ ∈ H, ∑ h₂ ∈ H,
          ∑ n ∈ Finset.Icc A_lo X, Real.cos (2 * Real.pi * (n : ℝ) * ((k : ℝ) * ((h₁ : ℝ) - (h₂ : ℝ)) / (e₀ : ℝ))) ≤
        (M : ℝ) * (N : ℝ) * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ))) := by
      calc _ ≤ ∑ k ∈ Finset.Icc 1 M, ∑ _h₁ ∈ H, ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ))) :=
            Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun h₁ hh₁ => hinner_h1 k hk h₁ hh₁
        _ = (M : ℝ) * (N : ℝ) * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ))) := by
            simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; push_cast; simp [N]; ring
    calc (1 / (N : ℝ) ^ 2) * _
        ≤ (1 / (N : ℝ) ^ 2) * ((M : ℝ) * (N : ℝ) * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ)))) :=
          mul_le_mul_of_nonneg_left htot (by positivity)
      _ = ((M : ℝ) / (N : ℝ)) * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ))) := by
          field_simp [hN_rpos.ne']
  by_contra hnone; push Not at hnone
  have hlb_sum : (Qset.card : ℝ) * (1 / (16 * (M : ℝ))) ≤ ∑ q ∈ Qset, E_fn q := by
    calc (Qset.card : ℝ) * (1 / (16 * (M : ℝ)))
        = ∑ _q ∈ Qset, (1 / (16 * (M : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ Qset, E_fn q := Finset.sum_le_sum fun q hq => by
          refine hmiss_lb q hq ?_
          intro hall
          obtain ⟨b, hb⟩ := hnone q hq
          obtain ⟨h, hh, h1, h2⟩ := hall b
          exact absurd h2 (not_lt.mpr (hb h hh h1))
  have hcomb : ((X : ℝ) / (4 * Real.log (X : ℝ))) * (1 / (16 * (M : ℝ))) ≤
      ((M : ℝ) / (N : ℝ)) * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ))) :=
    le_trans (mul_le_mul_of_nonneg_right hQ_ge (by positivity))
      (le_trans hlb_sum (le_trans hsum_le_Icc hsum_Icc_ub))
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hmul := mul_le_mul_of_nonneg_left hcomb (show (0 : ℝ) ≤ 64 * (M : ℝ) * (N : ℝ) * Real.log (X : ℝ) by positivity)
  have hlhs_simp : (64 * (M : ℝ) * (N : ℝ) * Real.log (X : ℝ)) *
      (((X : ℝ) / (4 * Real.log (X : ℝ))) * (1 / (16 * (M : ℝ)))) = (N : ℝ) * (X : ℝ) := by
    field_simp [hlogX_pos.ne', hM_rpos.ne']; ring
  have hrhs_simp : (64 * (M : ℝ) * (N : ℝ) * Real.log (X : ℝ)) *
      (((M : ℝ) / (N : ℝ)) * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ)))) =
      64 * (M : ℝ) ^ 2 * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ))) * Real.log (X : ℝ) := by
    field_simp [hN_rpos.ne']
  rw [hlhs_simp, hrhs_simp] at hmul
  linarith only [hmul, hN_big]


/-! ### Sub-part 4B: Squarefull radical, squarefree splitting, and prime-count bound -/

def rad130 (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

def sqfullPrimes130 (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => 2 ≤ n.factorization p)

def sfPrimes130 (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => n.factorization p = 1)

def sqfullRad130 (n : ℕ) : ℕ :=
  ∏ p ∈ sqfullPrimes130 n, p

def sfPart130 (n : ℕ) : ℕ :=
  ∏ p ∈ sfPrimes130 n, p

def sqPart130 (n : ℕ) : ℕ :=
  ∏ p ∈ sqfullPrimes130 n, p ^ n.factorization p

lemma rad130_pos (n : ℕ) : 0 < rad130 n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma sqfullRad130_pos (n : ℕ) : 0 < sqfullRad130 n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

lemma sfPart130_pos (n : ℕ) : 0 < sfPart130 n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

lemma sqPart130_pos (n : ℕ) : 0 < sqPart130 n :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

lemma rad130_dvd_of_dvd {m n : ℕ} (hn : n ≠ 0) (hdvd : m ∣ n) :
    rad130 m ∣ rad130 n := by
  refine Finset.prod_dvd_prod_of_subset _ _ id ?_
  intro p hp
  rcases Nat.mem_primeFactors.mp hp with ⟨hpr, hpm, _⟩
  exact Nat.mem_primeFactors.mpr ⟨hpr, dvd_trans hpm hdvd, hn⟩

lemma sqfullPrimes130_subset_of_dvd {m n : ℕ} (hn : n ≠ 0) (hdvd : m ∣ n) :
    sqfullPrimes130 m ⊆ sqfullPrimes130 n := by
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hpm, h2⟩
  rcases Nat.mem_primeFactors.mp hpm with ⟨hpr, hpdvd, hm0⟩
  have hle : m.factorization p ≤ n.factorization p :=
    (Nat.factorization_le_iff_dvd hm0 hn).mpr hdvd p
  exact Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hpr, dvd_trans hpdvd hdvd, hn⟩, le_trans h2 hle⟩

lemma sqfullRad130_dvd_of_dvd {m n : ℕ} (hn : n ≠ 0) (hdvd : m ∣ n) :
    sqfullRad130 m ∣ sqfullRad130 n :=
  Finset.prod_dvd_prod_of_subset _ _ id (sqfullPrimes130_subset_of_dvd hn hdvd)

lemma sfPart130_dvd_rad130 (n : ℕ) : sfPart130 n ∣ rad130 n :=
  Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)

lemma sfPart130_mul_sqPart130 {n : ℕ} (hn : n ≠ 0) :
    sfPart130 n * sqPart130 n = n := by
  have hsf_eq : sfPart130 n = ∏ p ∈ sfPrimes130 n, p ^ n.factorization p := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2, pow_one]
  have hsq_eq : sqfullPrimes130 n = n.primeFactors.filter (fun p => ¬ n.factorization p = 1) := by
    ext p
    simp only [sqfullPrimes130, Finset.mem_filter]
    constructor
    · rintro ⟨hp, h2⟩; exact ⟨hp, by omega⟩
    · rintro ⟨hp, hne1⟩
      have hge1 : 1 ≤ n.factorization p :=
        Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hn
          (Nat.dvd_of_mem_primeFactors hp)
      exact ⟨hp, by omega⟩
  rw [hsf_eq, sqPart130, hsq_eq, sfPrimes130, Finset.prod_filter_mul_prod_filter_not]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

lemma card_fact_le_prod_primes_130 {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    S.card.factorial ≤ ∏ p ∈ S, p := by
  let emb : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  have himg : Finset.univ.map emb.toEmbedding = S := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨i, rfl⟩; exact S.orderEmbOfFin_mem rfl i
    · intro hx
      have hrange : Set.range emb = (S : Set ℕ) := S.range_orderEmbOfFin rfl
      have hmem : x ∈ Set.range emb := hrange.symm ▸ hx
      exact hmem
  have hprod_eq : ∏ p ∈ S, p = ∏ i : Fin S.card, emb i := by
    conv_lhs => rw [← himg]
    rw [Finset.prod_map]; rfl
  rw [hprod_eq]
  have hge : ∀ i : Fin S.card, i.val + 1 ≤ emb i := by
    intro i
    induction h : i.val generalizing i with
    | zero =>
      have hp := hS (emb i) (S.orderEmbOfFin_mem rfl i)
      have := hp.two_le; omega
    | succ k ih =>
      let prev : Fin S.card := ⟨k, by omega⟩
      have hlt : emb prev < emb i :=
        emb.strictMono (by change prev.val < i.val; dsimp only [prev]; omega)
      have hprev := ih prev rfl
      omega
  have hfact : S.card.factorial = ∏ i : Fin S.card, (i.val + 1) := by
    induction S.card with
    | zero => simp
    | succ k ihk =>
      rw [Nat.factorial_succ, Fin.prod_univ_castSucc, ihk]
      simp [mul_comm]
  rw [hfact]
  exact Finset.prod_le_prod fun i _ => hge i

lemma log_le_half_self_130 {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have hlog2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < x / 2 by positivity)
  rw [Real.log_div hx.ne' (by norm_num)] at h1
  linarith

lemma log_le_sqrt_self_130 {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 := log_le_half_self_130 hs_pos
  rw [Real.log_sqrt hx.le] at h1
  linarith

lemma card_primes_le_four_W_div_logW {P : Finset ℕ} {W : ℝ}
    (hP : ∀ p ∈ P, p.Prime)
    (hW_ge_prod : Real.log ((∏ p ∈ P, p : ℕ) : ℝ) ≤ W) (hW_100 : 100 ≤ W) :
    (P.card : ℝ) ≤ 4 * W / Real.log W := by
  set k : ℕ := P.card
  have hW_pos : 0 < W := by linarith
  have hlogW_pos : 0 < Real.log W := Real.log_pos (by linarith)
  have hlogW_gt1 : 1 < Real.log W := by
    have he3 : Real.exp 1 < 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h1 := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le he3 hW_100)
    rwa [Real.log_exp] at h1
  by_contra hgt; push Not at hgt
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_trans (by positivity) hgt
  have hlogW_le_sqrt : Real.log W ≤ Real.sqrt W := log_le_sqrt_self_130 hW_pos
  have hke_ge : Real.sqrt W ≤ (k : ℝ) / Real.exp 1 := by
    have he4 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    have h1 : W / Real.log W ≤ (k : ℝ) / Real.exp 1 := by
      rw [div_le_div_iff₀ hlogW_pos (Real.exp_pos 1)]
      have hmul : 4 * W < (k : ℝ) * Real.log W := (div_lt_iff₀ hlogW_pos).mp hgt
      nlinarith
    have h2 : Real.sqrt W ≤ W / Real.log W := by
      rw [le_div_iff₀ hlogW_pos]
      have hsq : Real.sqrt W * Real.sqrt W = W := Real.mul_self_sqrt hW_pos.le
      nlinarith [Real.sqrt_nonneg W]
    exact le_trans h2 h1
  have hprod_pos : 0 < ∏ p ∈ P, p := Finset.prod_pos fun p hp => (hP p hp).pos
  have hk_fact : (k.factorial : ℝ) ≤ Real.exp W := by
    have h1 : k.factorial ≤ ∏ p ∈ P, p := card_fact_le_prod_primes_130 hP
    have h2 : ((∏ p ∈ P, p : ℕ) : ℝ) ≤ Real.exp W := by
      have hr_pos : (0 : ℝ) < ((∏ p ∈ P, p : ℕ) : ℝ) := by exact_mod_cast hprod_pos
      rw [← Real.exp_log hr_pos]
      exact Real.exp_le_exp.mpr hW_ge_prod
    exact le_trans (by exact_mod_cast h1) h2
  have hpow_le : ((k : ℝ) / Real.exp 1) ^ k ≤ Real.exp W := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one, div_le_iff₀ (Real.exp_pos _)]
    have hpf : (k : ℝ) ^ k ≤ Real.exp (k : ℝ) * (k.factorial : ℝ) := by
      have h := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
      have hfp : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      exact (div_le_iff₀ hfp).mp h
    calc (k : ℝ) ^ k ≤ Real.exp (k : ℝ) * (k.factorial : ℝ) := hpf
      _ ≤ Real.exp (k : ℝ) * Real.exp W := mul_le_mul_of_nonneg_left hk_fact (Real.exp_pos _).le
      _ = Real.exp W * Real.exp (k : ℝ) := by ring
  have hlog_le : (k : ℝ) * Real.log ((k : ℝ) / Real.exp 1) ≤ W := by
    have h1 := Real.log_le_log (pow_pos (div_pos hk_pos (Real.exp_pos 1)) k) hpow_le
    rwa [Real.log_pow, Real.log_exp] at h1
  have hlog_ge : Real.log W / 2 ≤ Real.log ((k : ℝ) / Real.exp 1) := by
    have h1 := Real.log_le_log (Real.sqrt_pos.mpr hW_pos) hke_ge
    rwa [Real.log_sqrt hW_pos.le] at h1
  have hmul : 4 * W < (k : ℝ) * Real.log W := (div_lt_iff₀ hlogW_pos).mp hgt
  have hprod_le : (k : ℝ) * (Real.log W / 2) ≤ (k : ℝ) * Real.log ((k : ℝ) / Real.exp 1) :=
    mul_le_mul_of_nonneg_left hlog_ge hk_pos.le
  linarith

/-! ### Sub-part 4C: Composite modulus `Q₀` using squarefull radical `S` -/

lemma composite_modulus_Q0_bounds {a b c d : ℕ} {W L_R : ℝ}
    (hc : 2 ≤ c) (hd : 2 ≤ d) (hcop_abc : (a * b).Coprime c)
    (hW_sq : Real.log (sqfullRad130 (a * b * c) : ℝ) ≤ W)
    (hLR_rad : Real.log (rad130 (a * b * c) : ℝ) ≤ L_R)
    (hLR_small : L_R ≤ Real.log (c : ℝ) / 10)
    (hH_lo : 3 * (d : ℝ) * W ≤ Real.log (c : ℝ))
    (hH_hi : Real.log (c : ℝ) ≤ 3 * ((d : ℝ) + 1) * W) :
    ∃ Q₀ : ℕ, 1 ≤ Q₀ ∧ Q₀ ^ d ∣ c ∧ (a * b).Coprime Q₀ ∧
      W ≤ Real.log (Q₀ : ℝ) ∧ Real.log (Q₀ : ℝ) ≤ 5 * W := by
  let Q₀ : ℕ := ∏ p ∈ sqfullPrimes130 c, p ^ (c.factorization p / d)
  have hQ0_pos : 1 ≤ Q₀ := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
  have hab_ne0 : a * b ≠ 0 := by
    intro h0; rw [h0, Nat.coprime_zero_left] at hcop_abc; omega
  have habc_ne0 : a * b * c ≠ 0 := mul_ne_zero hab_ne0 (by omega)
  have hQ0_dvd_sq : Q₀ ^ d ∣ sqPart130 c := by
    dsimp only [Q₀, sqPart130]
    rw [← Finset.prod_pow]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p _ => ?_
    rw [← pow_mul, mul_comm _ d]
    exact Nat.pow_dvd_pow p (Nat.mul_div_le (c.factorization p) d)
  have hQ0_dvd : Q₀ ^ d ∣ c :=
    dvd_trans hQ0_dvd_sq ⟨sfPart130 c, by rw [mul_comm, sfPart130_mul_sqPart130 (by omega)]⟩
  have hcop_Q0 : (a * b).Coprime Q₀ := by
    have hQ0_dvd_c : Q₀ ∣ c :=
      dvd_trans (dvd_pow_self Q₀ (by omega : d ≠ 0)) hQ0_dvd
    exact hcop_abc.coprime_dvd_right hQ0_dvd_c
  have hsf_le_R : sfPart130 c ≤ rad130 (a * b * c) :=
    Nat.le_of_dvd (rad130_pos _)
      (dvd_trans (sfPart130_dvd_rad130 c) (rad130_dvd_of_dvd habc_ne0 (dvd_mul_left c (a * b))))
  have hsq_le_S : sqfullRad130 c ≤ sqfullRad130 (a * b * c) :=
    Nat.le_of_dvd (sqfullRad130_pos _)
      (sqfullRad130_dvd_of_dvd habc_ne0 (dvd_mul_left c (a * b)))
  have hsqPart_le : sqPart130 c ≤ Q₀ ^ d * (sqfullRad130 (a * b * c)) ^ d := by
    calc sqPart130 c = ∏ p ∈ sqfullPrimes130 c, p ^ c.factorization p := rfl
      _ ≤ ∏ p ∈ sqfullPrimes130 c, (p ^ (d * (c.factorization p / d)) * p ^ d) := by
          refine Finset.prod_le_prod fun p hp => ?_
          rw [← Nat.pow_add]
          refine Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos ?_
          have hmod : c.factorization p % d < d := Nat.mod_lt _ (by omega)
          have hdiv := Nat.div_add_mod (c.factorization p) d
          omega
      _ = (∏ p ∈ sqfullPrimes130 c, (p ^ (c.factorization p / d)) ^ d) *
            (∏ p ∈ sqfullPrimes130 c, p) ^ d := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow]
          congr 1
          refine Finset.prod_congr rfl fun p _ => ?_
          rw [← pow_mul, mul_comm]
      _ = Q₀ ^ d * (sqfullRad130 c) ^ d := by rw [Finset.prod_pow]; rfl
      _ ≤ Q₀ ^ d * (sqfullRad130 (a * b * c)) ^ d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsq_le_S d)
  have hc_le : c ≤ rad130 (a * b * c) * (Q₀ ^ d * (sqfullRad130 (a * b * c)) ^ d) := by
    conv_lhs => rw [← sfPart130_mul_sqPart130 (by omega : c ≠ 0)]
    exact Nat.mul_le_mul hsf_le_R hsqPart_le
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hQ0_rpos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ0_pos
  have hR_rpos : (0 : ℝ) < (rad130 (a * b * c) : ℝ) := by exact_mod_cast rad130_pos _
  have hS_rpos : (0 : ℝ) < (sqfullRad130 (a * b * c) : ℝ) := by exact_mod_cast sqfullRad130_pos _
  have hW_nn : 0 ≤ W := by
    have : 0 ≤ Real.log (sqfullRad130 (a * b * c) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast sqfullRad130_pos _)
    linarith
  have hdW_nn : 0 ≤ (d : ℝ) * W := mul_nonneg hd_pos.le hW_nn
  have hlog_lo : W ≤ Real.log (Q₀ : ℝ) := by
    have hcr : (c : ℝ) ≤ (rad130 (a * b * c) : ℝ) *
        ((Q₀ : ℝ) ^ d * (sqfullRad130 (a * b * c) : ℝ) ^ d) := by exact_mod_cast hc_le
    have hlog := Real.log_le_log (by exact_mod_cast (by omega : 0 < c)) hcr
    rw [Real.log_mul hR_rpos.ne' (mul_ne_zero (pow_ne_zero _ hQ0_rpos.ne') (pow_ne_zero _ hS_rpos.ne')),
        Real.log_mul (pow_ne_zero _ hQ0_rpos.ne') (pow_ne_zero _ hS_rpos.ne'),
        Real.log_pow, Real.log_pow] at hlog
    have hdS : (d : ℝ) * Real.log (sqfullRad130 (a * b * c) : ℝ) ≤ (d : ℝ) * W :=
      mul_le_mul_of_nonneg_left hW_sq hd_pos.le
    have hdQ : (d : ℝ) * W ≤ (d : ℝ) * Real.log (Q₀ : ℝ) := by linarith
    exact le_of_mul_le_mul_left hdQ hd_pos
  have hlog_hi : Real.log (Q₀ : ℝ) ≤ 5 * W := by
    have hle_c : Q₀ ^ d ≤ c := Nat.le_of_dvd (by omega) hQ0_dvd
    have hcr : (Q₀ : ℝ) ^ d ≤ (c : ℝ) := by exact_mod_cast hle_c
    have hlog := Real.log_le_log (pow_pos hQ0_rpos d) hcr
    rw [Real.log_pow] at hlog
    have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h5d : 3 * ((d : ℝ) + 1) * W ≤ 5 * (d : ℝ) * W := by nlinarith
    have hdQ : (d : ℝ) * Real.log (Q₀ : ℝ) ≤ (d : ℝ) * (5 * W) := by linarith
    exact le_of_mul_le_mul_left hdQ hd_pos
  exact ⟨Q₀, hQ0_pos, hQ0_dvd, hcop_Q0, hlog_lo, hlog_hi⟩

/-! ### Sub-part 4D: Squarefull prime factorization `z = -(a_sf/b_sf) * prod α_k^{e_k}` -/

lemma ab_factorization_setup {a b c : ℕ} {W L_R : ℝ}
    (ha : 1 ≤ a) (hb : a ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hH_10 : 10 ≤ Real.log (c : ℝ))
    (hW_sq : Real.log (sqfullRad130 (a * b * c) : ℝ) ≤ W) (hW_1 : 1 ≤ W)
    (hLR_rad : Real.log (rad130 (a * b * c) : ℝ) ≤ L_R)
    (hLR_small : L_R ≤ Real.log (c : ℝ) / 10)
    (hH_ge_2W : 2 * W ≤ Real.log (c : ℝ)) :
    let s := (sqfullPrimes130 (a * b)).card
    ∃ (α : Fin s → ℕ) (e_vec : Fin s → ℤ) (a_sf b_sf A : ℕ),
      (∀ k : Fin s, (α k).Prime) ∧
      (∀ k : Fin s, α k ∣ a * b) ∧
      1 ≤ a_sf ∧ 1 ≤ b_sf ∧
      a_sf * b_sf ≤ rad130 (a * b * c) ∧
      1 ≤ A ∧
      (∀ k : Fin s, (e_vec k).natAbs ≤ A) ∧
      Real.log (c : ℝ) / (2 * W) ≤ (A : ℝ) ∧
      (A : ℝ) ≤ 3 * Real.log (c : ℝ) ∧
      (∏ k : Fin s, α k) ≤ sqfullRad130 (a * b * c) ∧
      (∏ k : Fin s, (α k) ^ (e_vec k).natAbs) ≤ a * b ∧
      (-(a : ℚ) / (b : ℚ)) =
        -((a_sf : ℚ) / (b_sf : ℚ)) * ∏ k : Fin s, ((α k : ℚ) ^ (e_vec k)) := by
  intro s
  have hb1 : 1 ≤ b := le_trans ha hb
  have hc2 : 2 ≤ c := by omega
  have hab_ne0 : a * b ≠ 0 := by positivity
  let S_ab := sqfullPrimes130 (a * b)
  let emb : Fin s ↪o ℕ := S_ab.orderEmbOfFin rfl
  let α : Fin s → ℕ := fun k => emb k
  have hα_mem : ∀ k : Fin s, α k ∈ S_ab := fun k => S_ab.orderEmbOfFin_mem rfl k
  have hα_prime : ∀ k : Fin s, (α k).Prime := fun k =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hα_mem k)).1
  have hα_dvd : ∀ k : Fin s, α k ∣ a * b := fun k =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (hα_mem k)).1
  have himg_S : Finset.univ.map emb.toEmbedding = S_ab := by
    ext p
    simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨k, rfl⟩; exact hα_mem k
    · intro hp
      have hrange : Set.range emb = (S_ab : Set ℕ) := S_ab.range_orderEmbOfFin rfl
      have hmem : p ∈ Set.range emb := hrange.symm ▸ hp
      exact hmem
  have hprod_Sab : ∀ g : ℕ → ℕ, (∏ k : Fin s, g (α k)) = ∏ p ∈ S_ab, g p := by
    intro g
    conv_rhs => rw [← himg_S]
    rw [Finset.prod_map]; rfl
  let e_vec : Fin s → ℤ := fun k => (a.factorization (α k) : ℤ) - (b.factorization (α k) : ℤ)
  have hdisj_fac : ∀ p : ℕ, a.factorization p = 0 ∨ b.factorization p = 0 := by
    intro p
    by_contra hboth; push Not at hboth
    have hp_pr : p.Prime := by
      by_contra hnp
      exact hboth.1 (Nat.factorization_eq_zero_of_not_prime a hnp)
    have hpa : p ∣ a := hp_pr.dvd_iff_one_le_factorization (by omega) |>.mpr (by omega)
    have hpb : p ∣ b := hp_pr.dvd_iff_one_le_factorization (by omega) |>.mpr (by omega)
    have hp1 : p ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd hpa hpb
    have := hp_pr.two_le
    have := Nat.le_of_dvd (by omega) hp1
    omega
  have he_toNat : ∀ k : Fin s, (e_vec k).toNat = a.factorization (α k) := by
    intro k; dsimp only [e_vec]
    rcases hdisj_fac (α k) with h0 | h0 <;> omega
  have he_neg_toNat : ∀ k : Fin s, (-e_vec k).toNat = b.factorization (α k) := by
    intro k; dsimp only [e_vec]
    rcases hdisj_fac (α k) with h0 | h0 <;> omega
  have he_natAbs : ∀ k : Fin s, (e_vec k).natAbs = (a * b).factorization (α k) := by
    intro k
    have hmul_f : (a * b).factorization (α k) = a.factorization (α k) + b.factorization (α k) := by
      rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
    dsimp only [e_vec]
    rw [hmul_f]
    rcases hdisj_fac (α k) with h0 | h0 <;> omega
  let a_sf : ℕ := sfPart130 a
  let b_sf : ℕ := sfPart130 b
  have ha_sf_pos : 1 ≤ a_sf := sfPart130_pos a
  have hb_sf_pos : 1 ≤ b_sf := sfPart130_pos b
  have hab_sf_le : a_sf * b_sf ≤ rad130 (a * b * c) := by
    have hdisj_sf : Disjoint (sfPrimes130 a) (sfPrimes130 b) := by
      rw [Finset.disjoint_left]
      intro p hpa hpb
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpa).1
      have hda := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpa).1
      have hdb := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpb).1
      exact hpr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hda hdb)
    have hprod_eq : a_sf * b_sf = ∏ p ∈ sfPrimes130 a ∪ sfPrimes130 b, p := by
      dsimp only [a_sf, b_sf, sfPart130]
      exact (Finset.prod_union hdisj_sf).symm
    have hsub : sfPrimes130 a ∪ sfPrimes130 b ⊆ (a * b * c).primeFactors := by
      intro p hp
      rcases Finset.mem_union.mp hp with hpa | hpb
      · rcases Nat.mem_primeFactors.mp (Finset.mem_filter.mp hpa).1 with ⟨hpr, hda, _⟩
        exact Nat.mem_primeFactors.mpr ⟨hpr, dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hda b) c, by positivity⟩
      · rcases Nat.mem_primeFactors.mp (Finset.mem_filter.mp hpb).1 with ⟨hpr, hdb, _⟩
        exact Nat.mem_primeFactors.mpr ⟨hpr, dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdb a) c, by positivity⟩
    rw [hprod_eq]
    exact Nat.le_of_dvd (rad130_pos _) (Finset.prod_dvd_prod_of_subset _ _ id hsub)
  have hprod_a_sq : (∏ k : Fin s, (α k) ^ (e_vec k).toNat) = sqPart130 a := by
    simp_rw [he_toNat]
    rw [hprod_Sab (fun p => p ^ a.factorization p)]
    have hsub : sqfullPrimes130 a ⊆ S_ab :=
      sqfullPrimes130_subset_of_dvd hab_ne0 (dvd_mul_right a b)
    rw [← Finset.prod_subset hsub]
    · rfl
    · intro p hpS hpnot
      have ha_zero : a.factorization p = 0 := by
        rcases hdisj_fac p with h0 | h0
        · exact h0
        · exfalso
          apply hpnot
          rcases Finset.mem_filter.mp hpS with ⟨hpab, h2ab⟩
          have hpr := Nat.prime_of_mem_primeFactors hpab
          have hmul_f : (a * b).factorization p = a.factorization p + b.factorization p := by
            rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
          have h2a : 2 ≤ a.factorization p := by omega
          have hpa : p ∣ a := (hpr.dvd_iff_one_le_factorization (by omega)).mpr (by omega)
          exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpa, by omega⟩, h2a⟩
      simp [ha_zero]
  have hprod_b_sq : (∏ k : Fin s, (α k) ^ (-e_vec k).toNat) = sqPart130 b := by
    simp_rw [he_neg_toNat]
    rw [hprod_Sab (fun p => p ^ b.factorization p)]
    have hsub : sqfullPrimes130 b ⊆ S_ab :=
      sqfullPrimes130_subset_of_dvd hab_ne0 (dvd_mul_left b a)
    rw [← Finset.prod_subset hsub]
    · rfl
    · intro p hpS hpnot
      have hb_zero : b.factorization p = 0 := by
        rcases hdisj_fac p with h0 | h0
        · exfalso
          apply hpnot
          rcases Finset.mem_filter.mp hpS with ⟨hpab, h2ab⟩
          have hpr := Nat.prime_of_mem_primeFactors hpab
          have hmul_f : (a * b).factorization p = a.factorization p + b.factorization p := by
            rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
          have h2b : 2 ≤ b.factorization p := by omega
          have hpb : p ∣ b := (hpr.dvd_iff_one_le_factorization (by omega)).mpr (by omega)
          exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpb, by omega⟩, h2b⟩
        · exact h0
      simp [hb_zero]
  have hprod_ab_le : (∏ k : Fin s, (α k) ^ (e_vec k).natAbs) ≤ a * b := by
    simp_rw [he_natAbs]
    rw [hprod_Sab (fun p => p ^ (a * b).factorization p)]
    change sqPart130 (a * b) ≤ a * b
    exact Nat.le_of_dvd (Nat.mul_pos ha hb1)
      ⟨sfPart130 (a * b), by rw [Nat.mul_comm (sqPart130 (a * b)), sfPart130_mul_sqPart130 hab_ne0]⟩
  have hprod_sq : (∏ k : Fin s, α k) ≤ sqfullRad130 (a * b * c) := by
    rw [hprod_Sab (fun p => p)]
    change sqfullRad130 (a * b) ≤ sqfullRad130 (a * b * c)
    exact Nat.le_of_dvd (sqfullRad130_pos _)
      (sqfullRad130_dvd_of_dvd (by positivity) (dvd_mul_right (a * b) c))
  have hz_rat : -(a : ℚ) / (b : ℚ) =
      -((a_sf : ℚ) / (b_sf : ℚ)) * ∏ k : Fin s, ((α k : ℚ) ^ (e_vec k)) := by
    have hb_qne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hbsf_qne : (b_sf : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hprod_q : (∏ k : Fin s, ((α k : ℚ) ^ (e_vec k))) = (sqPart130 a : ℚ) / (sqPart130 b : ℚ) := by
      have hterm : ∀ k : Fin s, ((α k : ℚ) ^ (e_vec k)) =
          ((α k : ℚ) ^ (e_vec k).toNat) / ((α k : ℚ) ^ (-e_vec k).toNat) := by
        intro k
        have hα_ne : (α k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hα_prime k).ne_zero
        have hexp : e_vec k = ((e_vec k).toNat : ℤ) - ((-e_vec k).toNat : ℤ) := by omega
        conv_lhs => rw [hexp, zpow_sub₀ hα_ne, zpow_natCast, zpow_natCast]
      simp_rw [hterm, div_eq_mul_inv]
      rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      have ha_q : (∏ k : Fin s, ((α k : ℚ) ^ (e_vec k).toNat)) = (sqPart130 a : ℚ) := by
        exact_mod_cast hprod_a_sq
      have hb_q : (∏ k : Fin s, ((α k : ℚ) ^ (-e_vec k).toNat)) = (sqPart130 b : ℚ) := by
        exact_mod_cast hprod_b_sq
      rw [ha_q, hb_q, ← div_eq_mul_inv]
    have ha_eq : (a : ℚ) = (a_sf : ℚ) * (sqPart130 a : ℚ) := by
      exact_mod_cast (sfPart130_mul_sqPart130 (by omega : a ≠ 0)).symm
    have hb_eq : (b : ℚ) = (b_sf : ℚ) * (sqPart130 b : ℚ) := by
      exact_mod_cast (sfPart130_mul_sqPart130 (by omega : b ≠ 0)).symm
    have hbsq_qne : (sqPart130 b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (sqPart130_pos b).ne'
    rw [hprod_q, ha_eq, hb_eq]
    field_simp [hbsf_qne, hbsq_qne]
  set A : ℕ := S_ab.sup (fun p => (a * b).factorization p)
  have hA_ge_abs : ∀ k : Fin s, (e_vec k).natAbs ≤ A := by
    intro k; rw [he_natAbs k]
    exact Finset.le_sup (f := fun p => (a * b).factorization p) (hα_mem k)
  have hA_lo : Real.log (c : ℝ) / (2 * W) ≤ (A : ℝ) := by
    have hb_sq_le : sqPart130 b ≤ (sqfullRad130 (a * b * c)) ^ A := by
      calc sqPart130 b = ∏ k : Fin s, (α k) ^ (-e_vec k).toNat := hprod_b_sq.symm
        _ ≤ ∏ k : Fin s, (α k) ^ A := by
            refine Finset.prod_le_prod fun k _ =>
              Nat.pow_le_pow_right (hα_prime k).pos ?_
            have := hA_ge_abs k; omega
        _ = (∏ k : Fin s, α k) ^ A := Finset.prod_pow _ _ _
        _ ≤ (sqfullRad130 (a * b * c)) ^ A := Nat.pow_le_pow_left hprod_sq A
    have hb_sf_le : b_sf ≤ rad130 (a * b * c) :=
      Nat.le_of_dvd (rad130_pos _)
        (dvd_trans (sfPart130_dvd_rad130 b)
          (rad130_dvd_of_dvd (by positivity) (dvd_mul_of_dvd_left (dvd_mul_left b a) c)))
    have hb_le : b ≤ rad130 (a * b * c) * (sqfullRad130 (a * b * c)) ^ A := by
      conv_lhs => rw [← sfPart130_mul_sqPart130 (by omega : b ≠ 0)]
      exact Nat.mul_le_mul hb_sf_le hb_sq_le
    have h2b_ge_c : (c : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast (by omega : c ≤ 2 * b)
    have hb_r : (b : ℝ) ≤ (rad130 (a * b * c) : ℝ) * (sqfullRad130 (a * b * c) : ℝ) ^ A := by
      exact_mod_cast hb_le
    have hR_pos : (0 : ℝ) < (rad130 (a * b * c) : ℝ) := by exact_mod_cast rad130_pos _
    have hS_pos : (0 : ℝ) < (sqfullRad130 (a * b * c) : ℝ) := by exact_mod_cast sqfullRad130_pos _
    have hlog_c := Real.log_le_log (by exact_mod_cast (by omega : 0 < c)) h2b_ge_c
    rw [Real.log_mul (by norm_num) (by exact_mod_cast (by omega : b ≠ 0))] at hlog_c
    have hlog_b := Real.log_le_log (by exact_mod_cast (by omega : 0 < b)) hb_r
    rw [Real.log_mul hR_pos.ne' (pow_ne_zero A hS_pos.ne'), Real.log_pow] at hlog_b
    have hAW : (A : ℝ) * Real.log (sqfullRad130 (a * b * c) : ℝ) ≤ (A : ℝ) * W :=
      mul_le_mul_of_nonneg_left hW_sq (Nat.cast_nonneg A)
    have hlog2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    rw [div_le_iff₀ (by linarith : 0 < 2 * W)]
    linarith
  have hA_pos : 1 ≤ A := by
    have h1 : (1 : ℝ) ≤ Real.log (c : ℝ) / (2 * W) := (one_le_div (by linarith)).mpr hH_ge_2W
    have hA_ge1 : (1 : ℝ) ≤ (A : ℝ) := le_trans h1 hA_lo
    exact_mod_cast hA_ge1
  have hA_hi : (A : ℝ) ≤ 3 * Real.log (c : ℝ) := by
    have h2A_le_ab : 2 ^ A ≤ a * b := by
      have hA_le_all : ∀ p ∈ S_ab, (a * b).factorization p ≤ Nat.log 2 (a * b) := by
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        have hpow_le : 2 ^ (a * b).factorization p ≤ a * b :=
          le_trans (Nat.pow_le_pow_left hpr.two_le _)
            (Nat.le_of_dvd (Nat.mul_pos ha hb1) (Nat.ordProj_dvd (a * b) p))
        exact Nat.le_log_of_pow_le (by norm_num) hpow_le
      have hA_log : A ≤ Nat.log 2 (a * b) := Finset.sup_le hA_le_all
      exact le_trans (Nat.pow_le_pow_right (by norm_num) hA_log)
        (Nat.pow_log_le_self 2 hab_ne0)
    have h2A_c2 : (2 : ℝ) ^ A ≤ (c : ℝ) ^ (2 : ℕ) := by
      have hab_c2 : a * b ≤ c ^ 2 := by nlinarith [habc]
      exact_mod_cast le_trans h2A_le_ab hab_c2
    have hlog := Real.log_le_log (pow_pos (by norm_num) A) h2A_c2
    rw [Real.log_pow, Real.log_pow] at hlog
    have hlog2_ge : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogc_nn : 0 ≤ Real.log (c : ℝ) := by linarith
    push_cast at hlog
    nlinarith [Nat.cast_nonneg (α := ℝ) A]
  exact ⟨α, e_vec, a_sf, b_sf, A, hα_prime, hα_dvd, ha_sf_pos, hb_sf_pos, hab_sf_le,
    hA_pos, hA_ge_abs, hA_lo, hA_hi, hprod_sq, hprod_ab_le, hz_rat⟩


end Mahler1933RadicalAux
