import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalDigitalFourier
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalMarkovCert4
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHybridFourier
import Mathlib.Analysis.MeanInequalities

/-!
# Major Arcs and Generic Minor Arcs for Decimal Restricted Digits (Maynard Section 9)

This module proves:
1. Exact discrete Fourier discrepancy identity on `Finset.range (10 ^ k)` and discrete Parseval.
2. Maynard Proposition 9.2 (`generic_minor_arcs_holder`, `generic_minor_arcs_power_saving`):
   Combining the certified `235/154`-th moment bound `moment_235_154_bound_F10_prop92` with
   Hölder's inequality (`p = 235/154`, `q = 235/81`) and `L²` Parseval energy `P` to bound
   all frequencies with `|S(a/X)| ≤ X^(1 - 23/80 - δ)`, leaving an exceptional set `E` of
   size `#E ≤ P / B^2 ≤ C * X^(23/40 + 2δ + ε)`.
3. Bilinear convolution `L²` bound and major-arc `L∞` decay helper (Maynard Proposition 9.1).
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators

section DiscreteFourierAndParseval

/-- Orthogonality of additive characters `e ((a * m : ℤ) / N)` over `a ∈ Finset.range N`. -/
lemma sum_e_int_div_range {N : ℕ} (hN : 0 < N) (m : ℤ) :
    ∑ a ∈ Finset.range N, e (((a : ℤ) * m : ℤ) / (N : ℝ)) =
      if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hterm : ∀ a : ℕ, e (((a : ℤ) * m : ℤ) / (N : ℝ)) = (e ((m : ℝ) / (N : ℝ))) ^ a := by
    intro a
    unfold e
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  by_cases hdvd : (N : ℤ) ∣ m
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨t, rfl⟩
    have h1 : e ((((N : ℤ) * t : ℤ) : ℝ) / (N : ℝ)) = 1 := by
      have hdiv : ((((N : ℤ) * t : ℤ) : ℝ) / (N : ℝ)) = (t : ℝ) := by
        push_cast; field_simp [hNpos.ne']
      rw [hdiv]
      unfold e
      have harg : (2 : ℂ) * ↑Real.pi * Complex.I * ↑(t : ℝ) =
          (t : ℤ) * (2 * ↑Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have h1' : e ((N : ℝ) * (t : ℝ) / (N : ℝ)) = 1 := by simpa using h1
    simp [h1']
  · simp only [hdvd, ↓reduceIte]
    have hne1 : e ((m : ℝ) / (N : ℝ)) ≠ 1 := by
      intro heq
      unfold e at heq
      rw [Complex.exp_eq_one_iff] at heq
      rcases heq with ⟨t, ht⟩
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
        exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hmul : (((m : ℝ) / (N : ℝ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
          (t : ℂ) * (2 * Real.pi * Complex.I) := by
        linear_combination ht
      have hC : (((m : ℝ) / (N : ℝ) : ℝ) : ℂ) = (t : ℂ) := mul_right_cancel₀ h2piI hmul
      have hR : (m : ℝ) / (N : ℝ) = (t : ℝ) := by
        exact_mod_cast hC
      have hZ : (m : ℝ) = (N : ℝ) * (t : ℝ) := by
        rw [div_eq_iff hNpos.ne'] at hR
        linarith
      have hZ' : m = (N : ℤ) * t := by exact_mod_cast hZ
      exact hdvd ⟨t, hZ'⟩
    rw [geom_sum_eq hne1]
    have hpow : e ((m : ℝ) / (N : ℝ)) ^ N = 1 := by
      unfold e
      rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (((m : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
          (m : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [show (N : ℂ) ≠ 0 by exact_mod_cast hN.ne']
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hpow, sub_self, zero_div]

/-- Discrete Fourier indicator identity for `digitSet10 a₀ k` on `Finset.range (10 ^ k)`. -/
theorem digitSet10_indicator_fourier {a₀ : ℕ} (ha₀ : a₀ < 10) (k n : ℕ) (hn : n < 10 ^ k) :
    (if n ∈ digitSet10 a₀ k then (1 : ℂ) else 0) - ((9 : ℂ) / 10) ^ k =
      (1 / ((10 ^ k : ℕ) : ℂ)) *
        ∑ a ∈ Finset.Ico (1 : ℕ) (10 ^ k),
          digitSum10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) *
            e (-(((a * n : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ))) := by
  set N : ℕ := 10 ^ k
  have hNpos : 0 < N := Nat.pos_of_ne_zero (pow_ne_zero k (by norm_num))
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
  -- Full sum over a ∈ range N equals N * 1_{n ∈ digitSet10}
  have hfull :
      ∑ a ∈ Finset.range N,
        digitSum10 a₀ k ((a : ℝ) / (N : ℝ)) * e (-(((a * n : ℕ) : ℝ) / (N : ℝ))) =
      (N : ℂ) * (if n ∈ digitSet10 a₀ k then (1 : ℂ) else 0) := by
    simp_rw [digitSum10, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ r ∈ digitSet10 a₀ k,
        ∑ a ∈ Finset.range N, e ((r : ℝ) * ((a : ℝ) / (N : ℝ))) * e (-(((a * n : ℕ) : ℝ) / (N : ℝ))) =
        if r = n then (N : ℂ) else 0 := by
      intro r hr
      have hr_lt : r < N := (mem_digitSet10_iff.mp hr).1
      have hcomb : ∀ a : ℕ,
          e ((r : ℝ) * ((a : ℝ) / (N : ℝ))) * e (-(((a * n : ℕ) : ℝ) / (N : ℝ))) =
          e (((a : ℤ) * ((r : ℤ) - (n : ℤ)) : ℤ) / (N : ℝ)) := by
        intro a
        unfold e
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      simp_rw [hcomb]
      rw [sum_e_int_div_range hNpos ((r : ℤ) - (n : ℤ))]
      by_cases heq : r = n
      · subst heq; simp
      · have hndvd : ¬ ((N : ℤ) ∣ (r : ℤ) - (n : ℤ)) := by
          rintro ⟨t, ht⟩
          have habs : |(r : ℤ) - (n : ℤ)| < (N : ℤ) := by
            rw [abs_lt]; constructor <;> omega
          have ht0 : t = 0 := by
            by_contra hnz
            have h1 : (1 : ℤ) ≤ |t| := Int.one_le_abs hnz
            have h2 : (N : ℤ) ≤ |(N : ℤ) * t| := by
              rw [abs_mul, abs_of_pos (by exact_mod_cast hNpos)]
              nlinarith
            rw [← ht] at h2
            omega
          rw [ht0, mul_zero] at ht
          omega
        simp [heq, hndvd]
    rw [Finset.sum_congr rfl hinner]
    by_cases hmem : n ∈ digitSet10 a₀ k
    · simp [hmem]
    · simp only [hmem, ↓reduceIte, mul_zero]
      exact Finset.sum_eq_zero (fun r hr => by simp [show r ≠ n from fun h => hmem (h ▸ hr)])
  -- Split a = 0 from a ∈ Ico 1 N
  have hsplit : Finset.range N = insert 0 (Finset.Ico 1 N) := by
    ext a
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0not : (0 : ℕ) ∉ Finset.Ico 1 N := by simp
  rw [hsplit, Finset.sum_insert h0not] at hfull
  have h0term : digitSum10 a₀ k (((0 : ℕ) : ℝ) / (N : ℝ)) * e (-(((0 * n : ℕ) : ℝ) / (N : ℝ))) =
      (9 : ℂ) ^ k := by
    simp only [zero_div, zero_mul, Nat.cast_zero, neg_zero]
    rw [digitSum10_zero_arg ha₀ k]
    have he0 : e 0 = 1 := by unfold e; simp
    rw [he0, mul_one]
  rw [h0term] at hfull
  have hsub : ∑ a ∈ Finset.Ico 1 N,
      digitSum10 a₀ k ((a : ℝ) / (N : ℝ)) * e (-(((a * n : ℕ) : ℝ) / (N : ℝ))) =
      (N : ℂ) * (if n ∈ digitSet10 a₀ k then (1 : ℂ) else 0) - (9 : ℂ) ^ k := by
    linear_combination hfull
  rw [hsub]
  have h910 : ((9 : ℂ) / 10) ^ k = (9 : ℂ) ^ k / (N : ℂ) := by
    dsimp [N]; rw [div_pow]; push_cast; rfl
  rw [h910]
  field_simp [hNC]

/-- Exact discrete Fourier discrepancy bound for any real weight `c : ℕ → ℝ` on `Finset.range (10 ^ k)`. -/
theorem fourier_discrepancy_norm_le {a₀ : ℕ} (ha₀ : a₀ < 10) (k : ℕ) (c : ℕ → ℝ) :
    |∑ n ∈ Finset.range (10 ^ k),
        c n * ((if n ∈ digitSet10 a₀ k then (1 : ℝ) else 0) - ((9 : ℝ) / 10) ^ k)| ≤
      ((9 : ℝ) / 10) ^ k *
        ∑ a ∈ Finset.Ico (1 : ℕ) (10 ^ k),
          F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) *
            ‖∑ n ∈ Finset.range (10 ^ k),
              (c n : ℂ) * e (-(((a * n : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ := by
  set N : ℕ := 10 ^ k
  have hNpos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
  have hC :
      ((∑ n ∈ Finset.range N,
          c n * ((if n ∈ digitSet10 a₀ k then (1 : ℝ) else 0) - ((9 : ℝ) / 10) ^ k) : ℝ) : ℂ) =
      (1 / (N : ℂ)) *
        ∑ a ∈ Finset.Ico 1 N,
          digitSum10 a₀ k ((a : ℝ) / (N : ℝ)) *
            (∑ n ∈ Finset.range N, (c n : ℂ) * e (-(((a * n : ℕ) : ℝ) / (N : ℝ)))) := by
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_div,
      Complex.ofReal_ofNat, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
    have hrew : ∀ n ∈ Finset.range N,
        (c n : ℂ) * ((if n ∈ digitSet10 a₀ k then (1 : ℂ) else 0) - ((9 : ℂ) / 10) ^ k) =
        (1 / (N : ℂ)) *
          ∑ a ∈ Finset.Ico 1 N,
            digitSum10 a₀ k ((a : ℝ) / (N : ℝ)) *
              ((c n : ℂ) * e (-(((a * n : ℕ) : ℝ) / (N : ℝ)))) := by
      intro n hn
      have hid := digitSet10_indicator_fourier ha₀ k n (Finset.mem_range.mp hn)
      rw [hid]
      rw [← mul_assoc, mul_comm (c n : ℂ) (1 / (N : ℂ)), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun a _ => by ring)
    have hsum :
        ∑ n ∈ Finset.range N,
          (c n : ℂ) * ((if n ∈ digitSet10 a₀ k then (1 : ℂ) else 0) - ((9 : ℂ) / 10) ^ k) =
        ∑ n ∈ Finset.range N,
          (1 / (N : ℂ)) *
            ∑ a ∈ Finset.Ico 1 N,
              digitSum10 a₀ k ((a : ℝ) / (N : ℝ)) *
                ((c n : ℂ) * e (-(((a * n : ℕ) : ℝ) / (N : ℝ)))) :=
      Finset.sum_congr rfl hrew
    rw [hsum, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
  have hnorm : |∑ n ∈ Finset.range N,
      c n * ((if n ∈ digitSet10 a₀ k then (1 : ℝ) else 0) - ((9 : ℝ) / 10) ^ k)| =
      ‖((∑ n ∈ Finset.range N,
        c n * ((if n ∈ digitSet10 a₀ k then (1 : ℝ) else 0) - ((9 : ℝ) / 10) ^ k) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, hC, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  calc (1 / (N : ℝ)) *
        ‖∑ a ∈ Finset.Ico 1 N,
          digitSum10 a₀ k ((a : ℝ) / (N : ℝ)) *
            (∑ n ∈ Finset.range N, (c n : ℂ) * e (-(((a * n : ℕ) : ℝ) / (N : ℝ))))‖
      ≤ (1 / (N : ℝ)) *
          ∑ a ∈ Finset.Ico 1 N,
            ‖digitSum10 a₀ k ((a : ℝ) / (N : ℝ)) *
              (∑ n ∈ Finset.range N, (c n : ℂ) * e (-(((a * n : ℕ) : ℝ) / (N : ℝ))))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ((9 : ℝ) / 10) ^ k *
          ∑ a ∈ Finset.Ico 1 N,
            F10 a₀ k ((a : ℝ) / (N : ℝ)) *
              ‖∑ n ∈ Finset.range N, (c n : ℂ) * e (-(((a * n : ℕ) : ℝ) / (N : ℝ)))‖ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [norm_mul]
        have hF : ‖digitSum10 a₀ k ((a : ℝ) / (N : ℝ))‖ = (9 : ℝ) ^ k * F10 a₀ k ((a : ℝ) / (N : ℝ)) := by
          unfold F10
          field_simp [show (9 : ℝ) ^ k ≠ 0 by positivity]
        rw [hF]
        have h910 : ((9 : ℝ) / 10) ^ k = (9 : ℝ) ^ k / (N : ℝ) := by
          dsimp [N]; rw [div_pow]; push_cast; rfl
        rw [h910]
        ring

/-- Discrete Parseval identity on `Finset.range N`. -/
theorem discrete_parseval {N : ℕ} (hN : 0 < N) (c : ℕ → ℂ) :
    ∑ a ∈ Finset.range N,
        ‖∑ n ∈ Finset.range N, c n * e (-(((a * n : ℕ) : ℝ) / (N : ℝ)))‖ ^ 2 =
      (N : ℝ) * ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 := by
  have hC :
      ((∑ a ∈ Finset.range N,
          ‖∑ n ∈ Finset.range N, c n * e (-(((a * n : ℕ) : ℝ) / (N : ℝ)))‖ ^ 2 : ℝ) : ℂ) =
      ((N : ℝ) * ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 : ℝ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum]
    simp_rw [Complex.ofReal_pow]
    have hsq : ∀ a ∈ Finset.range N,
        (‖∑ n ∈ Finset.range N, c n * e (-(((a * n : ℕ) : ℝ) / (N : ℝ)))‖ : ℂ) ^ 2 =
        (∑ n ∈ Finset.range N, c n * e (-(((a * n : ℕ) : ℝ) / (N : ℝ)))) *
        starRingEnd ℂ (∑ m ∈ Finset.range N, c m * e (-(((a * m : ℕ) : ℝ) / (N : ℝ)))) := by
      intro a _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    rw [Finset.sum_congr rfl hsq]
    have hconj : ∀ a : ℕ,
        starRingEnd ℂ (∑ m ∈ Finset.range N, c m * e (-(((a * m : ℕ) : ℝ) / (N : ℝ)))) =
        ∑ m ∈ Finset.range N, starRingEnd ℂ (c m) * e (((a * m : ℕ) : ℝ) / (N : ℝ)) := by
      intro a
      rw [map_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [map_mul]
      congr 1
      unfold e
      rw [← Complex.exp_conj]
      congr 1
      simp [Complex.conj_I, map_ofNat]
    simp_rw [hconj, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : ∀ n ∈ Finset.range N,
        ∑ a ∈ Finset.range N, ∑ m ∈ Finset.range N,
          c n * e (-(((a * n : ℕ) : ℝ) / (N : ℝ))) *
            (starRingEnd ℂ (c m) * e (((a * m : ℕ) : ℝ) / (N : ℝ))) =
        (N : ℂ) * (‖c n‖ : ℂ) ^ 2 := by
      intro n hn
      rw [Finset.sum_comm]
      have hinner : ∀ m ∈ Finset.range N,
          ∑ a ∈ Finset.range N,
            c n * e (-(((a * n : ℕ) : ℝ) / (N : ℝ))) *
              (starRingEnd ℂ (c m) * e (((a * m : ℕ) : ℝ) / (N : ℝ))) =
          if m = n then (N : ℂ) * (‖c n‖ : ℂ) ^ 2 else 0 := by
        intro m hm
        have hfac : ∀ a : ℕ,
            c n * e (-(((a * n : ℕ) : ℝ) / (N : ℝ))) *
              (starRingEnd ℂ (c m) * e (((a * m : ℕ) : ℝ) / (N : ℝ))) =
            (c n * starRingEnd ℂ (c m)) * e (((a : ℤ) * ((m : ℤ) - (n : ℤ)) : ℤ) / (N : ℝ)) := by
          intro a
          have hexp : e (-(((a * n : ℕ) : ℝ) / (N : ℝ))) * e (((a * m : ℕ) : ℝ) / (N : ℝ)) =
              e (((a : ℤ) * ((m : ℤ) - (n : ℤ)) : ℤ) / (N : ℝ)) := by
            unfold e
            rw [← Complex.exp_add]
            congr 1
            push_cast
            ring
          calc c n * e (-(((a * n : ℕ) : ℝ) / (N : ℝ))) *
                (starRingEnd ℂ (c m) * e (((a * m : ℕ) : ℝ) / (N : ℝ)))
              = (c n * starRingEnd ℂ (c m)) *
                  (e (-(((a * n : ℕ) : ℝ) / (N : ℝ))) * e (((a * m : ℕ) : ℝ) / (N : ℝ))) := by ring
            _ = (c n * starRingEnd ℂ (c m)) *
                  e (((a : ℤ) * ((m : ℤ) - (n : ℤ)) : ℤ) / (N : ℝ)) := by rw [hexp]
        simp_rw [hfac, ← Finset.mul_sum]
        rw [sum_e_int_div_range hN ((m : ℤ) - (n : ℤ))]
        have hm_lt : m < N := Finset.mem_range.mp hm
        have hn_lt : n < N := Finset.mem_range.mp hn
        by_cases heq : m = n
        · subst heq
          simp only [sub_self, dvd_zero, ↓reduceIte]
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast; ring
        · have hndvd : ¬ ((N : ℤ) ∣ (m : ℤ) - (n : ℤ)) := by
            rintro ⟨t, ht⟩
            have habs : |(m : ℤ) - (n : ℤ)| < (N : ℤ) := by
              rw [abs_lt]; constructor <;> omega
            have ht0 : t = 0 := by
              by_contra hnz
              have h1 : (1 : ℤ) ≤ |t| := Int.one_le_abs hnz
              have h2 : (N : ℤ) ≤ |(N : ℤ) * t| := by
                rw [abs_mul, abs_of_pos (by exact_mod_cast hN)]
                nlinarith
              rw [← ht] at h2
              omega
            rw [ht0, mul_zero] at ht
            omega
          simp [heq, hndvd]
      rw [Finset.sum_congr rfl hinner]
      simp [hn]
    rw [Finset.sum_congr rfl hswap, ← Finset.mul_sum]
    simp only [Complex.ofReal_natCast, Finset.mul_sum]
  exact_mod_cast hC

end DiscreteFourierAndParseval

section GenericMinorArcs

/-- **Maynard Proposition 9.2 (Generic minor arcs via Hölder with `p = 235/154`, `q = 235/81`)**:
For any `a₀ < 10`, `k : ℕ`, any subset `U ⊆ Finset.range (10 ^ k)`, and any nonnegative
`S : ℕ → ℝ` bounded above by `B` on `U` with `L²` energy `∑_{a ∈ U} S(a)^2 ≤ P`,
`∑_{a ∈ U} F10 a₀ k (a / 10^k) * S(a) ≤ 2 * (10^k)^(1679/18800) * B^(73/235) * P^(81/235)`. -/
theorem generic_minor_arcs_holder {a₀ : ℕ} (ha₀ : a₀ < 10) (k : ℕ)
    (U : Finset ℕ) (hU : U ⊆ Finset.range (10 ^ k))
    (S : ℕ → ℝ) (hS_nn : ∀ a ∈ U, 0 ≤ S a)
    {B P : ℝ} (hB_nn : 0 ≤ B) (hP_nn : 0 ≤ P)
    (hB : ∀ a ∈ U, S a ≤ B) (hP : ∑ a ∈ U, S a ^ 2 ≤ P) :
    ∑ a ∈ U, F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) * S a ≤
      2 * ((10 ^ k : ℕ) : ℝ) ^ ((1679 : ℝ) / 18800) *
        B ^ ((73 : ℝ) / 235) * P ^ ((81 : ℝ) / 235) := by
  have hpq : Real.HolderConjugate ((235 : ℝ) / 154) ((235 : ℝ) / 81) := by
    rw [Real.holderConjugate_iff]
    constructor <;> norm_num
  have hholder := Real.inner_le_Lp_mul_Lq U
    (fun a => F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ))) S hpq
  have hF_nn : ∀ a, 0 ≤ F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) := fun a => F10_nonneg a₀ k _
  -- Step 1: Bound the F10^(235/154) factor using moment_235_154_bound_F10_prop92
  have hF_mom :
      (∑ a ∈ U, |F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ))| ^ ((235 : ℝ) / 154)) ^
        (1 / ((235 : ℝ) / 154)) ≤
      2 * ((10 ^ k : ℕ) : ℝ) ^ ((1679 : ℝ) / 18800) := by
    have hsub : ∑ a ∈ U, |F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ))| ^ ((235 : ℝ) / 154) ≤
        2 * ((10 ^ k : ℕ) : ℝ) ^ ((1679 : ℝ) / 12320) := by
      have hrew : ∑ a ∈ U, |F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ))| ^ ((235 : ℝ) / 154) =
          ∑ a ∈ U, F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) ^ ((235 : ℝ) / 154) := by
        refine Finset.sum_congr rfl (fun a _ => by rw [abs_of_nonneg (hF_nn a)])
      rw [hrew]
      refine (Finset.sum_le_sum_of_subset_of_nonneg hU
        (fun a _ _ => Real.rpow_nonneg (hF_nn a) _)).trans ?_
      have hm := moment_235_154_bound_F10_prop92 a₀ ha₀ k 0
      simpa only [zero_add] using hm
    have h1 : (∑ a ∈ U, |F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ))| ^ ((235 : ℝ) / 154)) ^
        (1 / ((235 : ℝ) / 154)) ≤
        (2 * ((10 ^ k : ℕ) : ℝ) ^ ((1679 : ℝ) / 12320)) ^ (1 / ((235 : ℝ) / 154)) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => by positivity) hsub (by positivity)
    refine h1.trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity)]
    have hexp : ((1679 : ℝ) / 12320) * (1 / ((235 : ℝ) / 154)) = (1679 : ℝ) / 18800 := by norm_num
    rw [hexp]
    have h2le : (2 : ℝ) ^ (1 / ((235 : ℝ) / 154)) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / ((235 : ℝ) / 154)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact mul_le_mul_of_nonneg_right h2le (by positivity)
  -- Step 2: Bound the S^(235/81) factor using S(a) ≤ B and ∑ S(a)^2 ≤ P
  have hS_mom :
      (∑ a ∈ U, |S a| ^ ((235 : ℝ) / 81)) ^ (1 / ((235 : ℝ) / 81)) ≤
      B ^ ((73 : ℝ) / 235) * P ^ ((81 : ℝ) / 235) := by
    have hinner : ∑ a ∈ U, |S a| ^ ((235 : ℝ) / 81) ≤ B ^ ((73 : ℝ) / 81) * P := by
      calc ∑ a ∈ U, |S a| ^ ((235 : ℝ) / 81)
          = ∑ a ∈ U, S a ^ ((73 : ℝ) / 81) * S a ^ 2 := by
            refine Finset.sum_congr rfl (fun a ha => ?_)
            rw [abs_of_nonneg (hS_nn a ha)]
            by_cases h0 : S a = 0
            · rw [h0]; norm_num
            · have hpos : 0 < S a := lt_of_le_of_ne (hS_nn a ha) (Ne.symm h0)
              rw [← Real.rpow_natCast (S a) 2, ← Real.rpow_add hpos]
              norm_num
        _ ≤ ∑ a ∈ U, B ^ ((73 : ℝ) / 81) * S a ^ 2 := by
            refine Finset.sum_le_sum (fun a ha => ?_)
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (hS_nn a ha) (hB a ha) (by norm_num)) (sq_nonneg _)
        _ = B ^ ((73 : ℝ) / 81) * ∑ a ∈ U, S a ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ B ^ ((73 : ℝ) / 81) * P := mul_le_mul_of_nonneg_left hP (by positivity)
    have h1 : (∑ a ∈ U, |S a| ^ ((235 : ℝ) / 81)) ^ (1 / ((235 : ℝ) / 81)) ≤
        (B ^ ((73 : ℝ) / 81) * P) ^ (1 / ((235 : ℝ) / 81)) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => by positivity) hinner (by positivity)
    refine h1.trans ?_
    rw [Real.mul_rpow (by positivity) hP_nn, ← Real.rpow_mul hB_nn]
    have h1' : (73 : ℝ) / 81 * (1 / ((235 : ℝ) / 81)) = (73 : ℝ) / 235 := by norm_num
    have h2' : 1 / ((235 : ℝ) / 81) = (81 : ℝ) / 235 := by norm_num
    rw [h1', h2']
  calc ∑ a ∈ U, F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) * S a
      ≤ (∑ a ∈ U, |F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ))| ^ ((235 : ℝ) / 154)) ^
          (1 / ((235 : ℝ) / 154)) *
        (∑ a ∈ U, |S a| ^ ((235 : ℝ) / 81)) ^ (1 / ((235 : ℝ) / 81)) := hholder
    _ ≤ (2 * ((10 ^ k : ℕ) : ℝ) ^ ((1679 : ℝ) / 18800)) *
        (B ^ ((73 : ℝ) / 235) * P ^ ((81 : ℝ) / 235)) :=
        mul_le_mul hF_mom hS_mom (by positivity) (by positivity)
    _ = 2 * ((10 ^ k : ℕ) : ℝ) ^ ((1679 : ℝ) / 18800) *
        B ^ ((73 : ℝ) / 235) * P ^ ((81 : ℝ) / 235) := by ring

/-- Markov's inequality on `L²` energy `P`: the large-Fourier set `{a ∈ U : B < S a}` has
cardinality at most `P / B^2`. -/
theorem large_fourier_card_le {U : Finset ℕ} {S : ℕ → ℝ} {B P : ℝ}
    (hB_pos : 0 < B) (hP : ∑ a ∈ U, S a ^ 2 ≤ P) :
    ((U.filter (fun a => B < S a)).card : ℝ) ≤ P / B ^ 2 := by
  have h1 : ((U.filter (fun a => B < S a)).card : ℝ) * B ^ 2 ≤
      ∑ a ∈ U.filter (fun a => B < S a), S a ^ 2 := by
    calc ((U.filter (fun a => B < S a)).card : ℝ) * B ^ 2
        = ∑ _a ∈ U.filter (fun a => B < S a), B ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ U.filter (fun a => B < S a), S a ^ 2 := by
          refine Finset.sum_le_sum (fun a ha => ?_)
          have hlt := (Finset.mem_filter.mp ha).2
          exact sq_le_sq' (by linarith) hlt.le
  have h2 : ∑ a ∈ U.filter (fun a => B < S a), S a ^ 2 ≤ ∑ a ∈ U, S a ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  rw [le_div_iff₀ (sq_pos_of_pos hB_pos)]
  linarith

/-- Power-saving specialization of `generic_minor_arcs_holder` at the Maynard threshold
`B = X^(1 - 23/80 - δ)`, `P = C_P * X^(2 + ε)`:
gives `2 * C_P^(81/235) * X^(1 - (73/235)*δ + (81/235)*ε)`. -/
theorem generic_minor_arcs_power_saving {a₀ : ℕ} (ha₀ : a₀ < 10) (k : ℕ)
    (U : Finset ℕ) (hU : U ⊆ Finset.range (10 ^ k))
    (S : ℕ → ℝ) (hS_nn : ∀ a ∈ U, 0 ≤ S a)
    {C_P δ ε : ℝ} (hCP : 0 ≤ C_P)
    (hB : ∀ a ∈ U, S a ≤ ((10 ^ k : ℕ) : ℝ) ^ (1 - (23 : ℝ) / 80 - δ))
    (hP : ∑ a ∈ U, S a ^ 2 ≤ C_P * ((10 ^ k : ℕ) : ℝ) ^ (2 + ε)) :
    ∑ a ∈ U, F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) * S a ≤
      2 * C_P ^ ((81 : ℝ) / 235) *
        ((10 ^ k : ℕ) : ℝ) ^ (1 - (73 : ℝ) / 235 * δ + (81 : ℝ) / 235 * ε) := by
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hbase := generic_minor_arcs_holder ha₀ k U hU S hS_nn
    (B := X ^ (1 - (23 : ℝ) / 80 - δ)) (P := C_P * X ^ (2 + ε))
    (by positivity) (by positivity) hB hP
  refine hbase.trans_eq ?_
  rw [← Real.rpow_mul hXpos.le, Real.mul_rpow hCP (by positivity), ← Real.rpow_mul hXpos.le]
  calc 2 * X ^ ((1679 : ℝ) / 18800) * X ^ ((1 - (23 : ℝ) / 80 - δ) * ((73 : ℝ) / 235)) *
        (C_P ^ ((81 : ℝ) / 235) * X ^ ((2 + ε) * ((81 : ℝ) / 235)))
      = 2 * C_P ^ ((81 : ℝ) / 235) *
          (X ^ ((1679 : ℝ) / 18800) * X ^ ((1 - (23 : ℝ) / 80 - δ) * ((73 : ℝ) / 235)) *
            X ^ ((2 + ε) * ((81 : ℝ) / 235))) := by ring
    _ = 2 * C_P ^ ((81 : ℝ) / 235) *
          X ^ ((1679 : ℝ) / 18800 + (1 - (23 : ℝ) / 80 - δ) * ((73 : ℝ) / 235) +
            (2 + ε) * ((81 : ℝ) / 235)) := by
        rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
    _ = 2 * C_P ^ ((81 : ℝ) / 235) *
          X ^ (1 - (73 : ℝ) / 235 * δ + (81 : ℝ) / 235 * ε) := by
        congr 2; ring

end GenericMinorArcs

section BilinearL2AndMajorArcs

/-- `L²` bound for a bilinear convolution `c(r) = ∑_{m ∈ I_M, n ∈ I_N, m*n = r} α m * β n`
with `‖α m‖ ≤ 1`, `‖β n‖ ≤ 1`:
`∑_{r < X} ‖c r‖^2 ≤ D_div * (#I_M * #I_N)` whenever every `1 ≤ r < X` has `τ(r) ≤ D_div`. -/
theorem bilinear_conv_l2_le {X D_div : ℕ} (I_M I_N : Finset ℕ) (α β : ℕ → ℂ)
    (hI_M : ∀ m ∈ I_M, 1 ≤ m) (hI_N : ∀ n ∈ I_N, 1 ≤ n)
    (hα : ∀ m ∈ I_M, ‖α m‖ ≤ 1) (hβ : ∀ n ∈ I_N, ‖β n‖ ≤ 1)
    (hdiv : ∀ r : ℕ, 1 ≤ r → r < X → r.divisors.card ≤ D_div) :
    ∑ r ∈ Finset.range X,
        ‖∑ p ∈ (I_M ×ˢ I_N).filter (fun p => p.1 * p.2 = r), α p.1 * β p.2‖ ^ 2 ≤
      (D_div : ℝ) * ((I_M.card : ℝ) * (I_N.card : ℝ)) := by
  have hterm : ∀ r ∈ Finset.range X,
      ‖∑ p ∈ (I_M ×ˢ I_N).filter (fun p => p.1 * p.2 = r), α p.1 * β p.2‖ ^ 2 ≤
      (D_div : ℝ) * (((I_M ×ˢ I_N).filter (fun p => p.1 * p.2 = r)).card : ℝ) := by
    intro r hr
    set Sr := (I_M ×ˢ I_N).filter (fun p => p.1 * p.2 = r)
    have hnorm : ‖∑ p ∈ Sr, α p.1 * β p.2‖ ≤ (Sr.card : ℝ) := by
      calc ‖∑ p ∈ Sr, α p.1 * β p.2‖
          ≤ ∑ p ∈ Sr, ‖α p.1 * β p.2‖ := norm_sum_le _ _
        _ ≤ ∑ _p ∈ Sr, (1 : ℝ) := by
            refine Finset.sum_le_sum (fun p hp => ?_)
            have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
            rw [norm_mul]
            exact (mul_le_mul (hα p.1 hp'.1) (hβ p.2 hp'.2) (norm_nonneg _) zero_le_one).trans
              (by norm_num)
        _ = (Sr.card : ℝ) := by simp
    by_cases hr0 : r = 0
    · subst hr0
      have hemp : Sr = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have hp1 := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        have hp2 := (Finset.mem_filter.mp hp).2
        have h1 := hI_M p.1 hp1.1
        have h2 := hI_N p.2 hp1.2
        nlinarith
      simp [hemp]
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hcard_le : Sr.card ≤ r.divisors.card := by
        have hinj : ∀ p₁ ∈ Sr, ∀ p₂ ∈ Sr, p₁.1 = p₂.1 → p₁ = p₂ := by
          intro p₁ hp₁ p₂ hp₂ heq
          have h1 := (Finset.mem_filter.mp hp₁).2
          have h2 := (Finset.mem_filter.mp hp₂).2
          have hpos : 0 < p₁.1 := hI_M p₁.1 (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1
          have hp2eq : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hpos (by rw [← heq] at h2; exact h1.trans h2.symm)
          exact Prod.ext heq hp2eq
        have himg : Sr.image Prod.fst ⊆ r.divisors := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
          exact Nat.mem_divisors.mpr ⟨⟨p.2, (Finset.mem_filter.mp hp).2.symm⟩, hr0⟩
        calc Sr.card = (Sr.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ r.divisors.card := Finset.card_le_card himg
      have hcard_D : (Sr.card : ℝ) ≤ (D_div : ℝ) := by
        exact_mod_cast le_trans hcard_le (hdiv r hr1 (Finset.mem_range.mp hr))
      calc ‖∑ p ∈ Sr, α p.1 * β p.2‖ ^ 2
          ≤ (Sr.card : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = (Sr.card : ℝ) * (Sr.card : ℝ) := sq _
        _ ≤ (D_div : ℝ) * (Sr.card : ℝ) := mul_le_mul_of_nonneg_right hcard_D (by positivity)
  calc ∑ r ∈ Finset.range X,
        ‖∑ p ∈ (I_M ×ˢ I_N).filter (fun p => p.1 * p.2 = r), α p.1 * β p.2‖ ^ 2
      ≤ ∑ r ∈ Finset.range X,
          (D_div : ℝ) * (((I_M ×ˢ I_N).filter (fun p => p.1 * p.2 = r)).card : ℝ) :=
        Finset.sum_le_sum hterm
    _ = (D_div : ℝ) *
          ∑ r ∈ Finset.range X, (((I_M ×ˢ I_N).filter (fun p => p.1 * p.2 = r)).card : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (D_div : ℝ) * ((I_M.card : ℝ) * (I_N.card : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hpart : ∑ r ∈ Finset.range X, ((I_M ×ˢ I_N).filter (fun p => p.1 * p.2 = r)).card ≤
            (I_M ×ˢ I_N).card := by
          rw [← Finset.card_biUnion]
          · refine Finset.card_le_card (fun p hp => ?_)
            rcases Finset.mem_biUnion.mp hp with ⟨r, _, hpr⟩
            exact (Finset.mem_filter.mp hpr).1
          · intro r₁ _ r₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro p hp₁ hp₂
            exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
        have hR : (∑ r ∈ Finset.range X,
            (((I_M ×ˢ I_N).filter (fun p => p.1 * p.2 = r)).card : ℝ)) ≤
            ((I_M ×ˢ I_N).card : ℝ) := by
          exact_mod_cast hpart
        simpa [Finset.card_product, Nat.cast_mul] using hR

/-- Major-arc `F10` super-polynomial decay: for any `q = q₁ * q₂ ≤ Q ≤ 10^L` with `1 < q₁`,
`(q₁, 10) = 1`, `(r, q) = 1`, and `|a / 10^k - r / q| ≤ (1/2) * (10^(k/3))⁻²`,
`F10 a₀ k (a / 10^k) ≤ exp(-((k / 3) / (L + 1)) / 800000)`. -/
theorem major_arc_F10_decay {a₀ k q₁ q₂ L : ℕ} {r : ℤ} {a : ℕ}
    (ha₀ : a₀ < 10) (hq₁ : 1 < q₁) (hq₂ : 0 < q₂)
    (hcop10 : Nat.Coprime q₁ 10) (hcopr : Int.gcd r (q₁ * q₂) = 1)
    (hq_lt : ((q₁ * q₂ : ℕ) : ℝ) ≤ (10 : ℝ) ^ (k / 3))
    (hL : ((q₁ * q₂ : ℕ) : ℝ) ≤ (10 : ℝ) ^ L)
    (hdist : |(a : ℝ) / ((10 ^ k : ℕ) : ℝ) - (r : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)| ≤
      (1 / 2 : ℝ) * ((10 : ℝ) ^ (k / 3))⁻¹ * ((10 : ℝ) ^ (k / 3))⁻¹) :
    F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) ≤
      Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) := by
  set η : ℝ := (a : ℝ) / ((10 ^ k : ℕ) : ℝ) - (r : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)
  have heq : (a : ℝ) / ((10 ^ k : ℕ) : ℝ) = (r : ℝ) / ((q₁ * q₂ : ℕ) : ℝ) + η := by
    dsimp [η]; ring
  rw [heq]
  exact F10_linfty_bound ha₀ hq₁ hq₂ hcop10 hcopr hq_lt hdist L (by exact_mod_cast hL)

end BilinearL2AndMajorArcs

end Maynard2019PrimesMissingDecimalDigit
