import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Core.Defs

/-
Candidate port from goldbach-frontier b9a1090c996159da138958e0939535a836e49d63.
Original authors and contributors; Apache-2.0. Exact inputs and source removals are bound in the adjacent manifest.
Isolated static candidate: no compilation or formal verification has been run.
-/


/-!
# Goldbach.Fourier: finite Parseval on `ℤ/(2N+1)` and the two mean-square bounds

Deliverables (namespace `Goldbach`):

* `fourierSumBound : FourierSumBound` and `fourierDiffBound : FourierDiffBound`;
* `fourierSumBound_points`, `fourierDiffBound_points`: the same conclusions with the
  hypothesis `‖expSum f N α - expSum g N α‖ ≤ B` required only at the `2N + 1` points
  `α = k / (2N + 1)`, `0 ≤ k ≤ 2N` (all in `[0, 1)`).

All auxiliary lemmas live in the namespace `Goldbach.Fourier`.

Method.  Fix `M > 2N` (in the end `M = 2N + 1`) and the frequencies `k / M`, `k < M`.

* `sum_e_range`: orthogonality, `∑_{k < M} e(j k / M) = M · [M ∣ j]` for `j : ℤ`.
* `kernel_sum`: for two finite exponential sums, the sum over `k < M` of their product
  is `M` times the sum of the coefficient products over the pairs of frequencies that
  cancel modulo `M`.
* `parseval_gen`: Parseval for frequencies that are pairwise distinct modulo `M`.
* `addCount_inversion`, `subCount_inversion`: Fourier inversion.  `M · addCount f f N n`
  is the `n`-th coefficient of `(expSum f N)²` and `M · subCount f f N h` is the `h`-th
  correlation coefficient of `|expSum f N|²`, both read off at the points `k / M`.  The
  second one fixes the sign convention: `subCount f f N h` pairs `f m` with
  `conj (f (m + h))`, so it is the coefficient of `e(-h α)` in `|F(α)|²`, and it is
  recovered by weighting with `e(+h k / M)`.
* `fourier_assemble`: Bessel on a subset of the residues, turning a bound on the values
  at the points `k / M` into a mean-square bound on the coefficients.
* `sum_core`, `diff_core`: the two bounds for any `M > 2N`, with the hypothesis only at
  the points `k / M`, `k < M`.

No lower bound on `N` and no sign condition on `B` is needed: `B` only enters through
`‖F - G‖² ≤ B²`, which follows from `0 ≤ ‖F - G‖ ≤ B`.
-/

namespace Goldbach

open Finset

namespace Fourier

/-! ## The character `e` -/

lemma parseval_expSum (u : ℕ → ℂ) (N M : ℕ) (hNM : N < M) :
    ∑ k ∈ range M, ‖expSum u N ((k : ℝ) / M)‖ ^ 2 = (M : ℝ) * ∑ m ∈ Icc 1 N, ‖u m‖ ^ 2 := by
  have hM : 0 < M := by omega
  have h := parseval_gen M hM (Icc 1 N) u (fun m => (m : ℤ)) (by
    intro s hs t ht hdvd
    rw [mem_Icc] at hs ht
    have hdvd' : (M : ℤ) ∣ (s : ℤ) - (t : ℤ) := hdvd
    have h0 : (s : ℤ) - (t : ℤ) = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd hdvd'
      rw [abs_lt]
      constructor <;> omega
    omega)
  have hx : ∀ m k : ℕ, e ((m : ℝ) * ((k : ℝ) / M)) = e ((((m : ℤ)) : ℝ) * k / M) := by
    intro m k
    congr 1
    push_cast
    ring
  unfold expSum
  simp only [hx]
  exact h

/-- Parseval for the transform with kernel `e(n k / M)` on `range M`. -/
lemma parseval_range_pos (v : ℕ → ℂ) (M : ℕ) (hM : 0 < M) :
    ∑ n ∈ range M, ‖∑ k ∈ range M, v k * e ((n : ℝ) * ((k : ℝ) / M))‖ ^ 2 =
      (M : ℝ) * ∑ k ∈ range M, ‖v k‖ ^ 2 := by
  have h := parseval_gen M hM (range M) v (fun k => (k : ℤ)) (by
    intro s hs t ht hdvd
    rw [mem_range] at hs ht
    have hdvd' : (M : ℤ) ∣ (s : ℤ) - (t : ℤ) := hdvd
    have h0 : (s : ℤ) - (t : ℤ) = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd hdvd'
      rw [abs_lt]
      constructor <;> omega
    omega)
  have hx : ∀ n k : ℕ, e ((n : ℝ) * ((k : ℝ) / M)) = e ((((k : ℤ)) : ℝ) * n / M) := by
    intro n k
    congr 1
    push_cast
    ring
  simp only [hx]
  exact h

/-- Parseval for the transform with kernel `e(-n k / M)` on `range M`. -/
lemma parseval_range_neg (v : ℕ → ℂ) (M : ℕ) (hM : 0 < M) :
    ∑ n ∈ range M, ‖∑ k ∈ range M, v k * e (-((n : ℝ) * ((k : ℝ) / M)))‖ ^ 2 =
      (M : ℝ) * ∑ k ∈ range M, ‖v k‖ ^ 2 := by
  have h := parseval_gen M hM (range M) v (fun k => -(k : ℤ)) (by
    intro s hs t ht hdvd
    rw [mem_range] at hs ht
    have hdvd' : (M : ℤ) ∣ -(s : ℤ) - -(t : ℤ) := hdvd
    have h0 : -(s : ℤ) - -(t : ℤ) = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd hdvd'
      rw [abs_lt]
      constructor <;> omega
    omega)
  have hx : ∀ n k : ℕ, e (-((n : ℝ) * ((k : ℝ) / M))) = e (((-(k : ℤ) : ℤ) : ℝ) * n / M) := by
    intro n k
    congr 1
    push_cast
    ring
  simp only [hx]
  exact h

/-! ## Fourier inversion for `addCount` and `subCount` -/

/-- `M · addCount f f N n` is the `n`-th Fourier coefficient of `(expSum f N)²`, read off at
the `M` points `k / M` (`M > 2N`, `n < M`). -/
lemma addCount_inversion (f : ℕ → ℂ) (N M n : ℕ) (hNM : 2 * N < M) (hn : n < M) :
    ∑ k ∈ range M, expSum f N ((k : ℝ) / M) ^ 2 * e (-((n : ℝ) * ((k : ℝ) / M))) =
      (M : ℂ) * addCount f f N n := by
  have hM : 0 < M := by omega
  have key := kernel_sum M hM (Icc 1 N) (Icc 1 N) f f
    (fun s k => e ((s : ℝ) * ((k : ℝ) / M))) (fun t k => e ((t : ℝ) * ((k : ℝ) / M)))
    (fun k => e (-((n : ℝ) * ((k : ℝ) / M)))) (fun s t => (s : ℤ) + (t : ℤ) - (n : ℤ)) (by
      intro s t k
      show e ((s : ℝ) * ((k : ℝ) / M)) * e ((t : ℝ) * ((k : ℝ) / M)) *
          e (-((n : ℝ) * ((k : ℝ) / M))) = e ((((s : ℤ) + (t : ℤ) - (n : ℤ) : ℤ) : ℝ) * k / M)
      rw [← e_add, ← e_add]
      congr 1
      push_cast
      ring)
  calc ∑ k ∈ range M, expSum f N ((k : ℝ) / M) ^ 2 * e (-((n : ℝ) * ((k : ℝ) / M)))
      = ∑ k ∈ range M, (∑ s ∈ Icc 1 N, f s * e ((s : ℝ) * ((k : ℝ) / M))) *
          (∑ t ∈ Icc 1 N, f t * e ((t : ℝ) * ((k : ℝ) / M))) *
          e (-((n : ℝ) * ((k : ℝ) / M))) := by
        refine sum_congr rfl fun k _ => ?_
        rw [sq]
        rfl
    _ = ∑ s ∈ Icc 1 N, ∑ t ∈ Icc 1 N, f s * f t *
          (if (M : ℤ) ∣ (s : ℤ) + (t : ℤ) - (n : ℤ) then (M : ℂ) else 0) := key
    _ = ∑ s ∈ Icc 1 N, (if s < n ∧ n - s ≤ N then (M : ℂ) * (f s * f (n - s)) else 0) := by
        refine sum_congr rfl fun s hs => ?_
        rw [mem_Icc] at hs
        by_cases hc : s < n ∧ n - s ≤ N
        · rw [if_pos hc, sum_eq_single (n - s)]
          · have h0 : (s : ℤ) + ((n - s : ℕ) : ℤ) - (n : ℤ) = 0 := by omega
            rw [h0, if_pos (dvd_zero _)]
            ring
          · intro t ht hne
            rw [mem_Icc] at ht
            have hnd : ¬ (M : ℤ) ∣ (s : ℤ) + (t : ℤ) - (n : ℤ) := by
              intro hdvd
              have h0 : (s : ℤ) + (t : ℤ) - (n : ℤ) = 0 := by
                apply Int.eq_zero_of_abs_lt_dvd hdvd
                rw [abs_lt]
                constructor <;> omega
              omega
            rw [if_neg hnd, mul_zero]
          · intro hnot
            exact absurd (mem_Icc.mpr ⟨by omega, hc.2⟩) hnot
        · rw [if_neg hc]
          refine sum_eq_zero fun t ht => ?_
          rw [mem_Icc] at ht
          have hnd : ¬ (M : ℤ) ∣ (s : ℤ) + (t : ℤ) - (n : ℤ) := by
            intro hdvd
            have h0 : (s : ℤ) + (t : ℤ) - (n : ℤ) = 0 := by
              apply Int.eq_zero_of_abs_lt_dvd hdvd
              rw [abs_lt]
              constructor <;> omega
            omega
          rw [if_neg hnd, mul_zero]
    _ = (M : ℂ) * addCount f f N n := by
        unfold addCount
        rw [mul_sum, sum_filter]

/-- `M · subCount f f N h` is the Fourier coefficient of `|expSum f N|²` at frequency `-h`,
read off at the `M` points `k / M` (`M > 2N`, `h ≤ N`). -/
lemma subCount_inversion (f : ℕ → ℂ) (N M h : ℕ) (hNM : 2 * N < M) (hh : h ≤ N) :
    ∑ k ∈ range M, expSum f N ((k : ℝ) / M) * (starRingEnd ℂ) (expSum f N ((k : ℝ) / M)) *
        e ((h : ℝ) * ((k : ℝ) / M)) = (M : ℂ) * subCount f f N h := by
  have hM : 0 < M := by omega
  have key := kernel_sum M hM (Icc 1 N) (Icc 1 N) f (fun t => (starRingEnd ℂ) (f t))
    (fun s k => e ((s : ℝ) * ((k : ℝ) / M)))
    (fun t k => (starRingEnd ℂ) (e ((t : ℝ) * ((k : ℝ) / M))))
    (fun k => e ((h : ℝ) * ((k : ℝ) / M))) (fun s t => (s : ℤ) - (t : ℤ) + (h : ℤ)) (by
      intro s t k
      show e ((s : ℝ) * ((k : ℝ) / M)) * (starRingEnd ℂ) (e ((t : ℝ) * ((k : ℝ) / M))) *
          e ((h : ℝ) * ((k : ℝ) / M)) = e ((((s : ℤ) - (t : ℤ) + (h : ℤ) : ℤ) : ℝ) * k / M)
      rw [conj_e, ← e_add, ← e_add]
      congr 1
      push_cast
      ring)
  calc ∑ k ∈ range M, expSum f N ((k : ℝ) / M) * (starRingEnd ℂ) (expSum f N ((k : ℝ) / M)) *
        e ((h : ℝ) * ((k : ℝ) / M))
      = ∑ k ∈ range M, (∑ s ∈ Icc 1 N, f s * e ((s : ℝ) * ((k : ℝ) / M))) *
          (∑ t ∈ Icc 1 N, (starRingEnd ℂ) (f t) *
            (starRingEnd ℂ) (e ((t : ℝ) * ((k : ℝ) / M)))) *
          e ((h : ℝ) * ((k : ℝ) / M)) := by
        refine sum_congr rfl fun k _ => ?_
        unfold expSum
        rw [map_sum]
        simp only [map_mul]
    _ = ∑ s ∈ Icc 1 N, ∑ t ∈ Icc 1 N, f s * (starRingEnd ℂ) (f t) *
          (if (M : ℤ) ∣ (s : ℤ) - (t : ℤ) + (h : ℤ) then (M : ℂ) else 0) := key
    _ = ∑ s ∈ Icc 1 N,
          (if s + h ≤ N then (M : ℂ) * (f s * (starRingEnd ℂ) (f (s + h))) else 0) := by
        refine sum_congr rfl fun s hs => ?_
        rw [mem_Icc] at hs
        by_cases hc : s + h ≤ N
        · rw [if_pos hc, sum_eq_single (s + h)]
          · have h0 : (s : ℤ) - ((s + h : ℕ) : ℤ) + (h : ℤ) = 0 := by omega
            rw [h0, if_pos (dvd_zero _)]
            ring
          · intro t ht hne
            rw [mem_Icc] at ht
            have hnd : ¬ (M : ℤ) ∣ (s : ℤ) - (t : ℤ) + (h : ℤ) := by
              intro hdvd
              have h0 : (s : ℤ) - (t : ℤ) + (h : ℤ) = 0 := by
                apply Int.eq_zero_of_abs_lt_dvd hdvd
                rw [abs_lt]
                constructor <;> omega
              omega
            rw [if_neg hnd, mul_zero]
          · intro hnot
            exact absurd (mem_Icc.mpr ⟨by omega, hc⟩) hnot
        · rw [if_neg hc]
          refine sum_eq_zero fun t ht => ?_
          rw [mem_Icc] at ht
          have hnd : ¬ (M : ℤ) ∣ (s : ℤ) - (t : ℤ) + (h : ℤ) := by
            intro hdvd
            have h0 : (s : ℤ) - (t : ℤ) + (h : ℤ) = 0 := by
              apply Int.eq_zero_of_abs_lt_dvd hdvd
              rw [abs_lt]
              constructor <;> omega
            omega
          rw [if_neg hnd, mul_zero]
    _ = (M : ℂ) * subCount f f N h := by
        unfold subCount
        rw [mul_sum, ← sum_filter]
        refine sum_congr ?_ fun s _ => rfl
        ext s
        simp only [mem_filter, mem_Icc]
        omega

/-! ## From values at the `M` points to mean squares of coefficients -/

/-- Bessel on a subset `T` of the residues: if `M · c n` is the transform of `v` at `n` for
`n ∈ T`, the transform satisfies Parseval, and `∑ ‖v k‖² ≤ M · R`, then `∑_{n ∈ T} ‖c n‖² ≤ R`. -/
lemma fourier_assemble (M : ℕ) (hM : 0 < M) (T : Finset ℕ) (hT : T ⊆ range M)
    (c v : ℕ → ℂ) (p : ℕ → ℕ → ℂ) (R : ℝ)
    (hinv : ∀ n ∈ T, (M : ℂ) * c n = ∑ k ∈ range M, v k * p n k)
    (hpars : ∑ n ∈ range M, ‖∑ k ∈ range M, v k * p n k‖ ^ 2 =
      (M : ℝ) * ∑ k ∈ range M, ‖v k‖ ^ 2)
    (hV : ∑ k ∈ range M, ‖v k‖ ^ 2 ≤ (M : ℝ) * R) :
    ∑ n ∈ T, ‖c n‖ ^ 2 ≤ R := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h1 : (M : ℝ) ^ 2 * ∑ n ∈ T, ‖c n‖ ^ 2 =
      ∑ n ∈ T, ‖∑ k ∈ range M, v k * p n k‖ ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [← hinv n hn, norm_mul, Complex.norm_natCast, mul_pow]
  have h2 : ∑ n ∈ T, ‖∑ k ∈ range M, v k * p n k‖ ^ 2 ≤
      ∑ n ∈ range M, ‖∑ k ∈ range M, v k * p n k‖ ^ 2 :=
    sum_le_sum_of_subset_of_nonneg hT (fun n _ _ => sq_nonneg _)
  have h3 : (M : ℝ) ^ 2 * ∑ n ∈ T, ‖c n‖ ^ 2 ≤ (M : ℝ) ^ 2 * R := by
    calc (M : ℝ) ^ 2 * ∑ n ∈ T, ‖c n‖ ^ 2
        = ∑ n ∈ T, ‖∑ k ∈ range M, v k * p n k‖ ^ 2 := h1
      _ ≤ ∑ n ∈ range M, ‖∑ k ∈ range M, v k * p n k‖ ^ 2 := h2
      _ = (M : ℝ) * ∑ k ∈ range M, ‖v k‖ ^ 2 := hpars
      _ ≤ (M : ℝ) * ((M : ℝ) * R) := mul_le_mul_of_nonneg_left hV hMr.le
      _ = (M : ℝ) ^ 2 * R := by ring
  exact le_of_mul_le_mul_left h3 (pow_pos hMr 2)

lemma expSum_add (f g : ℕ → ℂ) (N : ℕ) (α : ℝ) :
    expSum (fun m => f m + g m) N α = expSum f N α + expSum g N α := by
  unfold expSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  ring

/-- `‖a + b‖² ≤ 2 (‖a‖² + ‖b‖²)`. -/
lemma norm_mul_conj_sub_sq_le (z w : ℂ) (B : ℝ) (h : ‖z - w‖ ≤ B) :
    ‖z * (starRingEnd ℂ) z - w * (starRingEnd ℂ) w‖ ^ 2 ≤ 2 * B ^ 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
  have hz : z * (starRingEnd ℂ) z - w * (starRingEnd ℂ) w = ((‖z‖ ^ 2 - ‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj', Complex.mul_conj', Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_pow]
  rw [hz, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h1 : (‖z‖ - ‖w‖) ^ 2 ≤ B ^ 2 := by
    have h' : |‖z‖ - ‖w‖| ≤ B := (abs_norm_sub_norm_le z w).trans h
    calc (‖z‖ - ‖w‖) ^ 2 = |‖z‖ - ‖w‖| ^ 2 := (sq_abs _).symm
      _ ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h' 2
  have h2 : (‖z‖ + ‖w‖) ^ 2 ≤ 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
    nlinarith [sq_nonneg (‖z‖ - ‖w‖)]
  calc (‖z‖ ^ 2 - ‖w‖ ^ 2) ^ 2 = (‖z‖ - ‖w‖) ^ 2 * (‖z‖ + ‖w‖) ^ 2 := by ring
    _ ≤ B ^ 2 * (2 * (‖z‖ ^ 2 + ‖w‖ ^ 2)) := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
    _ = 2 * B ^ 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by ring

/-! ## Sums -/

/-- Mean square of `F² - G²` over the `M` points. -/
lemma sum_V_bound (f g : ℕ → ℂ) (N M : ℕ) (B : ℝ) (hNM : N < M)
    (hB : ∀ k ∈ range M, ‖expSum f N ((k : ℝ) / M) - expSum g N ((k : ℝ) / M)‖ ≤ B) :
    ∑ k ∈ range M, ‖expSum f N ((k : ℝ) / M) ^ 2 - expSum g N ((k : ℝ) / M) ^ 2‖ ^ 2 ≤
      (M : ℝ) * (2 * B ^ 2 * (∑ m ∈ Icc 1 N, ‖f m‖ ^ 2 + ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2)) := by
  have h1 : ∀ k ∈ range M,
      ‖expSum f N ((k : ℝ) / M) ^ 2 - expSum g N ((k : ℝ) / M) ^ 2‖ ^ 2 ≤
        B ^ 2 * ‖expSum (fun m => f m + g m) N ((k : ℝ) / M)‖ ^ 2 := by
    intro k hk
    have hfac : expSum f N ((k : ℝ) / M) ^ 2 - expSum g N ((k : ℝ) / M) ^ 2 =
        (expSum f N ((k : ℝ) / M) - expSum g N ((k : ℝ) / M)) *
          expSum (fun m => f m + g m) N ((k : ℝ) / M) := by
      rw [expSum_add]
      ring
    rw [hfac, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB k hk) 2)
      (sq_nonneg _)
  have h2 : ∑ m ∈ Icc 1 N, ‖f m + g m‖ ^ 2 ≤
      2 * (∑ m ∈ Icc 1 N, ‖f m‖ ^ 2 + ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2) := by
    rw [← sum_add_distrib, mul_sum]
    exact sum_le_sum fun m _ => norm_add_sq_le_two (f m) (g m)
  calc ∑ k ∈ range M, ‖expSum f N ((k : ℝ) / M) ^ 2 - expSum g N ((k : ℝ) / M) ^ 2‖ ^ 2
      ≤ ∑ k ∈ range M, B ^ 2 * ‖expSum (fun m => f m + g m) N ((k : ℝ) / M)‖ ^ 2 :=
        sum_le_sum h1
    _ = B ^ 2 * ((M : ℝ) * ∑ m ∈ Icc 1 N, ‖f m + g m‖ ^ 2) := by
        rw [← mul_sum, parseval_expSum (fun m => f m + g m) N M hNM]
    _ ≤ B ^ 2 * ((M : ℝ) *
          (2 * (∑ m ∈ Icc 1 N, ‖f m‖ ^ 2 + ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg M))
          (sq_nonneg B)
    _ = (M : ℝ) * (2 * B ^ 2 * (∑ m ∈ Icc 1 N, ‖f m‖ ^ 2 + ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2)) := by
        ring

/-- The sum bound over any set of `n` inside `range M`, for any `M > 2N`. -/
lemma sum_core (f g : ℕ → ℂ) (N M : ℕ) (B : ℝ) (hNM : 2 * N < M)
    (hB : ∀ k ∈ range M, ‖expSum f N ((k : ℝ) / M) - expSum g N ((k : ℝ) / M)‖ ≤ B)
    (T : Finset ℕ) (hT : T ⊆ range M) :
    ∑ n ∈ T, ‖addCount f f N n - addCount g g N n‖ ^ 2 ≤
      2 * B ^ 2 * (∑ m ∈ Icc 1 N, ‖f m‖ ^ 2 + ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2) := by
  have hM : 0 < M := by omega
  have hinv : ∀ n ∈ T, (M : ℂ) * (addCount f f N n - addCount g g N n) =
      ∑ k ∈ range M, (expSum f N ((k : ℝ) / M) ^ 2 - expSum g N ((k : ℝ) / M) ^ 2) *
        e (-((n : ℝ) * ((k : ℝ) / M))) := by
    intro n hn
    have hn' : n < M := mem_range.mp (hT hn)
    rw [mul_sub, ← addCount_inversion f N M n hNM hn', ← addCount_inversion g N M n hNM hn',
      ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    ring
  exact fourier_assemble M hM T hT (fun n => addCount f f N n - addCount g g N n)
    (fun k => expSum f N ((k : ℝ) / M) ^ 2 - expSum g N ((k : ℝ) / M) ^ 2)
    (fun n k => e (-((n : ℝ) * ((k : ℝ) / M))))
    (2 * B ^ 2 * (∑ m ∈ Icc 1 N, ‖f m‖ ^ 2 + ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2)) hinv
    (parseval_range_neg
      (fun k => expSum f N ((k : ℝ) / M) ^ 2 - expSum g N ((k : ℝ) / M) ^ 2) M hM)
    (sum_V_bound f g N M B (by omega) hB)

/-! ## Differences -/

/-- Mean square of `|F|² - |G|²` over the `M` points. -/
lemma diff_V_bound (f g : ℕ → ℂ) (N M : ℕ) (B : ℝ) (hNM : N < M)
    (hB : ∀ k ∈ range M, ‖expSum f N ((k : ℝ) / M) - expSum g N ((k : ℝ) / M)‖ ≤ B) :
    ∑ k ∈ range M, ‖expSum f N ((k : ℝ) / M) * (starRingEnd ℂ) (expSum f N ((k : ℝ) / M)) -
        expSum g N ((k : ℝ) / M) * (starRingEnd ℂ) (expSum g N ((k : ℝ) / M))‖ ^ 2 ≤
      (M : ℝ) * (2 * B ^ 2 * (∑ m ∈ Icc 1 N, ‖f m‖ ^ 2 + ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2)) := by
  calc ∑ k ∈ range M, ‖expSum f N ((k : ℝ) / M) * (starRingEnd ℂ) (expSum f N ((k : ℝ) / M)) -
        expSum g N ((k : ℝ) / M) * (starRingEnd ℂ) (expSum g N ((k : ℝ) / M))‖ ^ 2
      ≤ ∑ k ∈ range M, 2 * B ^ 2 *
          (‖expSum f N ((k : ℝ) / M)‖ ^ 2 + ‖expSum g N ((k : ℝ) / M)‖ ^ 2) :=
        sum_le_sum fun k hk => norm_mul_conj_sub_sq_le _ _ B (hB k hk)
    _ = 2 * B ^ 2 * ((M : ℝ) * ∑ m ∈ Icc 1 N, ‖f m‖ ^ 2 +
          (M : ℝ) * ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2) := by
        rw [← mul_sum, sum_add_distrib, parseval_expSum f N M hNM, parseval_expSum g N M hNM]
    _ = (M : ℝ) * (2 * B ^ 2 * (∑ m ∈ Icc 1 N, ‖f m‖ ^ 2 + ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2)) := by
        ring

/-- The difference bound, for any `M > 2N`. -/
lemma diff_core (f g : ℕ → ℂ) (N M : ℕ) (B : ℝ) (hNM : 2 * N < M)
    (hB : ∀ k ∈ range M, ‖expSum f N ((k : ℝ) / M) - expSum g N ((k : ℝ) / M)‖ ≤ B) :
    ∑ h ∈ Icc 1 N, ‖subCount f f N h - subCount g g N h‖ ^ 2 ≤
      2 * B ^ 2 * (∑ m ∈ Icc 1 N, ‖f m‖ ^ 2 + ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2) := by
  have hM : 0 < M := by omega
  have hT : Icc 1 N ⊆ range M := by
    intro h hh
    rw [mem_Icc] at hh
    rw [mem_range]
    omega
  have hinv : ∀ h ∈ Icc 1 N, (M : ℂ) * (subCount f f N h - subCount g g N h) =
      ∑ k ∈ range M,
        (expSum f N ((k : ℝ) / M) * (starRingEnd ℂ) (expSum f N ((k : ℝ) / M)) -
          expSum g N ((k : ℝ) / M) * (starRingEnd ℂ) (expSum g N ((k : ℝ) / M))) *
        e ((h : ℝ) * ((k : ℝ) / M)) := by
    intro h hh
    rw [mem_Icc] at hh
    rw [mul_sub, ← subCount_inversion f N M h hNM hh.2, ← subCount_inversion g N M h hNM hh.2,
      ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    ring
  exact fourier_assemble M hM (Icc 1 N) hT (fun h => subCount f f N h - subCount g g N h)
    (fun k => expSum f N ((k : ℝ) / M) * (starRingEnd ℂ) (expSum f N ((k : ℝ) / M)) -
      expSum g N ((k : ℝ) / M) * (starRingEnd ℂ) (expSum g N ((k : ℝ) / M)))
    (fun h k => e ((h : ℝ) * ((k : ℝ) / M)))
    (2 * B ^ 2 * (∑ m ∈ Icc 1 N, ‖f m‖ ^ 2 + ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2)) hinv
    (parseval_range_pos
      (fun k => expSum f N ((k : ℝ) / M) * (starRingEnd ℂ) (expSum f N ((k : ℝ) / M)) -
        expSum g N ((k : ℝ) / M) * (starRingEnd ℂ) (expSum g N ((k : ℝ) / M))) M hM)
    (diff_V_bound f g N M B (by omega) hB)

end Fourier

/-! ## The two deliverables -/

/-- I1a with the hypothesis only at the `2N + 1` points `k / (2N + 1)`, `0 ≤ k ≤ 2N`
(all of which lie in `[0, 1)`). -/
theorem fourierSumBound_points (f g : ℕ → ℂ) (N : ℕ) (B : ℝ)
    (hB : ∀ k ∈ range (2 * N + 1),
      ‖expSum f N ((k : ℝ) / (2 * N + 1 : ℕ)) - expSum g N ((k : ℝ) / (2 * N + 1 : ℕ))‖ ≤ B) :
    ∑ n ∈ Icc 1 (2 * N), ‖addCount f f N n - addCount g g N n‖ ^ 2 ≤
      2 * B ^ 2 * (∑ m ∈ Icc 1 N, ‖f m‖ ^ 2 + ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2) := by
  refine Fourier.sum_core f g N (2 * N + 1) B (by omega) hB (Icc 1 (2 * N)) ?_
  intro n hn
  rw [mem_Icc] at hn
  rw [mem_range]
  omega

/-- I1a. -/
theorem fourierSumBound : FourierSumBound :=
  fun f g N B hB => fourierSumBound_points f g N B (fun _ _ => hB _)

/-- I1b with the hypothesis only at the `2N + 1` points `k / (2N + 1)`, `0 ≤ k ≤ 2N`
(all of which lie in `[0, 1)`). -/
theorem fourierDiffBound_points (f g : ℕ → ℂ) (N : ℕ) (B : ℝ)
    (hB : ∀ k ∈ range (2 * N + 1),
      ‖expSum f N ((k : ℝ) / (2 * N + 1 : ℕ)) - expSum g N ((k : ℝ) / (2 * N + 1 : ℕ))‖ ≤ B) :
    ∑ h ∈ Icc 1 N, ‖subCount f f N h - subCount g g N h‖ ^ 2 ≤
      2 * B ^ 2 * (∑ m ∈ Icc 1 N, ‖f m‖ ^ 2 + ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2) :=
  Fourier.diff_core f g N (2 * N + 1) B (by omega) hB

/-- I1b. -/
theorem fourierDiffBound : FourierDiffBound :=
  fun f g N B hB => fourierDiffBound_points f g N B (fun _ _ => hB _)

end Goldbach
