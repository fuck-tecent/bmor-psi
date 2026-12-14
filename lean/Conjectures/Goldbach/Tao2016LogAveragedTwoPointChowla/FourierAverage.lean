import Mathlib
import Main
import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.MainProof
import Conjectures.Goldbach.Tao2016LogAveragedTwoPointChowla.PrimeSupply

/-!
# Decoupled prime-shift average of Liouville correlations via `Mr2016.expL2_all`

Proves a weighted version of the discrete local Fourier bound from
`MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Blk7Fourier` and applies it to
the prime-shift weight `w(r) = 1_{r = p * h, p ∈ primeBand q P} / |primeBand q P|`.
Because `dlt M * sqrt(M / |P|) ≈ sqrt(2 * h * phi(q)) * log(log M) / sqrt(log M) → 0`,
this bounds both the uniform and logarithmic decoupled averages without needing
separate major/minor arc prime estimates.
-/

namespace Tao2016

open Finset Real Mr2016

noncomputable section

private lemma ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma ee_neg (x : ℝ) : ee (-x) = starRingEnd ℂ (ee x) := by
  unfold ee
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma ee_int (k : ℤ) : ee (k : ℝ) = 1 := by
  unfold ee
  have h : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

private lemma ee_mul_nat (x : ℝ) (j : ℕ) : ee (x * (j : ℝ)) = ee x ^ j := by
  unfold ee
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma ee_eq_one_iff (x : ℝ) : ee x = 1 ↔ ∃ k : ℤ, x = (k : ℝ) := by
  unfold ee
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hx : (x : ℂ) = (k : ℂ) := by
      apply mul_left_cancel₀ hpi
      calc
        (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (x : ℂ)
            = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
        _ = (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (k : ℂ) := by ring
    exact_mod_cast hx
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    ring

private lemma ortho_sum (L : ℕ) (hL : 0 < L) (k : ℤ) :
    ∑ j ∈ Finset.range L, ee ((k : ℝ) * ((j : ℝ) / (L : ℝ))) =
      if (L : ℤ) ∣ k then (L : ℂ) else 0 := by
  have hLr : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hrew : ∀ j : ℕ, ee ((k : ℝ) * ((j : ℝ) / (L : ℝ))) = ee ((k : ℝ) / (L : ℝ)) ^ j := by
    intro j
    rw [← ee_mul_nat]
    congr 1
    ring
  simp_rw [hrew]
  by_cases hdvd : (L : ℤ) ∣ k
  · rw [ite_eq_left hdvd]
    rcases hdvd with ⟨q, hq⟩
    have h1 : ee ((k : ℝ) / (L : ℝ)) = 1 := by
      have hdiv : (k : ℝ) / (L : ℝ) = (q : ℝ) := by
        rw [div_eq_iff hLr]
        exact_mod_cast hq.trans (mul_comm (L : ℤ) q)
      rw [hdiv]
      exact ee_int q
    simp [h1]
  · rw [ite_eq_right hdvd]
    have hne : ee ((k : ℝ) / (L : ℝ)) ≠ 1 := by
      intro h1
      rw [ee_eq_one_iff] at h1
      rcases h1 with ⟨q, hq⟩
      have hk : (k : ℝ) = ((L : ℤ) * q : ℤ) := by
        have hq' := (div_eq_iff hLr).mp hq
        push_cast
        linarith only [hq']
      have hkz : k = (L : ℤ) * q := by exact_mod_cast hk
      exact hdvd ⟨q, hkz⟩
    rw [geom_sum_eq hne]
    have hpow : ee ((k : ℝ) / (L : ℝ)) ^ L = 1 := by
      rw [← ee_mul_nat, div_mul_cancel₀ _ hLr]
      exact ee_int k
    rw [hpow, sub_self, zero_div]

private lemma parseval_Ioc (g : ℕ → ℂ) (x M L : ℕ) (hML : M ≤ L) (hL : 0 < L) :
    ∑ j ∈ Finset.range L, ‖∑ n ∈ Finset.Ioc x (x + M), g n * ee (-((n : ℝ) * ((j : ℝ) / (L : ℝ))))‖ ^ 2 =
      (L : ℝ) * ∑ n ∈ Finset.Ioc x (x + M), ‖g n‖ ^ 2 := by
  have hcast :
      ((∑ j ∈ Finset.range L,
          ‖∑ n ∈ Finset.Ioc x (x + M), g n * ee (-((n : ℝ) * ((j : ℝ) / (L : ℝ))))‖ ^ 2 : ℝ) : ℂ) =
        ((L : ℝ) * ∑ n ∈ Finset.Ioc x (x + M), ‖g n‖ ^ 2 : ℝ) := by
    push_cast
    have hexp : ∀ j : ℕ,
        (‖∑ n ∈ Finset.Ioc x (x + M), g n * ee (-((n : ℝ) * ((j : ℝ) / (L : ℝ))))‖ ^ 2 : ℂ) =
          ∑ n ∈ Finset.Ioc x (x + M), ∑ m ∈ Finset.Ioc x (x + M),
            g n * starRingEnd ℂ (g m) *
              ee ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * ((j : ℝ) / (L : ℝ))) := by
      intro j
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, ← ee_neg, neg_neg]
      have h1 : ee (-((n : ℝ) * ((j : ℝ) / (L : ℝ)))) * ee ((m : ℝ) * ((j : ℝ) / (L : ℝ))) =
          ee ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * ((j : ℝ) / (L : ℝ))) := by
        rw [← ee_add]
        congr 1
        push_cast
        ring
      calc
        g n * ee (-((n : ℝ) * ((j : ℝ) / (L : ℝ)))) *
            (starRingEnd ℂ (g m) * ee ((m : ℝ) * ((j : ℝ) / (L : ℝ))))
          = g n * starRingEnd ℂ (g m) *
              (ee (-((n : ℝ) * ((j : ℝ) / (L : ℝ)))) * ee ((m : ℝ) * ((j : ℝ) / (L : ℝ)))) := by
              ring
        _ = _ := by rw [h1]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap :
        ∑ n ∈ Finset.Ioc x (x + M), ∑ j ∈ Finset.range L, ∑ m ∈ Finset.Ioc x (x + M),
            g n * starRingEnd ℂ (g m) *
              ee ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * ((j : ℝ) / (L : ℝ))) =
          ∑ n ∈ Finset.Ioc x (x + M), ∑ m ∈ Finset.Ioc x (x + M),
            g n * starRingEnd ℂ (g m) *
              ∑ j ∈ Finset.range L,
                ee ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * ((j : ℝ) / (L : ℝ))) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp_rw [ortho_sum L hL]
    have hdiag : ∀ m ∈ Finset.Ioc x (x + M),
        ((L : ℤ) ∣ ((m : ℤ) - (n : ℤ))) ↔ m = n := by
      intro m hm
      rcases Finset.mem_Ioc.mp hn with ⟨hn1, hn2⟩
      rcases Finset.mem_Ioc.mp hm with ⟨hm1, hm2⟩
      constructor
      · rintro ⟨k, hk⟩
        have hlt : -(L : ℤ) < (m : ℤ) - (n : ℤ) := by omega
        have hgt : (m : ℤ) - (n : ℤ) < (L : ℤ) := by omega
        have hk0 : k = 0 := by nlinarith
        subst hk0; simp at hk; omega
      · rintro rfl; simp
    have hcol :
        ∑ m ∈ Finset.Ioc x (x + M),
            g n * starRingEnd ℂ (g m) * (if (L : ℤ) ∣ ((m : ℤ) - (n : ℤ)) then (L : ℂ) else 0) =
          g n * starRingEnd ℂ (g n) * (L : ℂ) := by
      have hcongr :
          ∑ m ∈ Finset.Ioc x (x + M),
              g n * starRingEnd ℂ (g m) * (if (L : ℤ) ∣ ((m : ℤ) - (n : ℤ)) then (L : ℂ) else 0) =
            ∑ m ∈ Finset.Ioc x (x + M),
              if m = n then g n * starRingEnd ℂ (g n) * (L : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun m hm => ?_
        by_cases heq : m = n
        · rw [ite_eq_left ((hdiag m hm).mpr heq), ite_eq_left heq, heq]
        · rw [ite_eq_right (mt (hdiag m hm).mp heq), ite_eq_right heq, mul_zero]
      rw [hcongr, Finset.sum_ite_eq', ite_eq_left hn]
    rw [hcol, Complex.mul_conj', mul_comm]
  exact_mod_cast hcast

private lemma window_count (N M n : ℕ) (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    ((Finset.range (N + 1)).filter (fun x => n ∈ Finset.Ioc x (x + M))).card = min n M := by
  have hset :
      (Finset.range (N + 1)).filter (fun x => n ∈ Finset.Ioc x (x + M)) =
        Finset.Ico (n - M) n := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [hset, Nat.card_Ico]
  omega

/-- Weighted local Fourier bound: controls a weighted average over shifts `r ∈ [1, M]`
using the uniform `L²` short exponential sum bound `expL2 a N M α ≤ B`. -/
theorem weighted_fourier_local (f a w : ℕ → ℂ) (N M : ℕ) (B : ℝ)
    (hM : 0 < M) (hf : ∀ n, ‖f n‖ ≤ 1) (ha : ∀ n, ‖a n‖ ≤ 1)
    (hB : ∀ α : ℝ, expL2 a N M α ≤ B) :
    ‖∑ r ∈ Finset.range M, w r * ∑ n ∈ Finset.Icc 1 N, f n * a (n + r + 1)‖ ≤
      Real.sqrt ((N : ℝ) + 1) *
        Real.sqrt ((∑ r ∈ Finset.range M, ‖w r‖ ^ 2) / (M : ℝ)) * Real.sqrt B +
      (M : ℝ) * ∑ r ∈ Finset.range M, ‖w r‖ := by
  have hB0 : 0 ≤ B := by
    have h0 := hB 0
    have hexp : 0 ≤ expL2 a N M 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [h0, hexp]
  have hMr_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMc_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  let ft : ℕ → ℂ := fun n => if n ∈ Finset.Icc 1 N then f n else 0
  have hft_norm : ∀ n, ‖ft n‖ ≤ 1 := by
    intro n; dsimp [ft]; split_ifs
    · exact hf n
    · norm_num
  -- Split each r-sum into localized windows plus boundary error
  have hloc_split : ∀ r : ℕ,
      (∑ n ∈ Finset.Icc 1 N, f n * a (n + r + 1)) =
        (1 / (M : ℂ)) * (∑ x ∈ Finset.range (N + 1),
          ∑ n ∈ Finset.Ioc x (x + M), ft n * a (n + r + 1)) +
        ∑ n ∈ Finset.Icc 1 N,
          (1 - ((min n M : ℕ) : ℂ) / (M : ℂ)) * (f n * a (n + r + 1)) := by
    intro r
    have hswap :
        ∑ x ∈ Finset.range (N + 1), ∑ n ∈ Finset.Ioc x (x + M), ft n * a (n + r + 1) =
          ∑ n ∈ Finset.Icc 1 N, ((min n M : ℕ) : ℂ) * (f n * a (n + r + 1)) := by
      have h1 :
          ∑ x ∈ Finset.range (N + 1), ∑ n ∈ Finset.Ioc x (x + M), ft n * a (n + r + 1) =
            ∑ x ∈ Finset.range (N + 1), ∑ n ∈ Finset.Icc 1 N,
              if n ∈ Finset.Ioc x (x + M) then f n * a (n + r + 1) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hsub :
            ∑ n ∈ Finset.Ioc x (x + M), ft n * a (n + r + 1) =
              ∑ n ∈ (Finset.Ioc x (x + M)).filter (fun n => n ∈ Finset.Icc 1 N),
                f n * a (n + r + 1) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => ?_
          dsimp [ft]; split_ifs <;> simp
        rw [hsub, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext n; simp only [Finset.mem_filter]; tauto
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
      rw [window_count N M n hn1 hnN]
    rw [hswap, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    field_simp [hMc_ne]
    ring
  have hbd_err : ∀ r : ℕ,
      ‖∑ n ∈ Finset.Icc 1 N,
          (1 - ((min n M : ℕ) : ℂ) / (M : ℂ)) * (f n * a (n + r + 1))‖ ≤ (M : ℝ) := by
    intro r
    calc
      ‖∑ n ∈ Finset.Icc 1 N,
          (1 - ((min n M : ℕ) : ℂ) / (M : ℂ)) * (f n * a (n + r + 1))‖
        ≤ ∑ n ∈ Finset.Icc 1 N,
            ‖(1 - ((min n M : ℕ) : ℂ) / (M : ℂ)) * (f n * a (n + r + 1))‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, if n < M then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun n _ => ?_
          by_cases hlt : n < M
          · rw [ite_eq_left hlt, norm_mul, norm_mul, Nat.min_eq_left hlt.le]
            have hcoeff : ‖(1 : ℂ) - ((n : ℕ) : ℂ) / (M : ℂ)‖ ≤ 1 := by
              have hreal : (1 : ℂ) - ((n : ℕ) : ℂ) / (M : ℂ) =
                  ((1 - (n : ℝ) / (M : ℝ) : ℝ) : ℂ) := by push_cast; rfl
              rw [hreal, Complex.norm_real, Real.norm_of_nonneg]
              · have : (0 : ℝ) ≤ (n : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg n) hMr_pos.le
                linarith only [this]
              · have : (n : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hMr_pos).mpr (Nat.cast_le.mpr hlt.le)
                linarith only [this]
            have hfa : ‖f n‖ * ‖a (n + r + 1)‖ ≤ 1 := by
              nlinarith only [hf n, ha (n + r + 1), norm_nonneg (f n), norm_nonneg (a (n + r + 1))]
            nlinarith only [hcoeff, hfa, norm_nonneg ((1 : ℂ) - ((n : ℕ) : ℂ) / (M : ℂ)),
              norm_nonneg (f n), norm_nonneg (a (n + r + 1))]
          · rw [ite_eq_right hlt, Nat.min_eq_right (Nat.le_of_not_lt hlt),
              div_self hMc_ne, sub_self, zero_mul, norm_zero]
      _ ≤ (M : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard : ((Finset.Icc 1 N).filter (fun n => n < M)).card ≤ (Finset.range M).card := by
            apply Finset.card_le_card
            intro n hn
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
          rw [Finset.card_range] at hcard
          exact_mod_cast hcard
  let mainC : ℂ :=
    (1 / (M : ℂ)) * ∑ r ∈ Finset.range M, w r *
      ∑ x ∈ Finset.range (N + 1), ∑ n ∈ Finset.Ioc x (x + M), ft n * a (n + r + 1)
  have hLHS_le :
      ‖∑ r ∈ Finset.range M, w r * ∑ n ∈ Finset.Icc 1 N, f n * a (n + r + 1)‖ ≤
        ‖mainC‖ + (M : ℝ) * ∑ r ∈ Finset.range M, ‖w r‖ := by
    have hsplit :
        ∑ r ∈ Finset.range M, w r * ∑ n ∈ Finset.Icc 1 N, f n * a (n + r + 1) =
          mainC + ∑ r ∈ Finset.range M, w r *
            ∑ n ∈ Finset.Icc 1 N,
              (1 - ((min n M : ℕ) : ℂ) / (M : ℂ)) * (f n * a (n + r + 1)) := by
      dsimp [mainC]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hloc_split r, mul_add]
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    gcongr
    calc
      ‖∑ r ∈ Finset.range M, w r *
          ∑ n ∈ Finset.Icc 1 N,
            (1 - ((min n M : ℕ) : ℂ) / (M : ℂ)) * (f n * a (n + r + 1))‖
        ≤ ∑ r ∈ Finset.range M,
            ‖w r * ∑ n ∈ Finset.Icc 1 N,
              (1 - ((min n M : ℕ) : ℂ) / (M : ℂ)) * (f n * a (n + r + 1))‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.range M, (M : ℝ) * ‖w r‖ := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [norm_mul, mul_comm (M : ℝ)]
          exact mul_le_mul_of_nonneg_left (hbd_err r) (norm_nonneg _)
      _ = (M : ℝ) * ∑ r ∈ Finset.range M, ‖w r‖ := by rw [Finset.mul_sum]
  -- Discrete Fourier transform of length L = 2 * M + 1
  let L : ℕ := 2 * M + 1
  have hLpos : 0 < L := by omega
  have hLr_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
  have hLc_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hLpos.ne'
  let α : ℕ → ℝ := fun j => (j : ℝ) / (L : ℝ)
  let A : ℕ → ℕ → ℂ := fun x j =>
    ∑ m ∈ Finset.Ioc x (x + 2 * M), a m * ee ((m : ℝ) * α j)
  let F : ℕ → ℕ → ℂ := fun x j =>
    ∑ n ∈ Finset.Ioc x (x + M), ft n * ee (-((n : ℝ) * α j))
  let W : ℕ → ℂ := fun j =>
    ∑ r ∈ Finset.range M, w r * ee (-(((r + 1 : ℕ) : ℝ) * α j))
  have hwin_eq : ∀ x : ℕ,
      ∑ r ∈ Finset.range M, w r * ∑ n ∈ Finset.Ioc x (x + M), ft n * a (n + r + 1) =
        (1 / (L : ℂ)) * ∑ j ∈ Finset.range L, A x j * F x j * W j := by
    intro x
    have hrhs :
        ∑ j ∈ Finset.range L, A x j * F x j * W j =
          ∑ r ∈ Finset.range M, w r *
            ∑ n ∈ Finset.Ioc x (x + M), ft n *
              ∑ m ∈ Finset.Ioc x (x + 2 * M), a m *
                ∑ j ∈ Finset.range L,
                  ee ((((m : ℤ) - ((n + r + 1 : ℕ) : ℤ) : ℤ) : ℝ) * α j) := by
      have hexp : ∀ j : ℕ,
          A x j * F x j * W j =
            ∑ r ∈ Finset.range M, ∑ n ∈ Finset.Ioc x (x + M), ∑ m ∈ Finset.Ioc x (x + 2 * M),
              w r * (ft n * (a m * ee ((((m : ℤ) - ((n + r + 1 : ℕ) : ℤ) : ℤ) : ℝ) * α j))) := by
        intro j
        calc
          A x j * F x j * W j = W j * (F x j * A x j) := by ring
          _ = ∑ r ∈ Finset.range M, ∑ n ∈ Finset.Ioc x (x + M), ∑ m ∈ Finset.Ioc x (x + 2 * M),
                w r * (ft n * (a m * ee ((((m : ℤ) - ((n + r + 1 : ℕ) : ℤ) : ℤ) : ℝ) * α j))) := by
              dsimp [A, F, W]
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun n _ =>
                Finset.sum_congr rfl fun m _ => ?_
              have hee :
                  ee ((m : ℝ) * α j) * ee (-((n : ℝ) * α j)) * ee (-(((r + 1 : ℕ) : ℝ) * α j)) =
                    ee ((((m : ℤ) - ((n + r + 1 : ℕ) : ℤ) : ℤ) : ℝ) * α j) := by
                rw [← ee_add, ← ee_add]
                congr 1; push_cast; ring
              calc
                w r * ee (-(((r + 1 : ℕ) : ℝ) * α j)) *
                    (ft n * ee (-((n : ℝ) * α j)) * (a m * ee ((m : ℝ) * α j)))
                  = w r * (ft n * (a m * (ee ((m : ℝ) * α j) * ee (-((n : ℝ) * α j)) *
                      ee (-(((r + 1 : ℕ) : ℝ) * α j))))) := by ring
                _ = w r * (ft n * (a m * ee ((((m : ℤ) - ((n + r + 1 : ℕ) : ℤ) : ℤ) : ℝ) * α j))) := by
                      rw [hee]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hrhs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [← mul_assoc, mul_comm (1 / (L : ℂ)) (w r), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [← mul_assoc, mul_comm (1 / (L : ℂ)) (ft n), mul_assoc]
    congr 1
    dsimp only [α]
    simp_rw [ortho_sum L hLpos]
    have hnr_mem : n + r + 1 ∈ Finset.Ioc x (x + 2 * M) := by
      simp only [Finset.mem_range, Finset.mem_Ioc] at hr hn ⊢; omega
    have hdiag : ∀ m ∈ Finset.Ioc x (x + 2 * M),
        ((L : ℤ) ∣ ((m : ℤ) - ((n + r + 1 : ℕ) : ℤ))) ↔ m = n + r + 1 := by
      intro m hm
      rcases Finset.mem_Ioc.mp hnr_mem with ⟨h1, h2⟩
      rcases Finset.mem_Ioc.mp hm with ⟨hm1, hm2⟩
      constructor
      · rintro ⟨k, hk⟩
        have hlt : -(L : ℤ) < (m : ℤ) - ((n + r + 1 : ℕ) : ℤ) := by omega
        have hgt : (m : ℤ) - ((n + r + 1 : ℕ) : ℤ) < (L : ℤ) := by omega
        have hk0 : k = 0 := by nlinarith
        subst hk0; simp at hk; omega
      · rintro rfl; simp
    have hcollapse :
        ∑ m ∈ Finset.Ioc x (x + 2 * M),
            a m * (if (L : ℤ) ∣ ((m : ℤ) - ((n + r + 1 : ℕ) : ℤ)) then (L : ℂ) else 0) =
          a (n + r + 1) * (L : ℂ) := by
      have hcongr :
          ∑ m ∈ Finset.Ioc x (x + 2 * M),
              a m * (if (L : ℤ) ∣ ((m : ℤ) - ((n + r + 1 : ℕ) : ℤ)) then (L : ℂ) else 0) =
            ∑ m ∈ Finset.Ioc x (x + 2 * M),
              if m = n + r + 1 then a m * (L : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun m hm => ?_
        by_cases heq : m = n + r + 1
        · rw [ite_eq_left ((hdiag m hm).mpr heq), ite_eq_left heq]
        · rw [ite_eq_right (mt (hdiag m hm).mp heq), ite_eq_right heq, mul_zero]
      rw [hcongr, Finset.sum_ite_eq', ite_eq_left hnr_mem]
    rw [hcollapse]
    field_simp [hLc_ne]
  have hmain_eq :
      mainC = (1 / ((M : ℂ) * (L : ℂ))) *
        ∑ x ∈ Finset.range (N + 1), ∑ j ∈ Finset.range L, A x j * F x j * W j := by
    dsimp [mainC]
    have hswap :
        ∑ r ∈ Finset.range M, w r *
            ∑ x ∈ Finset.range (N + 1), ∑ n ∈ Finset.Ioc x (x + M), ft n * a (n + r + 1) =
          ∑ x ∈ Finset.range (N + 1),
            ∑ r ∈ Finset.range M, w r * ∑ n ∈ Finset.Ioc x (x + M), ft n * a (n + r + 1) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [hswap]
    simp_rw [hwin_eq]
    rw [← Finset.mul_sum]
    ring
  -- Parseval for F and W
  have hF_L2 : ∑ x ∈ Finset.range (N + 1), ∑ j ∈ Finset.range L, ‖F x j‖ ^ 2 ≤
      ((N : ℝ) + 1) * ((L : ℝ) * (M : ℝ)) := by
    have hrow : ∀ x : ℕ, ∑ j ∈ Finset.range L, ‖F x j‖ ^ 2 ≤ (L : ℝ) * (M : ℝ) := by
      intro x
      have hpar := parseval_Ioc ft x M L (by omega) hLpos
      change ∑ j ∈ Finset.range L, ‖F x j‖ ^ 2 = (L : ℝ) * ∑ n ∈ Finset.Ioc x (x + M), ‖ft n‖ ^ 2 at hpar
      rw [hpar]
      have hsum : ∑ n ∈ Finset.Ioc x (x + M), ‖ft n‖ ^ 2 ≤ (M : ℝ) := by
        calc
          ∑ n ∈ Finset.Ioc x (x + M), ‖ft n‖ ^ 2
            ≤ ∑ _n ∈ Finset.Ioc x (x + M), (1 : ℝ) := by
              refine Finset.sum_le_sum fun n _ => ?_
              have := hft_norm n
              nlinarith only [this, norm_nonneg (ft n)]
          _ = (M : ℝ) := by
              rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
              have : x + M - x = M := by omega
              rw [this]
      exact mul_le_mul_of_nonneg_left hsum hLr_pos.le
    calc
      ∑ x ∈ Finset.range (N + 1), ∑ j ∈ Finset.range L, ‖F x j‖ ^ 2
        ≤ ∑ _x ∈ Finset.range (N + 1), ((L : ℝ) * (M : ℝ)) := Finset.sum_le_sum fun x _ => hrow x
      _ = ((N : ℝ) + 1) * ((L : ℝ) * (M : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; rfl
  have hW_L2 : ∑ j ∈ Finset.range L, ‖W j‖ ^ 2 = (L : ℝ) * ∑ r ∈ Finset.range M, ‖w r‖ ^ 2 := by
    let gW : ℕ → ℂ := fun k => w (k - 1)
    have hpar := parseval_Ioc gW 0 M L (by omega) hLpos
    have hrew_j : ∀ j : ℕ,
        ∑ n ∈ Finset.Ioc 0 (0 + M), gW n * ee (-((n : ℝ) * ((j : ℝ) / (L : ℝ)))) = W j := by
      intro j
      dsimp [W, gW]
      refine Finset.sum_nbij (fun n => n - 1) ?_ ?_ ?_ ?_
      · intro n hn
        rcases Finset.mem_Ioc.mp hn with ⟨h1, h2⟩
        exact Finset.mem_range.mpr (by omega)
      · intro n1 hn1 n2 hn2 heq
        rcases Finset.mem_Ioc.mp hn1 with ⟨h1, _⟩
        rcases Finset.mem_Ioc.mp hn2 with ⟨h2, _⟩
        dsimp only at heq; omega
      · intro r hr
        have hr' := Finset.mem_range.mp hr
        exact ⟨r + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro n hn
        rcases Finset.mem_Ioc.mp hn with ⟨h1, _⟩
        rw [show n - 1 + 1 = n by omega]
    simp_rw [hrew_j] at hpar
    rw [hpar]
    congr 1
    refine Finset.sum_nbij (fun n => n - 1) ?_ ?_ ?_ ?_
    · intro n hn; rcases Finset.mem_Ioc.mp hn with ⟨h1, h2⟩; exact Finset.mem_range.mpr (by omega)
    · intro n1 hn1 n2 hn2 heq
      rcases Finset.mem_Ioc.mp hn1 with ⟨h1, _⟩
      rcases Finset.mem_Ioc.mp hn2 with ⟨h2, _⟩
      dsimp only at heq; omega
    · intro r hr
      have hr' := Finset.mem_range.mp hr
      exact ⟨r + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
    · intro n _; rfl
  have hAW_L2 :
      ∑ x ∈ Finset.range (N + 1), ∑ j ∈ Finset.range L, ‖A x j * W j‖ ^ 2 ≤
        (L : ℝ) * (∑ r ∈ Finset.range M, ‖w r‖ ^ 2) * B := by
    rw [Finset.sum_comm]
    calc
      ∑ j ∈ Finset.range L, ∑ x ∈ Finset.range (N + 1), ‖A x j * W j‖ ^ 2
        = ∑ j ∈ Finset.range L, ‖W j‖ ^ 2 * expL2 a N M (α j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold expL2
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [norm_mul, mul_pow, mul_comm]
      _ ≤ ∑ j ∈ Finset.range L, ‖W j‖ ^ 2 * B :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hB (α j)) (sq_nonneg _)
      _ = (∑ j ∈ Finset.range L, ‖W j‖ ^ 2) * B := (Finset.sum_mul _ _ _).symm
      _ = (L : ℝ) * (∑ r ∈ Finset.range M, ‖w r‖ ^ 2) * B := by rw [hW_L2]
  -- Cauchy-Schwarz over (x, j)
  have hmain_bound :
      ‖mainC‖ ≤ Real.sqrt ((N : ℝ) + 1) *
        Real.sqrt ((∑ r ∈ Finset.range M, ‖w r‖ ^ 2) / (M : ℝ)) * Real.sqrt B := by
    rw [hmain_eq, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    let S := (Finset.range (N + 1)) ×ˢ (Finset.range L)
    have hnorm_sum :
        ‖∑ x ∈ Finset.range (N + 1), ∑ j ∈ Finset.range L, A x j * F x j * W j‖ ≤
          ∑ p ∈ S, ‖F p.1 p.2‖ * ‖A p.1 p.2 * W p.2‖ := by
      rw [← Finset.sum_product']
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun p _ => ?_
      rw [show A p.1 p.2 * F p.1 p.2 * W p.2 = F p.1 p.2 * (A p.1 p.2 * W p.2) by ring, norm_mul]
    have hcs :
        (∑ p ∈ S, ‖F p.1 p.2‖ * ‖A p.1 p.2 * W p.2‖) ^ 2 ≤
          (∑ p ∈ S, ‖F p.1 p.2‖ ^ 2) * (∑ p ∈ S, ‖A p.1 p.2 * W p.2‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq S (fun p => ‖F p.1 p.2‖) (fun p => ‖A p.1 p.2 * W p.2‖)
    have hcs_sqrt :
        ∑ p ∈ S, ‖F p.1 p.2‖ * ‖A p.1 p.2 * W p.2‖ ≤
          Real.sqrt ((((N : ℝ) + 1) * ((L : ℝ) * (M : ℝ))) *
            ((L : ℝ) * (∑ r ∈ Finset.range M, ‖w r‖ ^ 2) * B)) := by
      refine Real.le_sqrt_of_sq_le (hcs.trans ?_)
      have h1 : ∑ p ∈ S, ‖F p.1 p.2‖ ^ 2 ≤ ((N : ℝ) + 1) * ((L : ℝ) * (M : ℝ)) := by
        rw [Finset.sum_product]; exact hF_L2
      have h2 : ∑ p ∈ S, ‖A p.1 p.2 * W p.2‖ ^ 2 ≤
          (L : ℝ) * (∑ r ∈ Finset.range M, ‖w r‖ ^ 2) * B := by
        rw [Finset.sum_product]; exact hAW_L2
      exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have hW_nn : 0 ≤ ∑ r ∈ Finset.range M, ‖w r‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsimp :
        1 / ((M : ℝ) * (L : ℝ)) *
          Real.sqrt ((((N : ℝ) + 1) * ((L : ℝ) * (M : ℝ))) *
            ((L : ℝ) * (∑ r ∈ Finset.range M, ‖w r‖ ^ 2) * B)) =
        Real.sqrt ((N : ℝ) + 1) *
          Real.sqrt ((∑ r ∈ Finset.range M, ‖w r‖ ^ 2) / (M : ℝ)) * Real.sqrt B := by
      have heq :
          (((N : ℝ) + 1) * ((L : ℝ) * (M : ℝ))) *
            ((L : ℝ) * (∑ r ∈ Finset.range M, ‖w r‖ ^ 2) * B) =
          (((M : ℝ) * (L : ℝ)) ^ 2) *
            (((N : ℝ) + 1) * ((∑ r ∈ Finset.range M, ‖w r‖ ^ 2) / (M : ℝ)) * B) := by
        field_simp [hMr_pos.ne']
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
        ← mul_assoc, one_div_mul_cancel (by positivity), one_mul,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    calc
      1 / ((M : ℝ) * (L : ℝ)) *
          ‖∑ x ∈ Finset.range (N + 1), ∑ j ∈ Finset.range L, A x j * F x j * W j‖
        ≤ 1 / ((M : ℝ) * (L : ℝ)) *
            Real.sqrt ((((N : ℝ) + 1) * ((L : ℝ) * (M : ℝ))) *
              ((L : ℝ) * (∑ r ∈ Finset.range M, ‖w r‖ ^ 2) * B)) := by
          gcongr
          exact hnorm_sum.trans hcs_sqrt
      _ = _ := hsimp
  linarith only [hLHS_le, hmain_bound]

private lemma loglog_div_sqrt_log_tendsto :
    Filter.Tendsto (fun x : ℝ => Real.log (Real.log x) / Real.sqrt (Real.log x))
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun y : ℝ => Real.log y / y ^ (1 / 2 : ℝ))
      Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
  have h2 := h1.comp Real.tendsto_log_atTop
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x _
  simp [Real.sqrt_eq_rpow]

/-- Uniform average bound over `p ∈ primeBand q P` and `n ∈ [1, N]`. -/
theorem primeBand_uniform_avg (q c h : ℕ) (hq : 1 ≤ q) (hh : 1 ≤ h) (δ : ℝ) (hδ : 0 < δ) :
    ∃ P0 : ℕ, 16 ≤ P0 ∧ ∀ P : ℕ, P0 ≤ P → (primeBand q P).Nonempty ∧
      ∀ N : ℕ, (2 * P * h : ℝ) ≤ (N : ℝ) ^ (51 / 100 : ℝ) →
        |(1 / ((primeBand q P).card : ℝ)) *
          ∑ p ∈ primeBand q P, ∑ n ∈ Finset.Icc 1 N,
            (if n % q = c % q then lamR n else 0) * lamR (n + p * h)| ≤
          δ * (N : ℝ) := by
  obtain ⟨Pmin, hPmin16, hPcard⟩ := primeBand_card_lower q hq
  obtain ⟨C7, H7, hC7, hH7, hexp⟩ := expL2_all LFunction_eq_zero_re
  obtain ⟨Cs, hCs, hsv⟩ := sieve_mrSet
  obtain ⟨H2, C2, -, hC2, hpar⟩ := s2_params 0
  obtain ⟨Y1, -, hT0⟩ := mrT0_bounds
  have hφ_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  let Kcoeff : ℝ := 2 * Real.sqrt C7 * Real.sqrt (8 * (h : ℝ) * (q.totient : ℝ)) + 3 * Cs * C2 + 2
  have hKcoeff_pos : 0 < Kcoeff := by positivity
  have hev_ll := (tendsto_order.mp loglog_div_sqrt_log_tendsto).2 (δ / (2 * Kcoeff)) (by positivity)
  rw [Filter.eventually_atTop] at hev_ll
  obtain ⟨Mll, hMll⟩ := hev_ll
  have hev_inv := (tendsto_order.mp tendsto_inv_atTop_zero).2 (δ / 4) (by positivity)
  rw [Filter.eventually_atTop] at hev_inv
  obtain ⟨Minv, hMinv⟩ := hev_inv
  let Hneed : ℝ := max (max H7 H2) (max (max Y1 (Real.exp (Real.exp 1))) (max Mll Minv))
  let P0 : ℕ := max Pmin (max 16 (Nat.ceil Hneed + 1))
  refine ⟨P0, le_trans (le_max_left 16 _) (le_max_right _ _), ?_⟩
  intro P hP
  have hPPmin : Pmin ≤ P := (le_max_left _ _).trans hP
  have hP16 : 16 ≤ P := le_trans (le_max_left 16 _) ((le_max_right Pmin _).trans hP)
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hlogP_pos : 0 < Real.log (P : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hcard_lb := hPcard P hPPmin
  have hcard_pos : (0 : ℝ) < ((primeBand q P).card : ℝ) :=
    lt_of_lt_of_le (by positivity) hcard_lb
  have hne : (primeBand q P).Nonempty := Finset.card_pos.mp (by exact_mod_cast hcard_pos)
  refine ⟨hne, ?_⟩
  intro N hMN
  let M : ℕ := 2 * P * h
  have hMpos : 0 < M := by dsimp [M]; positivity
  have hMgeP : (P : ℝ) ≤ (M : ℝ) := by
    dsimp [M]; push_cast
    have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    nlinarith only [hh1, hPpos]
  have hMHneed : Hneed ≤ (M : ℝ) := by
    have h1 : Nat.ceil Hneed + 1 ≤ P :=
      (le_max_right 16 _).trans ((le_max_right Pmin _).trans hP)
    have h2 : Hneed ≤ (P : ℝ) :=
      (Nat.le_ceil Hneed).trans (by exact_mod_cast (by omega : Nat.ceil Hneed ≤ P))
    exact h2.trans hMgeP
  have hMH7 : H7 ≤ (M : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hMHneed
  have hMH2 : H2 ≤ (M : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hMHneed
  have hMY1 : Y1 ≤ (M : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hMHneed
  have hMee : Real.exp (Real.exp 1) ≤ (M : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hMHneed
  have hMMll : Mll ≤ (M : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hMHneed
  have hMMinv : Minv ≤ (M : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hMHneed
  have hM16 : (16 : ℝ) ≤ (M : ℝ) := le_trans hH7 hMH7
  have hMpos_r : (0 : ℝ) < (M : ℝ) := by linarith
  have hMN' : (M : ℝ) ≤ (N : ℝ) ^ (51 / 100 : ℝ) := by
    simpa only [M, Nat.cast_mul, Nat.cast_ofNat] using hMN
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by
    by_contra hlt
    have hN0 : N = 0 := by
      have : (N : ℝ) < 1 := lt_of_not_ge hlt
      exact_mod_cast (show N < 1 by exact_mod_cast this) |> Nat.lt_one_iff.mp
    subst hN0
    simp [Real.zero_rpow (by norm_num : (51 / 100 : ℝ) ≠ 0)] at hMN'
    linarith
  have hMN_le : (M : ℝ) ≤ (N : ℝ) := by
    calc
      (M : ℝ) ≤ (N : ℝ) ^ (51 / 100 : ℝ) := hMN'
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hNpos_r : (0 : ℝ) < (N : ℝ) := by linarith
  have hMN_sq : (M : ℝ) ≤ (N : ℝ) / (M : ℝ) * (M : ℝ) := by
    rw [div_mul_cancel₀ _ hMpos_r.ne']; exact hMN_le
  -- Bound M / N ≤ 1 / M? Check: M ≤ N^(51/100) => M^2 ≤ N^(102/100)? Use M ≤ N^(51/100) => M / N ≤ M / M^(100/51) ≤ M^(-9/10) ≤ 1 / M^(1/2)
  have hM_div_N : (M : ℝ) ≤ (δ / 4) * (N : ℝ) := by
    have hMpow : (M : ℝ) ^ (100 / 51 : ℝ) ≤ (N : ℝ) := by
      calc
        (M : ℝ) ^ (100 / 51 : ℝ) ≤ ((N : ℝ) ^ (51 / 100 : ℝ)) ^ (100 / 51 : ℝ) :=
          Real.rpow_le_rpow hMpos_r.le hMN' (by norm_num)
        _ = (N : ℝ) ^ ((51 / 100 : ℝ) * (100 / 51 : ℝ)) := (Real.rpow_mul hNpos_r.le _ _).symm
        _ = (N : ℝ) := by norm_num
    have hM_sq_le : (M : ℝ) ^ (19 / 10 : ℝ) ≤ (N : ℝ) := by
      calc
        (M : ℝ) ^ (19 / 10 : ℝ) ≤ (M : ℝ) ^ (100 / 51 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ ≤ (N : ℝ) := hMpow
    -- Better: M / N ≤ M^(-9/10) ≤ 1 / M^(1/2)? Actually M^(19/10) ≤ N => M ≤ N / M^(9/10)
    -- Wait: we only know M^(-1) < δ/4, which isn't M^(-9/10) < δ/4 unless we use M^(2) or Hneed!
    -- Even simpler: M ≤ (N : ℝ)^(51/100) => M / N ≤ M * M^(-100/51) = M^(-49/51),
    -- and (M : ℝ)^(-49/51) ≤ 1 / (M : ℝ)^(1/2) ... wait: let's just check M / N directly!
    have hratio : (M : ℝ) / (N : ℝ) ≤ (M : ℝ) ^ (-(49 / 51 : ℝ)) := by
      rw [div_le_iff₀ hNpos_r]
      have h1 : (M : ℝ) = (M : ℝ) ^ (-(49 / 51 : ℝ)) * (M : ℝ) ^ (100 / 51 : ℝ) := by
        rw [← Real.rpow_add hMpos_r]
        norm_num
      calc
        (M : ℝ) = (M : ℝ) ^ (-(49 / 51 : ℝ)) * (M : ℝ) ^ (100 / 51 : ℝ) := h1
        _ ≤ (M : ℝ) ^ (-(49 / 51 : ℝ)) * (N : ℝ) :=
            mul_le_mul_of_nonneg_left hMpow (Real.rpow_nonneg hMpos_r.le _)
    have hll_lt := hMll (M : ℝ) hMMll
    have hlogM_ge_e : Real.exp 1 ≤ Real.log (M : ℝ) :=
      (Real.le_log_iff_exp_le hMpos_r).mpr hMee
    have hlogM_ge1 : (1 : ℝ) ≤ Real.log (M : ℝ) := le_trans (Real.one_le_exp zero_le_one) hlogM_ge_e
    have hloglog_ge1 : (1 : ℝ) ≤ Real.log (Real.log (M : ℝ)) :=
      (Real.le_log_iff_exp_le (by linarith)).mpr hlogM_ge_e
    have hsqrt_log_le : Real.sqrt (Real.log (M : ℝ)) ≤ (M : ℝ) ^ (49 / 51 : ℝ) := by
      have hlog_le : Real.log (M : ℝ) ≤ 4 * (M : ℝ) ^ (1 / 4 : ℝ) := by
        have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (M : ℝ) ^ (1 / 4 : ℝ) by positivity)
        have h3 : Real.log ((M : ℝ) ^ (1 / 4 : ℝ)) = (1 / 4 : ℝ) * Real.log (M : ℝ) :=
          Real.log_rpow hMpos_r (1 / 4)
        linarith only [h2, h3]
      have hsq_le : Real.sqrt (Real.log (M : ℝ)) ≤ 2 * (M : ℝ) ^ (1 / 8 : ℝ) := by
        have h4 : Real.sqrt (4 * (M : ℝ) ^ (1 / 4 : ℝ)) = 2 * (M : ℝ) ^ (1 / 8 : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow, ← Real.rpow_mul hMpos_r.le]
          norm_num
        rw [← h4]
        exact Real.sqrt_le_sqrt hlog_le
      have h2le : (2 : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.le_sqrt_of_sq_le (by linarith only [hM16])
      have hmul : 2 * (M : ℝ) ^ (1 / 8 : ℝ) ≤ (M : ℝ) ^ (5 / 8 : ℝ) := by
        calc
          2 * (M : ℝ) ^ (1 / 8 : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_right h2le (by positivity)
          _ = (M : ℝ) ^ ((1 / 2 : ℝ) + (1 / 8 : ℝ)) := (Real.rpow_add hMpos_r _ _).symm
          _ = (M : ℝ) ^ (5 / 8 : ℝ) := by norm_num
      have hpow2 : (M : ℝ) ^ (5 / 8 : ℝ) ≤ (M : ℝ) ^ (49 / 51 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      exact hsq_le.trans (hmul.trans hpow2)
    have hinv_le : (M : ℝ) ^ (-(49 / 51 : ℝ)) ≤ Real.log (Real.log (M : ℝ)) / Real.sqrt (Real.log (M : ℝ)) := by
      rw [Real.rpow_neg hMpos_r.le, inv_eq_one_div]
      calc
        1 / (M : ℝ) ^ (49 / 51 : ℝ) ≤ 1 / Real.sqrt (Real.log (M : ℝ)) :=
          one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) hsqrt_log_le
        _ ≤ Real.log (Real.log (M : ℝ)) / Real.sqrt (Real.log (M : ℝ)) := by
          gcongr
    have hle_delta : (M : ℝ) / (N : ℝ) ≤ δ / 4 := by
      have hK2 : (2 : ℝ) ≤ Kcoeff := by
        dsimp [Kcoeff]
        have : 0 ≤ 2 * Real.sqrt C7 * Real.sqrt (8 * (h : ℝ) * (q.totient : ℝ)) + 3 * Cs * C2 := by
          positivity
        linarith
      have h2K : (4 : ℝ) ≤ 2 * Kcoeff := by linarith
      have hd : δ / (2 * Kcoeff) ≤ δ / 4 :=
        div_le_div_of_nonneg_left hδ.le (by norm_num) h2K
      exact hratio.trans (hinv_le.trans (hll_lt.le.trans hd))
    exact (div_le_iff₀ hNpos_r).mp hle_delta
  -- Sieve deficit on mrSet
  let ind := mrInd (s2P (M : ℝ)) (s2Q (M : ℝ) (N : ℝ)) (N : ℝ)
  have hSc : ∑ n ∈ Finset.Ioc 0 (N + M), (1 - ind n) ≤ Cs * (3 * (N : ℝ)) * (C2 * dlt (M : ℝ)) := by
    obtain ⟨-, hP10, -, hPQ, -, htwo, -, -, -, hratio⟩ := hpar (N : ℝ) (M : ℝ) hMH2 hMN'
    have hPe : Real.exp 1 ≤ s2P (M : ℝ) :=
      le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) hP10
    have hNY1 : Y1 ≤ (N : ℝ) := hMY1.trans hMN_le
    obtain ⟨-, hT0hi⟩ := hT0 (s2P (M : ℝ)) (s2Q (M : ℝ) (N : ℝ)) (N : ℝ) hNY1 hPe hPQ htwo
    have hT0pos : 0 ≤ mrT0 (s2P (M : ℝ)) (s2Q (M : ℝ) (N : ℝ)) (N : ℝ) := by
      have h1 := (mrJ_spec (Y := (N : ℝ)) hPe hPQ).2.1
      have h2 := (mr_scale_order hPe hPQ (mrJ (s2P (M : ℝ)) (s2Q (M : ℝ) (N : ℝ)) (N : ℝ))
        (mrJ_spec (Y := (N : ℝ)) hPe hPQ).1).2.1
      have h3 : (0 : ℝ) ≤ Real.log (N : ℝ) ^ 20 := by positivity
      unfold mrT0; linarith only [h1, h2, h3]
    have hT40 : mrT0 (s2P (M : ℝ)) (s2Q (M : ℝ) (N : ℝ)) (N : ℝ) ^ 40 ≤ 3 * (N : ℝ) := by
      have h1 := pow_le_pow_left₀ hT0pos hT0hi 40
      have h2 : ((N : ℝ) ^ (1 / 100 : ℝ)) ^ 40 = (N : ℝ) ^ (40 / 100 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos_r.le]; norm_num
      have h3 : (N : ℝ) ^ (40 / 100 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)
      rw [Real.rpow_one] at h3
      linarith only [h1, h2, h3, hNpos_r]
    have hScraw := hsv (s2P (M : ℝ)) (s2Q (M : ℝ) (N : ℝ)) (N : ℝ) 0 (3 * (N : ℝ)) hP10 hPQ hT40 le_rfl
    simp only [Nat.floor_zero, zero_add] at hScraw
    have hsub : Finset.Ioc 0 (N + M) ⊆ Finset.Ioc 0 ⌊3 * (N : ℝ)⌋₊ := by
      intro n hn
      rcases Finset.mem_Ioc.mp hn with ⟨h1, h2⟩
      have hNM : N + M ≤ ⌊3 * (N : ℝ)⌋₊ := Nat.le_floor (by push_cast; linarith)
      exact Finset.mem_Ioc.mpr ⟨h1, h2.trans hNM⟩
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => by
      linarith [(mrInd_mem (s2P (M : ℝ)) (s2Q (M : ℝ) (N : ℝ)) (N : ℝ) n).2]) ?_
    exact le_trans hScraw (mul_le_mul_of_nonneg_left hratio (by positivity))
  -- Split lamR = (mrInd * lamR) + (1 - mrInd) * lamR
  let fC : ℕ → ℂ := fun n => if n % q = c % q then (lamR n : ℂ) else 0
  let wC : ℕ → ℂ := fun r =>
    if ∃ p ∈ primeBand q P, r + 1 = p * h then ((1 / ((primeBand q P).card : ℝ) : ℝ) : ℂ) else 0
  have hsum_w :
      ∑ r ∈ Finset.range M, wC r * ∑ n ∈ Finset.Icc 1 N, fC n * lamS (M : ℝ) (N : ℝ) (n + r + 1) =
        ((1 / ((primeBand q P).card : ℝ) *
          ∑ p ∈ primeBand q P, ∑ n ∈ Finset.Icc 1 N,
            (if n % q = c % q then lamR n else 0) * (ind (n + p * h) * lamR (n + p * h)) : ℝ) : ℂ) := by
    have hinj : ∀ p ∈ primeBand q P, p * h - 1 ∈ Finset.range M ∧ (p * h - 1) + 1 = p * h := by
      intro p hp
      obtain ⟨_, hp2P, hpr, _⟩ := mem_primeBand.mp hp
      have hph1 : 1 ≤ p * h := Nat.mul_pos hpr.pos hh
      have hphM : p * h ≤ M := by dsimp [M]; exact Nat.mul_le_mul_right h hp2P
      exact ⟨Finset.mem_range.mpr (by omega), by omega⟩
    have hfilt :
        ∑ r ∈ Finset.range M, wC r * ∑ n ∈ Finset.Icc 1 N, fC n * lamS (M : ℝ) (N : ℝ) (n + r + 1) =
          ∑ r ∈ (Finset.range M).filter (fun r => ∃ p ∈ primeBand q P, r + 1 = p * h),
            ((1 / ((primeBand q P).card : ℝ) : ℝ) : ℂ) *
              ∑ n ∈ Finset.Icc 1 N, fC n * lamS (M : ℝ) (N : ℝ) (n + r + 1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [wC]
      split_ifs <;> simp
    rw [hfilt, ← Finset.mul_sum]
    have hbij :
        ∑ r ∈ (Finset.range M).filter (fun r => ∃ p ∈ primeBand q P, r + 1 = p * h),
            ∑ n ∈ Finset.Icc 1 N, fC n * lamS (M : ℝ) (N : ℝ) (n + r + 1) =
          ∑ p ∈ primeBand q P,
            ∑ n ∈ Finset.Icc 1 N, fC n * lamS (M : ℝ) (N : ℝ) (n + p * h) := by
      symm
      refine Finset.sum_nbij (fun p => p * h - 1) ?_ ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_filter.mpr ⟨(hinj p hp).1, ⟨p, hp, (hinj p hp).2⟩⟩
      · intro p1 hp1 p2 hp2 heq
        dsimp only at heq
        have h1 := (hinj p1 hp1).2
        have h2 := (hinj p2 hp2).2
        have hm : p1 * h = p2 * h := by omega
        exact Nat.eq_of_mul_eq_mul_right hh hm
      · intro r hr
        rcases (Finset.mem_filter.mp hr).2 with ⟨p, hp, hpr⟩
        exact ⟨p, hp, by dsimp only; omega⟩
      · intro p hp
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [add_assoc, (hinj p hp).2]
    rw [hbij]
    push_cast [fC, lamS, ind]
    congr 1
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  -- Compute norm sums of wC
  have hw_card :
      ((Finset.range M).filter (fun r => ∃ p ∈ primeBand q P, r + 1 = p * h)).card =
        (primeBand q P).card := by
    symm
    refine Finset.card_bij (fun p _ => p * h - 1) ?_ ?_ ?_
    · intro p hp
      obtain ⟨_, hp2P, hpr, _⟩ := mem_primeBand.mp hp
      have hph1 : 1 ≤ p * h := Nat.mul_pos hpr.pos hh
      have hphM : p * h ≤ M := by dsimp [M]; exact Nat.mul_le_mul_right h hp2P
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨p, hp, by omega⟩⟩
    · intro p1 hp1 p2 hp2 heq
      have h1 : 1 ≤ p1 * h := Nat.mul_pos (mem_primeBand.mp hp1).2.2.1.pos hh
      have h2 : 1 ≤ p2 * h := Nat.mul_pos (mem_primeBand.mp hp2).2.2.1.pos hh
      have hm : p1 * h = p2 * h := by omega
      exact Nat.eq_of_mul_eq_mul_right hh hm
    · intro r hr
      rcases (Finset.mem_filter.mp hr).2 with ⟨p, hp, hpr⟩
      exact ⟨p, hp, by omega⟩
  have hw_L1 : ∑ r ∈ Finset.range M, ‖wC r‖ = 1 := by
    have h1 : ∑ r ∈ Finset.range M, ‖wC r‖ =
        ∑ r ∈ (Finset.range M).filter (fun r => ∃ p ∈ primeBand q P, r + 1 = p * h),
          (1 / ((primeBand q P).card : ℝ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [wC]; split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      · simp
    rw [h1, Finset.sum_const, hw_card, nsmul_eq_mul, mul_one_div_cancel hcard_pos.ne']
  have hw_L2 : ∑ r ∈ Finset.range M, ‖wC r‖ ^ 2 = 1 / ((primeBand q P).card : ℝ) := by
    have h1 : ∑ r ∈ Finset.range M, ‖wC r‖ ^ 2 =
        ∑ r ∈ (Finset.range M).filter (fun r => ∃ p ∈ primeBand q P, r + 1 = p * h),
          (1 / ((primeBand q P).card : ℝ)) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [wC]; split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      · simp
    rw [h1, Finset.sum_const, hw_card, nsmul_eq_mul]
    field_simp [hcard_pos.ne']
  -- Apply weighted_fourier_local to lamS
  have hexp_M : ∀ α : ℝ, expL2 (lamS (M : ℝ) (N : ℝ)) N M α ≤
      C7 * dlt (M : ℝ) ^ 2 * (M : ℝ) ^ 2 * (N : ℝ) := by
    intro α
    have h := hexp (N : ℝ) (M : ℝ) hMH7 hMN' hMN_le α
    simpa only [Nat.floor_natCast] using h
  have hfC : ∀ n, ‖fC n‖ ≤ 1 := by
    intro n; dsimp [fC]; split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lamR_le_one n
    · norm_num
  have haC : ∀ n, ‖lamS (M : ℝ) (N : ℝ) n‖ ≤ 1 := by
    intro n; unfold lamS
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have h1 := mrInd_mem (s2P (M : ℝ)) (s2Q (M : ℝ) (N : ℝ)) (N : ℝ) n
    have h2 := abs_lamR_le_one n
    rw [abs_of_nonneg h1.1]
    nlinarith only [h1.1, h1.2, h2, abs_nonneg (lamR n)]
  have hwf := weighted_fourier_local fC (lamS (M : ℝ) (N : ℝ)) wC N M
    (C7 * dlt (M : ℝ) ^ 2 * (M : ℝ) ^ 2 * (N : ℝ)) hMpos hfC haC hexp_M
  rw [hsum_w, Complex.norm_real, Real.norm_eq_abs, hw_L1, hw_L2, mul_one] at hwf
  -- Bound the Fourier main term by Kcoeff_1 * (log log M / sqrt(log M)) * N
  have hlogM_ge_e : Real.exp 1 ≤ Real.log (M : ℝ) :=
    (Real.le_log_iff_exp_le hMpos_r).mpr hMee
  have hlogM_ge1 : (1 : ℝ) ≤ Real.log (M : ℝ) := le_trans (Real.one_le_exp zero_le_one) hlogM_ge_e
  have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith
  have hlogP_le_logM : Real.log (P : ℝ) ≤ Real.log (M : ℝ) := Real.log_le_log hPpos hMgeP
  have hratio_MP : (M : ℝ) / ((primeBand q P).card : ℝ) ≤
      8 * (h : ℝ) * (q.totient : ℝ) * Real.log (M : ℝ) := by
    have hinv : 1 / ((primeBand q P).card : ℝ) ≤
        4 * (q.totient : ℝ) * Real.log (P : ℝ) / (P : ℝ) := by
      rw [one_div_le hcard_pos (by positivity)]
      simpa only [one_div_div] using hcard_lb
    calc
      (M : ℝ) / ((primeBand q P).card : ℝ)
        = (M : ℝ) * (1 / ((primeBand q P).card : ℝ)) := div_eq_mul_one_div _ _
      _ ≤ (M : ℝ) * (4 * (q.totient : ℝ) * Real.log (P : ℝ) / (P : ℝ)) := by gcongr
      _ = 8 * (h : ℝ) * (q.totient : ℝ) * Real.log (P : ℝ) := by
          dsimp [M]; push_cast; field_simp [hPpos.ne']; ring
      _ ≤ 8 * (h : ℝ) * (q.totient : ℝ) * Real.log (M : ℝ) := by gcongr
  have hdlt_nn : 0 ≤ dlt (M : ℝ) := dlt_nonneg (by linarith)
  have hwf_main :
      Real.sqrt ((N : ℝ) + 1) * Real.sqrt (1 / ((primeBand q P).card : ℝ) / (M : ℝ)) *
          Real.sqrt (C7 * dlt (M : ℝ) ^ 2 * (M : ℝ) ^ 2 * (N : ℝ)) ≤
        2 * Real.sqrt C7 * Real.sqrt (8 * (h : ℝ) * (q.totient : ℝ)) *
          (Real.log (Real.log (M : ℝ)) / Real.sqrt (Real.log (M : ℝ))) * (N : ℝ) := by
    have hN1 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith
    have hsqrt_N1 : Real.sqrt ((N : ℝ) + 1) * Real.sqrt (N : ℝ) ≤ 2 * (N : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hN1, hNpos_r]⟩
    have hB_split :
        Real.sqrt (C7 * dlt (M : ℝ) ^ 2 * (M : ℝ) ^ 2 * (N : ℝ)) =
          Real.sqrt C7 * dlt (M : ℝ) * (M : ℝ) * Real.sqrt (N : ℝ) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_sq hdlt_nn, Real.sqrt_sq hMpos_r.le]
    have hM_mul :
        Real.sqrt (1 / ((primeBand q P).card : ℝ) / (M : ℝ)) * (M : ℝ) =
          Real.sqrt ((M : ℝ) / ((primeBand q P).card : ℝ)) := by
      have heq : 1 / ((primeBand q P).card : ℝ) / (M : ℝ) * (M : ℝ) ^ 2 =
          (M : ℝ) / ((primeBand q P).card : ℝ) := by
        field_simp [hMpos_r.ne', hcard_pos.ne']
      calc
        Real.sqrt (1 / ((primeBand q P).card : ℝ) / (M : ℝ)) * (M : ℝ)
          = Real.sqrt (1 / ((primeBand q P).card : ℝ) / (M : ℝ)) * Real.sqrt ((M : ℝ) ^ 2) := by
            rw [Real.sqrt_sq hMpos_r.le]
        _ = Real.sqrt (1 / ((primeBand q P).card : ℝ) / (M : ℝ) * (M : ℝ) ^ 2) :=
            (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt ((M : ℝ) / ((primeBand q P).card : ℝ)) := by rw [heq]
    have hsqrt_MP :
        Real.sqrt ((M : ℝ) / ((primeBand q P).card : ℝ)) ≤
          Real.sqrt (8 * (h : ℝ) * (q.totient : ℝ)) * Real.sqrt (Real.log (M : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hratio_MP
    have hdlt_simp :
        dlt (M : ℝ) * Real.sqrt (Real.log (M : ℝ)) =
          Real.log (Real.log (M : ℝ)) / Real.sqrt (Real.log (M : ℝ)) := by
      unfold dlt
      have hspos : 0 < Real.sqrt (Real.log (M : ℝ)) := Real.sqrt_pos.mpr hlogM_pos
      have hsq : Real.sqrt (Real.log (M : ℝ)) ^ 2 = Real.log (M : ℝ) :=
        Real.sq_sqrt hlogM_pos.le
      field_simp [hspos.ne', hlogM_pos.ne']
      rw [hsq]
    rw [hB_split]
    calc
      Real.sqrt ((N : ℝ) + 1) * Real.sqrt (1 / ((primeBand q P).card : ℝ) / (M : ℝ)) *
          (Real.sqrt C7 * dlt (M : ℝ) * (M : ℝ) * Real.sqrt (N : ℝ))
        = (Real.sqrt ((N : ℝ) + 1) * Real.sqrt (N : ℝ)) * Real.sqrt C7 * dlt (M : ℝ) *
            (Real.sqrt (1 / ((primeBand q P).card : ℝ) / (M : ℝ)) * (M : ℝ)) := by ring
      _ = (Real.sqrt ((N : ℝ) + 1) * Real.sqrt (N : ℝ)) * Real.sqrt C7 * dlt (M : ℝ) *
            Real.sqrt ((M : ℝ) / ((primeBand q P).card : ℝ)) := by rw [hM_mul]
      _ ≤ (2 * (N : ℝ)) * Real.sqrt C7 * dlt (M : ℝ) *
            (Real.sqrt (8 * (h : ℝ) * (q.totient : ℝ)) * Real.sqrt (Real.log (M : ℝ))) := by
          gcongr
      _ = 2 * Real.sqrt C7 * Real.sqrt (8 * (h : ℝ) * (q.totient : ℝ)) *
            (dlt (M : ℝ) * Real.sqrt (Real.log (M : ℝ))) * (N : ℝ) := by ring
      _ = _ := by rw [hdlt_simp]
  -- Sieve difference bound between lamR and ind * lamR
  have hdiff_sieve :
      |(1 / ((primeBand q P).card : ℝ)) *
          ∑ p ∈ primeBand q P, ∑ n ∈ Finset.Icc 1 N,
            (if n % q = c % q then lamR n else 0) * lamR (n + p * h) -
        (1 / ((primeBand q P).card : ℝ)) *
          ∑ p ∈ primeBand q P, ∑ n ∈ Finset.Icc 1 N,
            (if n % q = c % q then lamR n else 0) * (ind (n + p * h) * lamR (n + p * h))| ≤
        3 * Cs * C2 * (Real.log (Real.log (M : ℝ)) / Real.sqrt (Real.log (M : ℝ))) * (N : ℝ) := by
    have hrew :
        (1 / ((primeBand q P).card : ℝ)) *
            ∑ p ∈ primeBand q P, ∑ n ∈ Finset.Icc 1 N,
              (if n % q = c % q then lamR n else 0) * lamR (n + p * h) -
          (1 / ((primeBand q P).card : ℝ)) *
            ∑ p ∈ primeBand q P, ∑ n ∈ Finset.Icc 1 N,
              (if n % q = c % q then lamR n else 0) * (ind (n + p * h) * lamR (n + p * h)) =
        (1 / ((primeBand q P).card : ℝ)) *
          ∑ p ∈ primeBand q P, ∑ n ∈ Finset.Icc 1 N,
            (if n % q = c % q then lamR n else 0) * ((1 - ind (n + p * h)) * lamR (n + p * h)) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 1 / ((primeBand q P).card : ℝ))]
    have hper_p : ∀ p ∈ primeBand q P,
        |∑ n ∈ Finset.Icc 1 N,
          (if n % q = c % q then lamR n else 0) * ((1 - ind (n + p * h)) * lamR (n + p * h))| ≤
          Cs * (3 * (N : ℝ)) * (C2 * dlt (M : ℝ)) := by
      intro p hp
      have hpM : p * h ≤ M := by
        dsimp [M]; exact Nat.mul_le_mul_right h (mem_primeBand.mp hp).2.1
      calc
        |∑ n ∈ Finset.Icc 1 N,
            (if n % q = c % q then lamR n else 0) * ((1 - ind (n + p * h)) * lamR (n + p * h))|
          ≤ ∑ n ∈ Finset.Icc 1 N,
              |(if n % q = c % q then lamR n else 0) * ((1 - ind (n + p * h)) * lamR (n + p * h))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 N, (1 - ind (n + p * h)) := by
            refine Finset.sum_le_sum fun n _ => ?_
            have h1 : 0 ≤ 1 - ind (n + p * h) := by
              linarith [(mrInd_mem (s2P (M : ℝ)) (s2Q (M : ℝ) (N : ℝ)) (N : ℝ) (n + p * h)).2]
            have h2 : |(if n % q = c % q then lamR n else 0)| ≤ 1 := by
              split_ifs
              · exact abs_lamR_le_one n
              · norm_num
            have h3 := abs_lamR_le_one (n + p * h)
            rw [abs_mul, abs_mul, abs_of_nonneg h1]
            calc
              |if n % q = c % q then lamR n else 0| * ((1 - ind (n + p * h)) * |lamR (n + p * h)|)
                ≤ 1 * ((1 - ind (n + p * h)) * 1) := by gcongr
              _ = 1 - ind (n + p * h) := by ring
        _ ≤ ∑ m ∈ Finset.Ioc 0 (N + M), (1 - ind m) := by
            have hshift :
                ∑ n ∈ Finset.Icc 1 N, (1 - ind (n + p * h)) =
                  ∑ m ∈ (Finset.Icc 1 N).image (fun n => n + p * h), (1 - ind m) := by
              rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
            rw [hshift]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => by
              linarith [(mrInd_mem (s2P (M : ℝ)) (s2Q (M : ℝ) (N : ℝ)) (N : ℝ) m).2])
            intro m hm
            rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
            rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
            exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
        _ ≤ Cs * (3 * (N : ℝ)) * (C2 * dlt (M : ℝ)) := hSc
    have hsum_p :
        |∑ p ∈ primeBand q P, ∑ n ∈ Finset.Icc 1 N,
            (if n % q = c % q then lamR n else 0) * ((1 - ind (n + p * h)) * lamR (n + p * h))| ≤
          ((primeBand q P).card : ℝ) * (Cs * (3 * (N : ℝ)) * (C2 * dlt (M : ℝ))) := by
      calc
        |∑ p ∈ primeBand q P, _|
          ≤ ∑ p ∈ primeBand q P, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ primeBand q P, (Cs * (3 * (N : ℝ)) * (C2 * dlt (M : ℝ))) :=
            Finset.sum_le_sum hper_p
        _ = ((primeBand q P).card : ℝ) * (Cs * (3 * (N : ℝ)) * (C2 * dlt (M : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hdlt_le : dlt (M : ℝ) ≤ Real.log (Real.log (M : ℝ)) / Real.sqrt (Real.log (M : ℝ)) := by
      unfold dlt
      have hsq : Real.sqrt (Real.log (M : ℝ)) ≤ Real.log (M : ℝ) := by
        rw [Real.sqrt_le_left hlogM_pos.le]; nlinarith only [hlogM_ge1]
      have hll_nn : 0 ≤ Real.log (Real.log (M : ℝ)) :=
        Real.log_nonneg hlogM_ge1
      exact div_le_div_of_nonneg_left hll_nn (Real.sqrt_pos.mpr hlogM_pos) hsq
    calc
      1 / ((primeBand q P).card : ℝ) *
          |∑ p ∈ primeBand q P, _|
        ≤ 1 / ((primeBand q P).card : ℝ) *
            (((primeBand q P).card : ℝ) * (Cs * (3 * (N : ℝ)) * (C2 * dlt (M : ℝ)))) := by
          gcongr
      _ = 3 * Cs * C2 * dlt (M : ℝ) * (N : ℝ) := by
          field_simp [hcard_pos.ne']
      _ ≤ 3 * Cs * C2 * (Real.log (Real.log (M : ℝ)) / Real.sqrt (Real.log (M : ℝ))) * (N : ℝ) := by
          gcongr
  -- Combine all three terms
  have hll_small := (hMll (M : ℝ) hMMll).le
  have htot_K :
      (2 * Real.sqrt C7 * Real.sqrt (8 * (h : ℝ) * (q.totient : ℝ)) + 3 * Cs * C2) *
        (Real.log (Real.log (M : ℝ)) / Real.sqrt (Real.log (M : ℝ))) ≤ δ / 2 := by
    have hK_le : 2 * Real.sqrt C7 * Real.sqrt (8 * (h : ℝ) * (q.totient : ℝ)) + 3 * Cs * C2 ≤ Kcoeff := by
      dsimp [Kcoeff]; linarith
    have hll_nn : 0 ≤ Real.log (Real.log (M : ℝ)) / Real.sqrt (Real.log (M : ℝ)) :=
      div_nonneg (Real.log_nonneg hlogM_ge1) (Real.sqrt_nonneg _)
    calc
      (2 * Real.sqrt C7 * Real.sqrt (8 * (h : ℝ) * (q.totient : ℝ)) + 3 * Cs * C2) *
          (Real.log (Real.log (M : ℝ)) / Real.sqrt (Real.log (M : ℝ)))
        ≤ Kcoeff * (Real.log (Real.log (M : ℝ)) / Real.sqrt (Real.log (M : ℝ))) :=
          mul_le_mul_of_nonneg_right hK_le hll_nn
      _ ≤ Kcoeff * (δ / (2 * Kcoeff)) := mul_le_mul_of_nonneg_left hll_small hKcoeff_pos.le
      _ = δ / 2 := by field_simp [hKcoeff_pos.ne']
  have htri := abs_sub_abs_le_abs_sub
    ((1 / ((primeBand q P).card : ℝ)) * ∑ p ∈ primeBand q P, ∑ n ∈ Finset.Icc 1 N,
      (if n % q = c % q then lamR n else 0) * lamR (n + p * h))
    ((1 / ((primeBand q P).card : ℝ)) * ∑ p ∈ primeBand q P, ∑ n ∈ Finset.Icc 1 N,
      (if n % q = c % q then lamR n else 0) * (ind (n + p * h) * lamR (n + p * h)))
  have hmul_N := mul_le_mul_of_nonneg_right htot_K hNpos_r.le
  linarith only [htri, hdiff_sieve, hwf, hwf_main, hM_div_N, hmul_N]

/-- Abel summation upgrade: converts the uniform average bound into a logarithmic average bound. -/
theorem primeBand_log_avg (q c h : ℕ) (hq : 1 ≤ q) (hh : 1 ≤ h) (δ : ℝ) (hδ : 0 < δ) :
    ∃ P0 : ℕ, 16 ≤ P0 ∧ ∀ P : ℕ, P0 ≤ P → (primeBand q P).Nonempty ∧
      ∃ N0 : ℕ, 3 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
        |(1 / ((primeBand q P).card : ℝ)) *
          ∑ p ∈ primeBand q P, ∑ n ∈ Finset.Icc 1 N,
            (if n % q = c % q then lamR n else 0) * lamR (n + p * h) / (n : ℝ)| ≤
          δ * (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) := by
  obtain ⟨P0, hP0_16, hunif⟩ := primeBand_uniform_avg q c h hq hh (δ / 2) (by positivity)
  refine ⟨P0, hP0_16, ?_⟩
  intro P hP
  obtain ⟨hne, hbound⟩ := hunif P hP
  refine ⟨hne, ?_⟩
  let M : ℕ := 2 * P * h
  let N1 : ℕ := max 3 (M ^ 2 + 1)
  have hharm_tendsto :
      Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ))
        Filter.atTop Filter.atTop := by
    have hlog : Filter.Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 1)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    refine Filter.tendsto_atTop_mono (fun N => ?_) hlog
    induction N with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep : Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k : ℝ) + 1) ≤
          1 / ((k + 1 : ℕ) : ℝ) := by
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [← Real.log_div (by positivity) hk1.ne']
        have hle := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) by positivity)
        have heq : (((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) - 1 = 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hk1.ne']; ring
        linarith only [hle, heq]
      linarith only [ih, hstep]
  let Econst : ℝ := (∑ k ∈ Finset.Icc 1 N1, (1 : ℝ) / (k : ℝ)) + 2
  have hev := (Filter.tendsto_atTop.mp hharm_tendsto) (2 * Econst / δ)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N2, hN2⟩ := hev
  refine ⟨max N1 N2, le_trans (le_max_left 3 _) (le_max_left N1 N2), ?_⟩
  intro N hN
  have hNN1 : N1 ≤ N := (le_max_left _ _).trans hN
  have hNN2 : N2 ≤ N := (le_max_right _ _).trans hN
  let g : ℕ → ℝ := fun n =>
    (1 / ((primeBand q P).card : ℝ)) *
      ∑ p ∈ primeBand q P, (if n % q = c % q then lamR n else 0) * lamR (n + p * h)
  let S : ℕ → ℝ := fun k => ∑ n ∈ Finset.Icc 1 k, g n
  have hLHS_eq :
      (1 / ((primeBand q P).card : ℝ)) *
        ∑ p ∈ primeBand q P, ∑ n ∈ Finset.Icc 1 N,
          (if n % q = c % q then lamR n else 0) * lamR (n + p * h) / (n : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, g n / (n : ℝ) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp [g]
    rw [← Finset.sum_div, mul_div_assoc]
  rw [hLHS_eq]
  -- Abel summation identity: ∑_{n=1}^N g(n)/n = S(N)/N + ∑_{k=1}^{N-1} S(k) * (1/k - 1/(k+1))
  have habel : ∀ m : ℕ, 1 ≤ m →
      ∑ n ∈ Finset.Icc 1 m, g n / (n : ℝ) =
        S m / (m : ℝ) + ∑ k ∈ Finset.Icc 1 (m - 1), S k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp [S]
    | succ k hk ih =>
      have hIcc1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc2 : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hSsucc : S (k + 1) = S k + g (k + 1) := by
        dsimp [S]; rw [hIcc1, Finset.sum_insert (by simp)]; ring
      rw [hIcc1, Finset.sum_insert (by simp), ih, show k + 1 - 1 = k by omega,
        hIcc2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hSsucc]
      ring
  have hN1_le : 1 ≤ N := by omega
  rw [habel N hN1_le]
  have hg_le : ∀ n, |g n| ≤ 1 := by
    intro n
    dsimp [g]
    have hcard_pos : (0 : ℝ) < ((primeBand q P).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    rw [abs_mul, abs_of_pos (by positivity)]
    calc
      1 / ((primeBand q P).card : ℝ) *
          |∑ p ∈ primeBand q P, (if n % q = c % q then lamR n else 0) * lamR (n + p * h)|
        ≤ 1 / ((primeBand q P).card : ℝ) *
            ∑ p ∈ primeBand q P, |(if n % q = c % q then lamR n else 0) * lamR (n + p * h)| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ 1 / ((primeBand q P).card : ℝ) * ∑ _p ∈ primeBand q P, (1 : ℝ) := by
          gcongr with p _
          rw [abs_mul]
          have h1 : |(if n % q = c % q then lamR n else 0)| ≤ 1 := by
            split_ifs
            · exact abs_lamR_le_one n
            · norm_num
          have h2 := abs_lamR_le_one (n + p * h)
          nlinarith only [h1, h2, abs_nonneg (if n % q = c % q then lamR n else 0),
            abs_nonneg (lamR (n + p * h))]
      _ = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, one_div_mul_cancel hcard_pos.ne']
  have hS_triv : ∀ k : ℕ, |S k| ≤ (k : ℝ) := by
    intro k
    calc
      |S k| ≤ ∑ n ∈ Finset.Icc 1 k, |g n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 k, (1 : ℝ) := Finset.sum_le_sum fun n _ => hg_le n
      _ = (k : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; simp
  have hS_small : ∀ k : ℕ, N1 ≤ k → |S k| ≤ (δ / 2) * (k : ℝ) := by
    intro k hk
    have hS_eq : S k = (1 / ((primeBand q P).card : ℝ)) *
        ∑ p ∈ primeBand q P, ∑ n ∈ Finset.Icc 1 k,
          (if n % q = c % q then lamR n else 0) * lamR (n + p * h) := by
      dsimp [S, g]
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [hS_eq]
    have hMk : (2 * P * h : ℝ) ≤ (k : ℝ) ^ (51 / 100 : ℝ) := by
      have hM2k : (M : ℝ) ^ (2 : ℕ) ≤ (k : ℝ) := by
        have : M ^ 2 ≤ k := by
          have := (le_max_right 3 (M ^ 2 + 1)).trans hk
          omega
        exact_mod_cast this
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
        have : 1 ≤ k := by have := (le_max_left 3 (M ^ 2 + 1)).trans hk; omega
        exact_mod_cast this
      have hMsqrt : (M : ℝ) ≤ (k : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.le_sqrt_of_sq_le hM2k
      have hpow : (k : ℝ) ^ (1 / 2 : ℝ) ≤ (k : ℝ) ^ (51 / 100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
      have hMcast : (2 * P * h : ℝ) = (M : ℝ) := by dsimp [M]; push_cast; rfl
      rw [hMcast]
      exact hMsqrt.trans hpow
    exact hbound k hMk
  -- Bound |S N / N| + ∑_{k=1}^{N-1} |S k| * (1/k - 1/(k+1))
  have hterm_diff : ∀ k : ℕ, 1 ≤ k →
      (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) = 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
    intro k hk
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hk0, hk1]; ring
  have hharm_big : 2 * Econst / δ ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := hN2 N hNN2
  have h1_le1 : |S N / (N : ℝ)| ≤ 1 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    rw [abs_div, abs_of_pos hNpos, div_le_one hNpos]
    exact hS_triv N
  have hE1 : Econst ≤ (δ / 2) * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hharm_big (by positivity : 0 ≤ δ / 2)
    have heq : δ / 2 * (2 * Econst / δ) = Econst := by field_simp [hδ.ne']
    linarith only [this, heq]
  have h2_sum :
      |∑ k ∈ Finset.Icc 1 (N - 1), S k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))| ≤
        (∑ k ∈ Finset.Icc 1 N1, (1 : ℝ) / (k : ℝ)) +
          (δ / 2) * (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ)) := by
    calc
      |∑ k ∈ Finset.Icc 1 (N - 1), S k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))|
        ≤ ∑ k ∈ Finset.Icc 1 (N - 1), |S k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 (N - 1),
            ((if k ≤ N1 then (1 : ℝ) / (k : ℝ) else 0) + (δ / 2) * (1 / (k : ℝ))) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          rw [hterm_diff k hk1, abs_mul,
            abs_of_pos (show (0 : ℝ) < 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) by positivity)]
          have hle_inv : (k : ℝ) * (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) ≤ 1 / (k : ℝ) := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) hkpos]
            have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ k + 1)
            nlinarith only [hkpos, this]
          by_cases hle : k ≤ N1
          · rw [ite_eq_left hle]
            have hst := hS_triv k
            have hnn : 0 ≤ (δ / 2) * (1 / (k : ℝ)) := by positivity
            calc
              |S k| * (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)))
                ≤ (k : ℝ) * (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) := by gcongr
              _ ≤ 1 / (k : ℝ) := hle_inv
              _ ≤ 1 / (k : ℝ) + (δ / 2) * (1 / (k : ℝ)) := by linarith
          · rw [ite_eq_right hle, zero_add]
            have hsm := hS_small k (by omega)
            calc
              |S k| * (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)))
                ≤ ((δ / 2) * (k : ℝ)) * (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) := by gcongr
              _ = (δ / 2) * ((k : ℝ) * (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)))) := by ring
              _ ≤ (δ / 2) * (1 / (k : ℝ)) := by gcongr
      _ = (∑ k ∈ Finset.Icc 1 (N - 1), if k ≤ N1 then (1 : ℝ) / (k : ℝ) else 0) +
            (δ / 2) * ∑ k ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / (k : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (∑ k ∈ Finset.Icc 1 N1, (1 : ℝ) / (k : ℝ)) +
            (δ / 2) * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
          have hA :
              (∑ k ∈ Finset.Icc 1 (N - 1), if k ≤ N1 then (1 : ℝ) / (k : ℝ) else 0) ≤
                ∑ k ∈ Finset.Icc 1 N1, (1 : ℝ) / (k : ℝ) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => by positivity)
            intro k hk
            simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
            exact ⟨hk.1.1, hk.2⟩
          have hB : ∑ k ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / (k : ℝ) ≤
              ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => by positivity)
            intro k hk
            rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
            exact Finset.mem_Icc.mpr ⟨hk1, by omega⟩
          gcongr
  have htri_all := abs_add_le (S N / (N : ℝ))
    (∑ k ∈ Finset.Icc 1 (N - 1), S k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)))
  dsimp [Econst] at hE1
  linarith only [htri_all, h1_le1, h2_sum, hE1]

end

end Tao2016
