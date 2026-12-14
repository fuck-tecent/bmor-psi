import Conjectures.Goldbach.Anon03Double.Energy
import Conjectures.Goldbach.Anon03Double.Square
import Conjectures.Goldbach.Anon03Single.AsPad

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, Anon03Single.AsRamare.
In the positive translate the quotient contributes at +q. The dyadic range
can reach 2X, and the resulting interpolation factor remains bounded by 3.
-/

open ASingle
open Finset ArithmeticFunction ChowlaLiouvilleTop
open scoped ArithmeticFunction.Moebius BigOperators Classical
noncomputable section
namespace ADouble

/- Adapted from ChowlaLiouvilleUniformShifts.CuRamare and
   ChowlaTypicalLiouvilleCancellation (Apache-2.0). The weight w counts
   divisors from the original pools throughout the passage to subpools. -/

private def ramareRow (h M N : ℕ) (α β F_q : ℕ → ℂ) (w : ℕ → ℝ) (a : ℕ) : ℂ :=
  ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
    if 0 < m * n + h ∧ a ∣ m * n + h then
      α m * β n * (((1 / w ((m * n + h) / a) : ℝ) : ℂ) * F_q ((m * n + h) / a))
    else 0

set_option maxHeartbeats 800000 in
private lemma ramare_row_sum {k X h M N K_j : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (hX : 1 ≤ X) (hh : 1 ≤ h) (hhX : h ≤ X) (hMN : M * N ≤ X) {E_bd : ℝ} (hEbd : 0 ≤ E_bd)
    (hV_pos : ∀ i : Fin k, 0 < P.V i)
    (ha_lt : ∀ a ∈ ChowlaMinor.prodSet P, a < 2 ^ K_j)
    (α β F_q : ℕ → ℂ) (w : ℕ → ℝ) (hw_ge1 : ∀ q, 1 ≤ w q)
    (hmn_lt : ∀ m ∈ Ioc M (2 * M), ∀ n ∈ Ioc N (2 * N), β n ≠ 0 → m * n < X)
    (hFq_bd : ∀ q, ‖F_q q‖ ≤ 1)
    (henergy : ∀ j ∈ Icc (-1 : ℤ) (K_j : ℤ),
      ‖ADouble.Min.ramareEnergy P h M N α β j‖ ≤ E_bd * (2 : ℝ) ^ j) :
    ‖∑ a ∈ ChowlaMinor.prodSet P, ramareRow h M N α β F_q w a‖ ≤
      3 * ((K_j + 2 : ℕ) : ℝ) * (∏ i : Fin k, P.V i) * Real.sqrt ((X : ℝ) * E_bd) := by
  let V := ∏ i : Fin k, P.V i
  have hVpos : 0 < V := Finset.prod_pos fun i _ => hV_pos i
  let Sj : ℤ → ℂ := fun j =>
    ∑ a ∈ ChowlaMinor.prodSet P, (GoldbachVaughan.jv j a : ℂ) *
      ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
        if 0 < m * n + h ∧ a ∣ m * n + h then
          α m * β n * (((1 / w ((m * n + h) / a) : ℝ) : ℂ) * F_q ((m * n + h) / a))
        else 0
  have hmain_eq : (∑ a ∈ ChowlaMinor.prodSet P, ramareRow h M N α β F_q w a) =
      ∑ j ∈ Icc (-1 : ℤ) (K_j : ℤ), Sj j := by
    dsimp only [Sj]
    symm
    rw [Finset.sum_comm]
    refine sum_congr rfl fun a ha => ?_
    have ha1 : 1 ≤ a := by
      rcases mem_image.mp ha with ⟨tup, htup, rfl⟩
      exact Finset.one_le_prod fun i _ => (P.prime_mem i _ (Fintype.mem_piFinset.mp htup i)).one_le
    have hqnj : ∑ j ∈ Icc (-1 : ℤ) (K_j : ℤ), (GoldbachVaughan.jv j a : ℂ) = 1 := by
      exact_mod_cast GoldbachVaughan.qnj ha1 (ha_lt a ha)
    rw [← Finset.sum_mul, hqnj, one_mul]
    rfl
  -- Bound the contribution from each dyadic scale.
  have hSj_le : ∀ j ∈ Icc (-1 : ℤ) (K_j : ℤ), ‖Sj j‖ ≤ 3 * V * Real.sqrt ((X : ℝ) * E_bd) := by
    intro j hj
    set Y : ℝ := (2 : ℝ) ^ j
    have hY : 0 < Y := by dsimp [Y]; positivity
    by_cases hYX : 2*(X : ℝ) < Y
    · have h0 : Sj j = 0 := by
        dsimp only [Sj]
        refine sum_eq_zero fun a _ => ?_
        by_cases hjv : GoldbachVaughan.jv j a = 0
        · simp [hjv]
        · have hav := GoldbachVaughan.q0v hjv
          have hha : 2*X < a := by exact_mod_cast hYX.trans hav.2.1
          have hinner : (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
              if 0 < m * n + h ∧ a ∣ m * n + h then
                α m * β n * (((1 / w ((m * n + h) / a) : ℝ) : ℂ) * F_q ((m * n + h) / a))
              else 0) = 0 := by
            refine sum_eq_zero fun m hm => sum_eq_zero fun n hn => ?_
            by_cases hβ0 : β n = 0
            · simp [hβ0]
            have hmn := hmn_lt m hm n hn hβ0
            refine ite_eq_right ?_
            rintro ⟨hlt, hdvd⟩
            have hle := Nat.le_of_dvd (by omega : 0 < m * n + h) hdvd
            omega
          rw [hinner, mul_zero]
      rw [h0, norm_zero]; positivity
    · push Not at hYX
      set Qtop : ℕ := ⌊((4 * M * N + h : ℕ) : ℝ) / Y⌋₊ + 1
      let Zq : ℤ → ℂ := fun q =>
        ∑ a ∈ ChowlaMinor.prodSet P, (GoldbachVaughan.jv j a : ℂ) *
          ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
            if (h : ℤ) + (m * n : ℤ) = (a : ℤ) * q then α m * β n else 0
      -- The positive natural quotient contributes at q in Zq.
      have hSj_fib : Sj j =
          ∑ q ∈ Icc 1 Qtop, (((1 / w q : ℝ) : ℂ) * F_q q) * Zq ((q : ℤ)) := by
        dsimp only [Sj, Zq]
        symm
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun m hm => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun n hn => ?_
        by_cases hjv : GoldbachVaughan.jv j a = 0
        · simp [hjv]
        · have hav := GoldbachVaughan.q0v hjv
          by_cases hc : 0 < m * n + h ∧ a ∣ m * n + h
          · rcases hc with ⟨hlt, hdvd⟩
            set q0 : ℕ := (m * n + h) / a
            have hq0_eq : (h : ℤ) + (m * n : ℤ) = (a : ℤ) * (q0 : ℤ) := by
              have hmul : a * q0 = m * n + h := Nat.mul_div_cancel' hdvd
              rw [add_comm]; exact_mod_cast hmul.symm
            have hq0_mem : q0 ∈ Icc 1 Qtop := by
              refine mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hav.1, ?_⟩
              have hq0_le : (q0 : ℝ) ≤ ((4 * M * N + h : ℕ) : ℝ) / Y := by
                rw [le_div_iff₀ hY]
                have h1 : (q0 : ℝ) * Y ≤ (q0 : ℝ) * (a : ℝ) :=
                  mul_le_mul_of_nonneg_left hav.2.1.le (Nat.cast_nonneg _)
                have h2 : (q0 : ℝ) * (a : ℝ) ≤ ((4 * M * N + h : ℕ) : ℝ) := by
                  have hmn := Nat.mul_le_mul (mem_Ioc.mp hm).2 (mem_Ioc.mp hn).2
                  have hprod : a * q0 ≤ 4 * M * N + h := by
                    rw [show a * q0 = m * n + h from Nat.mul_div_cancel' hdvd]
                    nlinarith
                  rw [mul_comm]; exact_mod_cast hprod
                exact h1.trans h2
              have htop : ((4 * M * N + h : ℕ) : ℝ) / Y < (Qtop : ℝ) := by
                dsimp [Qtop]; push_cast; exact Nat.lt_floor_add_one _
              exact_mod_cast (hq0_le.trans_lt htop).le
            rw [ite_eq_left ⟨hlt, hdvd⟩]
            rw [Finset.sum_eq_single q0]
            · rw [ite_eq_left hq0_eq]; ring
            · intro q _ hne
              have hne_eq : ¬ ((h : ℤ) + (m * n : ℤ) = (a : ℤ) * (q : ℤ)) := fun heq => by
                have : (q : ℤ) = (q0 : ℤ) := mul_left_cancel₀ (by have := hav.1; omega : (a : ℤ) ≠ 0) (heq.symm.trans hq0_eq)
                exact hne (by omega)
              rw [ite_eq_right hne_eq]; ring
            · intro hnm; exact absurd hq0_mem hnm
          · rw [ite_eq_right hc, mul_zero]
            refine sum_eq_zero fun q hq => ?_
            have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
            have hne_eq : ¬ ((h : ℤ) + (m * n : ℤ) = (a : ℤ) * (q : ℤ)) := fun heq => by
              apply hc
              have hpos_aq : (0 : ℤ) < (a : ℤ) * (q : ℤ) :=
                mul_pos (by exact_mod_cast hav.1) (by exact_mod_cast hq1)
              have hlt : 0 < m * n + h := by omega
              have hdvd : a ∣ m * n + h := ⟨q, by omega⟩
              exact ⟨hlt, hdvd⟩
            rw [ite_eq_right hne_eq]; ring
      have hCS : ‖Sj j‖ ^ 2 ≤ (Qtop : ℝ) * ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), ‖Zq q‖ ^ 2 := by
        have htri : ‖Sj j‖ ≤ ∑ q ∈ Icc 1 Qtop, (1 : ℝ) * ‖Zq ((q : ℤ))‖ := by
          rw [hSj_fib]
          refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
          rw [norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (one_div_nonneg.mpr (by linarith [hw_ge1 q]))]
          have h1 : 1 / w q ≤ 1 := div_le_one_of_le₀ (hw_ge1 q) (by linarith [hw_ge1 q])
          have h2 : (1 / w q) * ‖F_q q‖ ≤ 1 := (mul_le_mul h1 (hFq_bd q) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
          nlinarith [norm_nonneg (Zq ((q : ℤ)))]
        have hsq1 : ‖Sj j‖ ^ 2 ≤ (∑ q ∈ Icc 1 Qtop, (1 : ℝ) * ‖Zq ((q : ℤ))‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Icc 1 Qtop) (fun _ => (1 : ℝ)) (fun q => ‖Zq ((q : ℤ))‖)
        have hcard : ∑ _q ∈ Icc 1 Qtop, (1 : ℝ) ^ 2 = (Qtop : ℝ) := by simp [Nat.card_Icc]
        rw [hcard] at hcs
        have hsub : ∑ q ∈ Icc 1 Qtop, ‖Zq ((q : ℤ))‖ ^ 2 ≤ ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), ‖Zq q‖ ^ 2 := by
          have hinj : Set.InjOn (fun q : ℕ => (q : ℤ)) (Icc 1 Qtop : Set ℕ) := fun x _ y _ h => by dsimp only at h; omega
          have hmaps : (Icc 1 Qtop).image (fun q : ℕ => (q : ℤ)) ⊆ Icc (-(Qtop : ℤ)) (Qtop : ℤ) := by
            intro z hz
            rcases mem_image.mp hz with ⟨q, hq, rfl⟩
            rcases mem_Icc.mp hq with ⟨h1, h2⟩
            exact mem_Icc.mpr ⟨by omega, by omega⟩
          rw [← Finset.sum_image (f := fun z : ℤ => ‖Zq z‖ ^ 2) (fun x hx y hy h => hinj hx hy h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ => sq_nonneg _
        exact hsq1.trans (hcs.trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg Qtop)))
      have henergy_eq : ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), (‖Zq q‖ ^ 2 : ℂ) =
          ((V ^ 2 : ℝ) : ℂ) * ADouble.Min.ramareEnergy P h M N α β j := by
        unfold ADouble.Min.ramareEnergy
        rw [show ADouble.Min.prodSet P = ChowlaMinor.prodSet P from rfl]
        have hV2 : ((V ^ 2 : ℝ) : ℂ) * (((V ^ (-2 : ℝ) : ℝ) : ℂ)) = 1 := by
          rw [← Complex.ofReal_mul, ← Real.rpow_natCast V 2, ← Real.rpow_add hVpos]
          norm_num
        rw [← mul_assoc, hV2, one_mul]
        have hnorm_sq : ∀ q : ℤ, (‖Zq q‖ ^ 2 : ℂ) = Zq q * star (Zq q) := fun q => by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        simp_rw [hnorm_sq]
        dsimp only [Zq]
        simp_rw [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        -- Swap q inside a, b
        have hsw : ∀ (G : ℤ → ℕ → ℕ → ℂ),
            (∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), ∑ a ∈ ChowlaMinor.prodSet P, ∑ b ∈ ChowlaMinor.prodSet P, G q a b) =
            ∑ a ∈ ChowlaMinor.prodSet P, ∑ b ∈ ChowlaMinor.prodSet P, ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), G q a b := by
          intro G; rw [Finset.sum_comm]; refine sum_congr rfl fun a _ => Finset.sum_comm
        rw [hsw]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        refine sum_congr rfl fun q _ => ?_
        simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
        refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
        have hja : star (GoldbachVaughan.jv j b : ℂ) = (GoldbachVaughan.jv j b : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal]
        by_cases h1 : (h : ℤ) + (m * n : ℤ) = (a : ℤ) * q <;>
          by_cases h2 : (h : ℤ) + (r * s : ℤ) = (b : ℤ) * q <;>
          simp [h1, h2, hja]
        ring
      have hZq_le : ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), ‖Zq q‖ ^ 2 ≤ V ^ 2 * (E_bd * Y) := by
        have hre : (∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), (‖Zq q‖ ^ 2 : ℂ)).re =
            ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), ‖Zq q‖ ^ 2 := by
          rw [Complex.re_sum]
          exact sum_congr rfl fun q _ => by rw [← Complex.ofReal_pow, Complex.ofReal_re]
        rw [← hre, henergy_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (henergy j hj)) (sq_nonneg V)
      -- The signed energy retains its original cutoff. The scale X controls both summands.
      have hQtop_le : (Qtop : ℝ) ≤ 7 * (X : ℝ) / Y := by
        have hfl : (⌊((4 * M * N + h : ℕ) : ℝ) / Y⌋₊ : ℝ) ≤ ((4 * M * N + h : ℕ) : ℝ) / Y :=
          Nat.floor_le (by positivity)
        have h5X : ((4 * M * N + h : ℕ) : ℝ) ≤ 5 * (X : ℝ) := by
          have : 4 * M * N + h ≤ 5 * X := by nlinarith
          exact_mod_cast this
        have h1 : (1 : ℝ) ≤ 2 * (X : ℝ) / Y := (one_le_div hY).mpr hYX
        dsimp only [Qtop]; rw [Nat.cast_add, Nat.cast_one]
        have hdiv : ((4 * M * N + h : ℕ) : ℝ) / Y ≤ 5 * (X : ℝ) / Y :=
          div_le_div_of_nonneg_right h5X hY.le
        have : 5 * (X : ℝ) / Y + 2 * (X : ℝ) / Y = 7 * (X : ℝ) / Y := by ring
        linarith
      have hsq_fin : ‖Sj j‖ ^ 2 ≤ (3 * V * Real.sqrt ((X : ℝ) * E_bd)) ^ 2 := by
        calc ‖Sj j‖ ^ 2 ≤ (Qtop : ℝ) * (V ^ 2 * (E_bd * Y)) :=
              hCS.trans (mul_le_mul_of_nonneg_left hZq_le (Nat.cast_nonneg Qtop))
          _ ≤ (7 * (X : ℝ) / Y) * (V ^ 2 * (E_bd * Y)) :=
              mul_le_mul_of_nonneg_right hQtop_le (by positivity)
          _ = 7 * V ^ 2 * ((X : ℝ) * E_bd) := by field_simp [hY.ne']
          _ ≤ 9 * V ^ 2 * ((X : ℝ) * E_bd) := by
              have : 0 ≤ V ^ 2 * ((X : ℝ) * E_bd) := by positivity
              nlinarith
          _ = (3 * V * Real.sqrt ((X : ℝ) * E_bd)) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_fin
  rw [hmain_eq]
  calc ‖∑ j ∈ Icc (-1 : ℤ) (K_j : ℤ), Sj j‖
      ≤ ∑ j ∈ Icc (-1 : ℤ) (K_j : ℤ), ‖Sj j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Icc (-1 : ℤ) (K_j : ℤ), (3 * V * Real.sqrt ((X : ℝ) * E_bd)) := sum_le_sum hSj_le
    _ = ((Icc (-1 : ℤ) (K_j : ℤ)).card : ℝ) * (3 * V * Real.sqrt ((X : ℝ) * E_bd)) := by simp
    _ = 3 * ((K_j + 2 : ℕ) : ℝ) * V * Real.sqrt ((X : ℝ) * E_bd) := by
        rw [Int.card_Icc]; have : ((K_j : ℤ) + 1 - (-1 : ℤ)).toNat = K_j + 2 := by omega
        rw [this]; ring

set_option maxHeartbeats 800000 in
/-- The Ramare bound for a factorizable weight with a prime twist, using
energy bounds uniform over admissible subpools. -/
lemma ramare_cs_energy_bound {k X h M N K_j : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (hX : 1 ≤ X) (hh : 1 ≤ h) (hhX : h ≤ X) (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : M * N ≤ X)
    {Cβ pMin E_bd : ℝ} (hCβ : 0 ≤ Cβ) (hpMin : 4 ≤ pMin) (hEbd : 0 ≤ E_bd)
    (hV_eq : ∀ i, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / p)
    (hV : ∀ i, (1 / 4 : ℝ) ≤ P.V i ∧ P.V i ≤ 3)
    (hpool : ∀ i : Fin k, ∀ p ∈ P.pool i, p.Coprime h ∧ pMin ≤ (p : ℝ) ∧ p ^ 2 ≤ M)
    (ha_lt : ∀ a ∈ ChowlaMinor.prodSet P, a < 2 ^ K_j)
    (α β F σ F_q : ℕ → ℂ)
    (hα_bd : ∀ m ∈ Ioc M (2 * M), ‖α m‖ ≤ 1)
    (hβ_bd : ∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ Cβ)
    (hmn_lt : ∀ m ∈ Ioc M (2 * M), ∀ n ∈ Ioc N (2 * N), β n ≠ 0 → m * n < X)
    (hF : Extract P F σ F_q)
    (henergy : ∀ Q, SubPool Q P → ∀ j ∈ Icc (-1 : ℤ) (K_j : ℤ),
      ‖ADouble.Min.ramareEnergy Q h M N α β j‖ ≤ E_bd * (2 : ℝ) ^ j) :
    ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α m * β n * F (m * n + h)‖ ≤
      3 * ((K_j + 2 : ℕ) : ℝ) * (24 : ℝ) ^ k * Real.sqrt ((X : ℝ) * E_bd) +
      8 * (k : ℝ) * Cβ * ((M * N : ℕ) : ℝ) / pMin := by
  let ω : Fin k → ℕ → ℕ := fun i n => ((P.pool i).filter (fun p => p ∣ n)).card
  let w : ℕ → ℝ := fun q => ((∏ i : Fin k, (1 + ω i q) : ℕ) : ℝ)
  have hw_ge1 : ∀ q, 1 ≤ w q := fun q => by
    dsimp [w]; exact_mod_cast Finset.one_le_prod fun i _ => Nat.le_add_right 1 _
  have htw : ∀ a : ℕ, ∀ q : ℕ, ‖twist σ a * F_q q‖ ≤ 1 := by
    intro a q
    have ht : ‖twist σ a‖ ≤ 1 := by
      unfold twist
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun p _ => hF.weight p)
    rw [norm_mul]
    exact (mul_le_mul ht (hF.tail q) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  -- Expand the positive difference into weighted divisors from the prime pools.
  let mainSum : ℂ :=
    ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
      ∑ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ m * n + h),
        if 0 < m * n + h then α m * β n * (((1 / w ((m * n + h) / a) : ℝ) : ℂ) * (twist σ a * F_q ((m * n + h) / a))) else 0
  have hexcise :
      ‖(∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α m * β n * F (m * n + h)) - mainSum‖ ≤
        8 * (k : ℝ) * Cβ * ((M * N : ℕ) : ℝ) / pMin := by
    have hdiff_eq :
        (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α m * β n * F (m * n + h)) - mainSum =
        ∑ mn ∈ Ioc M (2 * M) ×ˢ Ioc N (2 * N),
          α mn.1 * β mn.2 *
            (F (mn.1 * mn.2 + h) -
              ∑ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ mn.1 * mn.2 + h),
                if 0 < mn.1 * mn.2 + h then
                  (((1 / w ((mn.1 * mn.2 + h) / a) : ℝ) : ℂ) * (twist σ a * F_q ((mn.1 * mn.2 + h) / a)))
                else 0) := by
      dsimp only [mainSum]
      rw [← Finset.sum_sub_distrib, Finset.sum_product]
      refine sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine sum_congr rfl fun n _ => ?_
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine sum_congr rfl fun a _ => ?_
      split_ifs <;> ring
    rw [hdiff_eq]
    -- Each nonzero term has 0 < mn.1 * mn.2 + h and ∃ i, ∃ p ∈ P.pool i, p^2 ∣ mn.1 * mn.2 + h
    have hpt : ∀ mn ∈ Ioc M (2 * M) ×ˢ Ioc N (2 * N),
        ‖α mn.1 * β mn.2 *
          (F (mn.1 * mn.2 + h) -
            ∑ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ mn.1 * mn.2 + h),
              if 0 < mn.1 * mn.2 + h then
                (((1 / w ((mn.1 * mn.2 + h) / a) : ℝ) : ℂ) * (twist σ a * F_q ((mn.1 * mn.2 + h) / a)))
              else 0)‖ ≤
          if 0 < mn.1 * mn.2 + h ∧ ∃ i : Fin k, ∃ p ∈ P.pool i, p ^ 2 ∣ mn.1 * mn.2 + h then
            2 * Cβ
          else 0 := by
      intro mn hmn
      rcases mem_product.mp hmn with ⟨hm, hn⟩
      by_cases hlt : 0 < mn.1 * mn.2 + h
      · set v := mn.1 * mn.2 + h
        have hv1 : 1 ≤ v := by omega
        by_cases hsq : ∃ i : Fin k, ∃ p ∈ P.pool i, p ^ 2 ∣ v
        · rw [ite_eq_left ⟨hlt, hsq⟩]
          rw [norm_mul, norm_mul]
          have hsum_le1 :
              ‖∑ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ v),
                if 0 < mn.1 * mn.2 + h then (((1 / w (v / a) : ℝ) : ℂ) * (twist σ a * F_q (v / a))) else 0‖ ≤ 1 := by
            refine (norm_sum_le _ _).trans ?_
            calc _ ≤ ∑ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ v), (1 : ℝ) / w (v / a) := by
                  refine sum_le_sum fun a _ => ?_
                  have hw_nn : 0 ≤ (1 : ℝ) / w (v / a) := one_div_nonneg.mpr (by linarith [hw_ge1 (v / a)])
                  rw [ite_eq_left hlt, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nn]
                  exact (mul_le_mul_of_nonneg_left (htw a _) hw_nn).trans_eq (mul_one _)
              _ ≤ 1 := ramare_weight_sum_le_one P hv1
          have hdiff_le2 :
              ‖F v - ∑ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ v),
                if 0 < mn.1 * mn.2 + h then (((1 / w (v / a) : ℝ) : ℂ) * (twist σ a * F_q (v / a))) else 0‖ ≤ 2 :=
            (norm_sub_le _ _).trans (by linarith [hF.bd v, hsum_le1])
          have hα1 := hα_bd mn.1 hm
          have hβ1 := hβ_bd mn.2 hn
          calc ‖α mn.1‖ * ‖β mn.2‖ * ‖_‖ ≤ (1 * Cβ) * 2 :=
                mul_le_mul (mul_le_mul hα1 hβ1 (norm_nonneg _) zero_le_one) hdiff_le2 (norm_nonneg _) (mul_nonneg zero_le_one hCβ)
            _ = 2 * Cβ := by ring
        · rw [ite_eq_right (fun hc => hsq hc.2)]
          push Not at hsq
          have hzero : F v -
              ∑ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ v),
                (if 0 < mn.1 * mn.2 + h then (((1 / w (v / a) : ℝ) : ℂ) * (twist σ a * F_q (v / a))) else 0) = 0 := by
            have ha_cop : ∀ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ v), a.Coprime (v / a) := by
              intro a ha
              rcases mem_filter.mp ha with ⟨haP, hav⟩
              rcases mem_image.mp haP with ⟨tup, htup, rfl⟩
              have hmem := Fintype.mem_piFinset.mp htup
              refine Nat.Coprime.prod_left fun i _ => ?_
              have hpr := P.prime_mem i (tup i) (hmem i)
              refine hpr.coprime_iff_not_dvd.mpr fun hdv_q => ?_
              have hmul : (∏ j : Fin k, tup j) * (v / ∏ j : Fin k, tup j) = v := Nat.mul_div_cancel' hav
              have hp2 : (tup i) ^ 2 ∣ v := by
                rw [← hmul, sq]
                exact mul_dvd_mul (Finset.dvd_prod_of_mem tup (mem_univ i)) hdv_q
              exact hsq i (tup i) (hmem i) hp2
            have hFq_eq : ∀ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ v), twist σ a * F_q (v / a) = F v := by
              intro a ha
              rcases mem_filter.mp ha with ⟨haP, hav⟩
              have hq1 : 1 ≤ v / a := Nat.div_pos (Nat.le_of_dvd hv1 hav)
                (by rcases mem_image.mp haP with ⟨tup, htup, rfl⟩; exact Finset.one_le_prod fun i _ => (P.prime_mem i _ (Fintype.mem_piFinset.mp htup i)).one_le)
              have h := hF.fac a haP (v / a) hq1 (ha_cop a ha)
              rw [Nat.mul_div_cancel' hav] at h
              exact h.symm
            have hram := ChowlaBoxRamare.ramare_active_indicator P.pool P.prime_mem P.disjoint_pools v hv1 hsq
            dsimp only at hram
            have hramC : (if ∀ i : Fin k, 1 ≤ ω i v then (1 : ℂ) else 0) =
                ∑ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ v), ((1 / w (v / a) : ℝ) : ℂ) := by
              have h1 := congrArg (fun x : ℝ => (x : ℂ)) hram
              simpa [ChowlaMinor.prodSet, ω, w, apply_ite Complex.ofReal] using h1
            have hrhs_eq :
                (∑ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ v),
                  if 0 < mn.1 * mn.2 + h then (((1 / w (v / a) : ℝ) : ℂ) * (twist σ a * F_q (v / a))) else 0) =
                (if ∀ i : Fin k, 1 ≤ ω i v then (1 : ℂ) else 0) * F v := by
              rw [hramC, Finset.sum_mul]
              refine sum_congr rfl fun a ha => ?_
              rw [ite_eq_left hlt, hFq_eq a ha]
            rw [hrhs_eq]
            by_cases hFv : F v = 0
            · simp [hFv]
            · rw [ite_eq_left (hF.supp v hFv), one_mul, sub_self]
          rw [hzero, mul_zero, norm_zero]
      · omega
    refine (norm_sum_le _ _).trans ((sum_le_sum hpt).trans ?_)
    have hunion_le :
        (∑ mn ∈ Ioc M (2 * M) ×ˢ Ioc N (2 * N),
          if 0 < mn.1 * mn.2 + h ∧ ∃ i : Fin k, ∃ p ∈ P.pool i, p ^ 2 ∣ mn.1 * mn.2 + h then 2 * Cβ else 0) ≤
        (2 * Cβ) * ∑ i : Fin k, ∑ p ∈ P.pool i,
          (((Ioc M (2 * M) ×ˢ Ioc N (2 * N)).filter (fun mn => 0 < mn.1 * mn.2 + h ∧ p ^ 2 ∣ mn.1 * mn.2 + h)).card : ℝ) := by
      have h1 : ∀ mn ∈ Ioc M (2 * M) ×ˢ Ioc N (2 * N),
          (if 0 < mn.1 * mn.2 + h ∧ ∃ i : Fin k, ∃ p ∈ P.pool i, p ^ 2 ∣ mn.1 * mn.2 + h then 2 * Cβ else 0) ≤
          (2 * Cβ) * ∑ i : Fin k, ∑ p ∈ P.pool i,
            if 0 < mn.1 * mn.2 + h ∧ p ^ 2 ∣ mn.1 * mn.2 + h then (1 : ℝ) else 0 := by
        intro mn _
        split_ifs with hc
        · rcases hc with ⟨hlt, i0, p0, hp0, hd0⟩
          have hge1 : (1 : ℝ) ≤ ∑ i : Fin k, ∑ p ∈ P.pool i,
              if 0 < mn.1 * mn.2 + h ∧ p ^ 2 ∣ mn.1 * mn.2 + h then (1 : ℝ) else 0 := by
            have hinner : (1 : ℝ) ≤ ∑ p ∈ P.pool i0,
                if 0 < mn.1 * mn.2 + h ∧ p ^ 2 ∣ mn.1 * mn.2 + h then (1 : ℝ) else 0 := by
              have hs := Finset.single_le_sum
                (f := fun p => if 0 < mn.1 * mn.2 + h ∧ p ^ 2 ∣ mn.1 * mn.2 + h then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) hp0
              rwa [ite_eq_left ⟨hlt, hd0⟩] at hs
            have houter := Finset.single_le_sum
              (f := fun i => ∑ p ∈ P.pool i, if 0 < mn.1 * mn.2 + h ∧ p ^ 2 ∣ mn.1 * mn.2 + h then (1 : ℝ) else 0)
              (fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num) (mem_univ i0)
            linarith
          nlinarith
        · exact mul_nonneg (by linarith) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      refine (sum_le_sum h1).trans_eq ?_
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [Finset.sum_boole, Finset.card_filter]
    refine hunion_le.trans ?_
    have hper_i : ∀ i : Fin k,
        ∑ p ∈ P.pool i,
          (((Ioc M (2 * M) ×ˢ Ioc N (2 * N)).filter (fun mn => 0 < mn.1 * mn.2 + h ∧ p ^ 2 ∣ mn.1 * mn.2 + h)).card : ℝ) ≤
        4 * ((M * N : ℕ) : ℝ) / pMin := fun i => by
      calc ∑ p ∈ P.pool i, _
          ≤ ∑ p ∈ P.pool i, (2 * ((M * N : ℕ) : ℝ) / ((p : ℝ) ^ 2)) :=
            sum_le_sum fun p hp => ADouble.card_psq_dvd_shift_le (P.prime_mem i p hp) (hpool i p hp).1 (hpool i p hp).2.2
        _ = (2 * ((M * N : ℕ) : ℝ)) * ∑ p ∈ P.pool i, (1 : ℝ) / ((p : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; exact sum_congr rfl fun p _ => by ring
        _ ≤ (2 * ((M * N : ℕ) : ℝ)) * (2 / pMin) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le (P.pool i) hpMin fun p hp => (hpool i p hp).2.1) (by positivity)
        _ = 4 * ((M * N : ℕ) : ℝ) / pMin := by ring
    calc (2 * Cβ) * ∑ i : Fin k, ∑ p ∈ P.pool i, _
        ≤ (2 * Cβ) * ∑ _i : Fin k, (4 * ((M * N : ℕ) : ℝ) / pMin) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hper_i i) (by linarith)
      _ = 8 * (k : ℝ) * Cβ * ((M * N : ℕ) : ℝ) / pMin := by simp; ring
  -- Separate the twists before applying Cauchy-Schwarz.
  have hmain_eq : mainSum =
      ∑ a ∈ ChowlaMinor.prodSet P, twist σ a * ramareRow h M N α β F_q w a := by
    dsimp only [mainSum, ramareRow]
    symm
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun n _ => ?_
    rw [Finset.sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases h1 : 0 < m * n + h <;> by_cases h2 : a ∣ m * n + h <;> simp [h1, h2]
    ring
  have hmain_le : ‖mainSum‖ ≤
      3 * ((K_j + 2 : ℕ) : ℝ) * (24 : ℝ) ^ k * Real.sqrt ((X : ℝ) * E_bd) := by
    rw [hmain_eq]
    calc _ ≤ (8 : ℝ) ^ k *
        (3 * ((K_j + 2 : ℕ) : ℝ) * (3 : ℝ) ^ k * Real.sqrt ((X : ℝ) * E_bd)) := by
          refine pad P hV_eq hV σ (ramareRow h M N α β F_q w) hF.weight _ ?_
          intro Q hQ
          have hpos : ∀ i, 0 < Q.V i := fun i => lt_of_lt_of_le (by norm_num) (hQ.bd i).1
          have hsub : ChowlaMinor.prodSet Q ⊆ ChowlaMinor.prodSet P := by
            apply Finset.image_subset_image
            intro t ht
            exact Fintype.mem_piFinset.mpr fun i => hQ.sub i (Fintype.mem_piFinset.mp ht i)
          have hv : (∏ i : Fin k, Q.V i) ≤ (3 : ℝ) ^ k := by
            calc _ ≤ ∏ _i : Fin k, (3 : ℝ) := Finset.prod_le_prod₀
                        (fun i _ => (hpos i).le) (fun i _ => (hQ.bd i).2)
              _ = _ := by simp
          refine (ramare_row_sum Q hX hh hhX hMN hEbd hpos (fun a ha => ha_lt a (hsub ha))
            α β F_q w hw_ge1 hmn_lt hF.tail (henergy Q hQ)).trans ?_
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity))
            (Real.sqrt_nonneg _)
      _ = _ := by rw [show (24 : ℝ) = 8 * 3 by norm_num, mul_pow]; ring
  have htri : ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α m * β n * F (m * n + h)‖ ≤
      ‖(∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α m * β n * F (m * n + h)) - mainSum‖ + ‖mainSum‖ := by
    have := norm_add_le ((∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α m * β n * F (m * n + h)) - mainSum) mainSum
    rwa [sub_add_cancel] at this
  linarith

end ADouble
end
