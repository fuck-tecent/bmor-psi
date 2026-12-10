import Mathlib
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.TranslatedGrid

/-!
# Sharp L2 Energy, Sobolev Moment, and Progression Threshold (Theorem 3A(i))

Combines `TranslatedGrid` (Lemma 7), `SobolevAndMoment` (`sobolev_sup_sq_le`), and
`FourierDiscrepancy` (`fourier_discrepancy_even`) to prove Theorem 3A(i) of
Karalis & Cleveland (2026-12-07) under GRH.
-/

namespace KcDeviation

open Real Complex MeasureTheory Set Finset Filter ArithmeticFunction DirichletCharacter
open GoldbachDensity GoldbachDensityCircle AddCircle

private lemma exp_two_mul_ge_pow_two_mul_sq (k : ℕ) :
    ((k : ℝ) + 1) ^ 2 * Real.exp (-2 * (k : ℝ)) ≤ 2 * (1 / 2 : ℝ) ^ k := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hek1 : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
    have h1 : (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) he1 k
    rwa [← Real.exp_nat_mul, mul_one] at h1
  have hek2 : ((k : ℝ) + 1) ^ 2 / 2 ≤ Real.exp (k : ℝ) := by
    have h1 := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg (α := ℝ) k) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h1
    nlinarith
  have hprod : (2 : ℝ) ^ k * (((k : ℝ) + 1) ^ 2 / 2) ≤ Real.exp (2 * (k : ℝ)) := by
    have h2 : Real.exp (2 * (k : ℝ)) = Real.exp (k : ℝ) * Real.exp (k : ℝ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    exact mul_le_mul hek1 hek2 (by positivity) (Real.exp_pos _).le
  have hinv : Real.exp (-2 * (k : ℝ)) = (Real.exp (2 * (k : ℝ)))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hinv, one_div, inv_pow]
  have hpos : 0 < Real.exp (2 * (k : ℝ)) := Real.exp_pos _
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hpos]
  have hmul : 2 * ((2 : ℝ) ^ k)⁻¹ * Real.exp (2 * (k : ℝ)) ≥ ((k : ℝ) + 1) ^ 2 := by
    have h' := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ 2 * ((2 : ℝ) ^ k)⁻¹)
    have hsimp : 2 * ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k * (((k : ℝ) + 1) ^ 2 / 2)) = ((k : ℝ) + 1) ^ 2 := by
      field_simp [h2pos.ne']
    linarith
  linarith

/-- Sharp L2 energy of the exponentially weighted Mangoldt sum: `‖F‖_2^2 ≤ 400 * N * log(3N)`. -/
lemma mangoldt_series_energy_sharp {N : ℝ} (hN : 3 ≤ N) :
    ∫ t : AddCircle (1 : ℝ), ‖positiveFrequencySeries (mangoldtWeight N) t‖ ^ 2 ∂haarAddCircle ≤
      400 * N * Real.log (3 * N) := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  rw [series_energy (mangoldtWeight_summable hN1)]
  have hterm_eq (n : ℕ) : ‖mangoldtWeight N n‖ ^ 2 = (vonMangoldt n) ^ 2 * Real.exp (-2 * (n : ℝ) / N) := by
    rw [damped_norm, mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  simp_rw [hterm_eq]
  have hsumm : Summable (fun n : ℕ => (vonMangoldt n) ^ 2 * Real.exp (-2 * (n : ℝ) / N)) := by
    have h1 : Summable (fun n : ℕ => ‖mangoldtWeight N n‖ ^ 2) := by
      have h0 := mangoldtWeight_summable hN1
      have hlim : Filter.Tendsto (fun n : ℕ => ‖mangoldtWeight N n‖) Filter.atTop (nhds 0) :=
        h0.tendsto_atTop_zero
      have hev : ∀ᶠ n in Filter.atTop, ‖mangoldtWeight N n‖ ≤ 1 :=
        hlim.eventually (ge_mem_nhds zero_lt_one)
      refine Summable.of_norm_bounded_eventually_nat h0 ?_
      filter_upwards [hev] with n hn
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
      exact mul_le_of_le_one_left (norm_nonneg _) hn
    simpa only [hterm_eq] using h1
  let M : ℕ := Nat.ceil N
  have hM_ge : N ≤ (M : ℝ) := Nat.le_ceil N
  have hM_pos : 0 < M := by
    have : (0 : ℝ) < M := lt_of_lt_of_le hN0 hM_ge
    exact_mod_cast this
  have hM_le : (M : ℝ) ≤ 2 * N := by
    have h1 : (M : ℝ) < N + 1 := Nat.ceil_lt_add_one hN0.le
    linarith
  have hlog3N_ge : 2 ≤ Real.log (3 * N) := by
    have h9 : (9 : ℝ) ≤ 3 * N := by linarith
    have he2 : Real.exp 2 ≤ 9 := by
      have h1 := Real.exp_one_lt_d9
      have h0 := Real.exp_pos 1
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have := Real.log_le_log (Real.exp_pos 2) (le_trans he2 h9)
    rwa [Real.log_exp] at this
  have hblock (k : ℕ) :
      ∑ n ∈ Finset.Ico (k * M) ((k + 1) * M),
        (vonMangoldt n) ^ 2 * Real.exp (-2 * (n : ℝ) / N) ≤
      12 * (M : ℝ) * Real.log (3 * N) * ((1 / 2 : ℝ) ^ k) := by
    have hlogM : Real.log (((k + 1) * M : ℕ) : ℝ) ≤ ((k : ℝ) + 1) * Real.log (3 * N) := by
      push_cast
      rw [Real.log_mul (by positivity) (by positivity)]
      have h1 : Real.log ((k : ℝ) + 1) ≤ (k : ℝ) := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)
        linarith
      have h2 : Real.log (M : ℝ) ≤ Real.log (3 * N) :=
        Real.log_le_log (by exact_mod_cast hM_pos) (by linarith)
      have h3 : (k : ℝ) ≤ (k : ℝ) * Real.log (3 * N) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      linarith
    have hpt (n : ℕ) (hn : n ∈ Finset.Ico (k * M) ((k + 1) * M)) :
        (vonMangoldt n) ^ 2 * Real.exp (-2 * (n : ℝ) / N) ≤
        vonMangoldt n * ((((k : ℝ) + 1) * Real.log (3 * N)) * Real.exp (-2 * (k : ℝ))) := by
      rw [Finset.mem_Ico] at hn
      have hΛ_le : vonMangoldt n ≤ ((k : ℝ) + 1) * Real.log (3 * N) := by
        have h1 : vonMangoldt n ≤ Real.log (n : ℝ) := vonMangoldt_le_log
        by_cases hn0 : n = 0
        · subst hn0; simp [ArithmeticFunction.map_zero]; positivity
        · have h2 : Real.log (n : ℝ) ≤ Real.log (((k + 1) * M : ℕ) : ℝ) :=
            Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) (by exact_mod_cast hn.2.le)
          linarith
      have hexp : Real.exp (-2 * (n : ℝ) / N) ≤ Real.exp (-2 * (k : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hn_ge : (k : ℝ) * N ≤ (n : ℝ) := by
          have h1 : ((k * M : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
          push_cast at h1
          have h2 : (k : ℝ) * N ≤ (k : ℝ) * (M : ℝ) :=
            mul_le_mul_of_nonneg_left hM_ge (Nat.cast_nonneg k)
          linarith
        rw [div_le_iff₀ hN0]
        linarith
      have hΛ0 : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
      have hmul := mul_le_mul hΛ_le hexp (Real.exp_pos _).le (by positivity)
      calc (vonMangoldt n) ^ 2 * Real.exp (-2 * (n : ℝ) / N)
          = vonMangoldt n * (vonMangoldt n * Real.exp (-2 * (n : ℝ) / N)) := by ring
        _ ≤ vonMangoldt n * ((((k : ℝ) + 1) * Real.log (3 * N)) * Real.exp (-2 * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hmul hΛ0
    have hpsi : ∑ n ∈ Finset.Ico (k * M) ((k + 1) * M), vonMangoldt n ≤
        6 * (((k + 1) * M : ℕ) : ℝ) := by
      have hsum_eq : ∑ n ∈ Finset.Ico (k * M) ((k + 1) * M), vonMangoldt n =
          ∑ n ∈ (Finset.Ico (k * M) ((k + 1) * M)).filter (fun n => 0 < n), vonMangoldt n := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
        rw [Finset.mem_filter] at hnot
        have hn0 : n = 0 := by
          by_contra hpos
          exact hnot ⟨hn, Nat.pos_of_ne_zero hpos⟩
        subst hn0; exact ArithmeticFunction.map_zero
      rw [hsum_eq]
      have hsub : (Finset.Ico (k * M) ((k + 1) * M)).filter (fun n => 0 < n) ⊆
          Finset.Ioc 0 ((k + 1) * M) := by
        intro n hn
        rw [Finset.mem_filter, Finset.mem_Ico] at hn
        exact Finset.mem_Ioc.mpr ⟨hn.2, hn.1.2.le⟩
      have h1 : ∑ n ∈ (Finset.Ico (k * M) ((k + 1) * M)).filter (fun n => 0 < n), vonMangoldt n ≤
          ∑ n ∈ Finset.Ioc 0 ((k + 1) * M), vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
      have h2 : ∑ n ∈ Finset.Ioc 0 ((k + 1) * M), vonMangoldt n =
          Chebyshev.psi (((k + 1) * M : ℕ) : ℝ) := by
        unfold Chebyshev.psi
        rw [Nat.floor_natCast]
      have h3 := Chebyshev.psi_le_const_mul_self (x := (((k + 1) * M : ℕ) : ℝ)) (by positivity)
      have hlog4 : Real.log 4 + 4 ≤ 6 := by
        have h4 : (4 : ℝ) ≤ Real.exp 2 := by
          have h1 := Real.add_one_le_exp (1 : ℝ)
          have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith
        have h := Real.log_le_log (by norm_num) h4
        rw [Real.log_exp] at h
        linarith
      have h4 : (Real.log 4 + 4) * (((k + 1) * M : ℕ) : ℝ) ≤ 6 * (((k + 1) * M : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hlog4 (by positivity)
      linarith
    have hexp_k := exp_two_mul_ge_pow_two_mul_sq k
    calc ∑ n ∈ Finset.Ico (k * M) ((k + 1) * M),
            (vonMangoldt n) ^ 2 * Real.exp (-2 * (n : ℝ) / N)
        ≤ ∑ n ∈ Finset.Ico (k * M) ((k + 1) * M),
            vonMangoldt n * ((((k : ℝ) + 1) * Real.log (3 * N)) * Real.exp (-2 * (k : ℝ))) :=
          Finset.sum_le_sum hpt
      _ = (∑ n ∈ Finset.Ico (k * M) ((k + 1) * M), vonMangoldt n) *
            ((((k : ℝ) + 1) * Real.log (3 * N)) * Real.exp (-2 * (k : ℝ))) := by
          rw [← Finset.sum_mul]
      _ ≤ (6 * (((k + 1) * M : ℕ) : ℝ)) *
            ((((k : ℝ) + 1) * Real.log (3 * N)) * Real.exp (-2 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_right hpsi (by positivity)
      _ = 6 * (M : ℝ) * Real.log (3 * N) * (((k : ℝ) + 1) ^ 2 * Real.exp (-2 * (k : ℝ))) := by
          push_cast; ring
      _ ≤ 6 * (M : ℝ) * Real.log (3 * N) * (2 * (1 / 2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hexp_k (by positivity)
      _ = 12 * (M : ℝ) * Real.log (3 * N) * ((1 / 2 : ℝ) ^ k) := by ring
  -- Bound every finite sum range K by grouping into K blocks of length M
  refine hsumm.tsum_le_of_sum_range_le (fun K => ?_)
  have hle_KM : ∑ n ∈ Finset.range K, (vonMangoldt n) ^ 2 * Real.exp (-2 * (n : ℝ) / N) ≤
      ∑ n ∈ Finset.range (K * M), (vonMangoldt n) ^ 2 * Real.exp (-2 * (n : ℝ) / N) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_mul_of_pos_right K hM_pos)) (fun _ _ _ => by positivity)
  have hpart : ∀ L : ℕ,
      ∑ n ∈ Finset.range (L * M), (vonMangoldt n) ^ 2 * Real.exp (-2 * (n : ℝ) / N) =
      ∑ k ∈ Finset.range L, ∑ n ∈ Finset.Ico (k * M) ((k + 1) * M),
        (vonMangoldt n) ^ 2 * Real.exp (-2 * (n : ℝ) / N) := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hdisj : Disjoint (Finset.range (L * M)) (Finset.Ico (L * M) ((L + 1) * M)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_range] at hx1
        rw [Finset.mem_Ico] at hx2
        omega
      have hunion : Finset.range (L * M) ∪ Finset.Ico (L * M) ((L + 1) * M) =
          Finset.range ((L + 1) * M) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        have hle : L * M ≤ (L + 1) * M := Nat.mul_le_mul_right M (Nat.le_succ L)
        omega
      rw [← Finset.sum_union hdisj, hunion]
  have hgeom : ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have h0 : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
    have hsimp : ((1 / 2 : ℝ) ^ K - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ K := by ring
    linarith
  calc ∑ n ∈ Finset.range K, (vonMangoldt n) ^ 2 * Real.exp (-2 * (n : ℝ) / N)
      ≤ ∑ k ∈ Finset.range K, ∑ n ∈ Finset.Ico (k * M) ((k + 1) * M),
          (vonMangoldt n) ^ 2 * Real.exp (-2 * (n : ℝ) / N) := by rw [← hpart K]; exact hle_KM
    _ ≤ ∑ k ∈ Finset.range K, (12 * (M : ℝ) * Real.log (3 * N) * ((1 / 2 : ℝ) ^ k)) :=
        Finset.sum_le_sum (fun k _ => hblock k)
    _ = 12 * (M : ℝ) * Real.log (3 * N) * (∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k) := by
        rw [← Finset.mul_sum]
    _ ≤ 12 * (M : ℝ) * Real.log (3 * N) * 2 :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ 400 * N * Real.log (3 * N) := by nlinarith

/-- Elementary bound `d / φ(d) ≤ 2 * √d` for all `d ≥ 1`. -/
private lemma totient_ratio_le_two_sqrt {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) / (d.totient : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
  have hd0 : d ≠ 0 := by omega
  have htot : (d.totient : ℝ) = (d : ℝ) * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hq := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors d)
    push_cast at hq
    exact hq
  have hratio : (d : ℝ) / (d.totient : ℝ) =
      ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
    have hinv : (∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹))⁻¹ =
        ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
    rw [htot, div_mul_eq_div_div, div_self hdR, one_div, hinv]
  rw [hratio]
  have hprod_le : ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≤
      2 * ∏ p ∈ d.primeFactors, Real.sqrt (p : ℝ) := by
    by_cases h2 : 2 ∈ d.primeFactors
    · rw [← Finset.mul_prod_erase _ _ h2, ← Finset.mul_prod_erase _ _ h2]
      have h2val : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) ≤ 2 * Real.sqrt ((2 : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
          have := Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)
          rwa [Real.sqrt_one] at this
        have h2 : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
        rw [h2]
        have h3 : ((2 : ℕ) : ℝ) = 2 := by norm_num
        rw [h3]
        linarith
      have hrest : ∏ p ∈ d.primeFactors.erase 2, ((p : ℝ) / ((p : ℝ) - 1)) ≤
          ∏ p ∈ d.primeFactors.erase 2, Real.sqrt (p : ℝ) := by
        refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
        · have hp2 : (2 : ℝ) ≤ p := by
            exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).two_le
          exact div_nonneg (by linarith) (by linarith)
        · have hne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
          have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).two_le
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
          have h1 : (p : ℝ) / ((p : ℝ) - 1) ≤ 3 / 2 := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]
            linarith
          have h2' : (3 / 2 : ℝ) ≤ Real.sqrt (p : ℝ) := by
            have hsq : (3 / 2 : ℝ) ^ 2 ≤ (p : ℝ) := by nlinarith
            calc (3 / 2 : ℝ) = Real.sqrt ((3 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
              _ ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt hsq
          linarith
      have hmul := mul_le_mul h2val hrest
        (Finset.prod_nonneg (fun p hp => by
          have hp2 : (2 : ℝ) ≤ p := by
            exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).two_le
          exact div_nonneg (by linarith) (by linarith)))
        (by positivity)
      linarith
    · have hrest : ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≤
          ∏ p ∈ d.primeFactors, Real.sqrt (p : ℝ) := by
        refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
        · have hp2 : (2 : ℝ) ≤ p := by
            exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          exact div_nonneg (by linarith) (by linarith)
        · have hne2 : p ≠ 2 := fun h => h2 (h ▸ hp)
          have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
          have h1 : (p : ℝ) / ((p : ℝ) - 1) ≤ 3 / 2 := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]
            linarith
          have h2' : (3 / 2 : ℝ) ≤ Real.sqrt (p : ℝ) := by
            have hsq : (3 / 2 : ℝ) ^ 2 ≤ (p : ℝ) := by nlinarith
            calc (3 / 2 : ℝ) = Real.sqrt ((3 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
              _ ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt hsq
          linarith
      have hnonneg : 0 ≤ ∏ p ∈ d.primeFactors, Real.sqrt (p : ℝ) :=
        Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _)
      linarith
  have hprod_sqrt : ∏ p ∈ d.primeFactors, Real.sqrt (p : ℝ) ≤ Real.sqrt (d : ℝ) := by
    have hsq : (∏ p ∈ d.primeFactors, Real.sqrt (p : ℝ)) ^ 2 ≤ (d : ℝ) := by
      rw [← Finset.prod_pow]
      have h1 : ∏ p ∈ d.primeFactors, (Real.sqrt (p : ℝ)) ^ 2 =
          ∏ p ∈ d.primeFactors, (p : ℝ) :=
        Finset.prod_congr rfl fun p _ => Real.sq_sqrt (Nat.cast_nonneg p)
      rw [h1]
      have h2 : (∏ p ∈ d.primeFactors, p) ≤ d :=
        Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd d)
      rw [← Nat.cast_prod]
      exact_mod_cast h2
    calc ∏ p ∈ d.primeFactors, Real.sqrt (p : ℝ)
        = Real.sqrt ((∏ p ∈ d.primeFactors, Real.sqrt (p : ℝ)) ^ 2) :=
          (Real.sqrt_sq (Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _))).symm
      _ ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt hsq
  linarith

/-- Sharp harmonic sum bound `∑ m ∈ Icc 1 Q, 1 / m ≤ 1 + Real.log Q`. -/
private lemma harmonic_sum_le {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ m ∈ Finset.Icc 1 Q, ((m : ℝ))⁻¹ ≤ 1 + Real.log (Q : ℝ) := by
  induction Q with
  | zero => omega
  | succ Q ih =>
    by_cases hQ0 : Q = 0
    · subst hQ0; simp
    · have hQ1 : 1 ≤ Q := Nat.pos_of_ne_zero hQ0
      have hsplit : Finset.Icc 1 (Q + 1) = insert (Q + 1) (Finset.Icc 1 Q) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : Q + 1 ∉ Finset.Icc 1 Q := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have hstep : ((Q + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((Q + 1 : ℕ) : ℝ) - Real.log (Q : ℝ) := by
        have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ1
        have hQ1pos : (0 : ℝ) < (Q + 1 : ℕ) := by positivity
        rw [← Real.log_div hQ1pos.ne' hQpos.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos hQpos hQ1pos)
        have h2 : Real.log ((Q : ℝ) / ((Q + 1 : ℕ) : ℝ)) = -Real.log (((Q + 1 : ℕ) : ℝ) / (Q : ℝ)) := by
          rw [← Real.log_inv, inv_div]
        rw [h2] at h1
        have h3 : 1 - (Q : ℝ) / ((Q + 1 : ℕ) : ℝ) = ((Q + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast; field_simp [hQ1pos.ne']; ring
        linarith
      linarith [ih hQ1]

/-- Sharp L2 energy of the major-arc model: `‖J‖_2^2 ≤ C_J * N * log(3N)`. -/
lemma arcModel_energy_sharp :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℝ), 3 ≤ N →
      ∫ x : AddCircle (1 : ℝ),
        ‖arcModel N (arcQ N) (arcQ N) (majorProfile N) x‖ ^ 2 ∂haarAddCircle ≤
        C * N * Real.log (3 * N) := by
  have hs32 : Summable (fun d : ℕ => (d : ℝ) ^ (-(3 / 2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  let S32 : ℝ := ∑' d : ℕ, (d : ℝ) ^ (-(3 / 2 : ℝ))
  have hS32_nonneg : 0 ≤ S32 := tsum_nonneg (fun d => Real.rpow_nonneg (Nat.cast_nonneg d) _)
  refine ⟨Real.pi * (4 * S32 + 4), by positivity, ?_⟩
  intro N hN
  have hN0 : 0 < N := by linarith
  have hQ0 : (0 : ℝ) ≤ (arcQ N : ℝ) := Nat.cast_nonneg _
  have hQ1 : 1 ≤ arcQ N := arcQ_ge_one hN
  have hsmall := two_mul_arcQ_sq_lt hN
  rw [arcModel_energy N (arcQ N) (arcQ N) (majorProfile N) (majorProfile_continuous hN0)
    hN0 hQ0 hsmall, sum_arcIndices]
  -- Bound inner sum over coprime a < q by π * N / φ(q)
  have hinner (q : ℕ) (hq : q ∈ Finset.Icc 1 (arcQ N)) :
      ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ∫ t in -(arcWidth N (arcQ N) q)..(arcWidth N (arcQ N) q), ‖majorProfile N q t‖ ^ 2 ≤
      Real.pi * N * ((q.totient : ℝ))⁻¹ := by
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hφ_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
    have hw0 : 0 ≤ arcWidth N (arcQ N) q := by unfold arcWidth; positivity
    have hcard : ((Finset.range q).filter (fun a => a.Coprime q)).card = q.totient := by
      rw [Nat.totient_eq_card_coprime]
      congr 1; ext a; simp [Nat.coprime_comm]
    calc ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
            ∫ t in -(arcWidth N (arcQ N) q)..(arcWidth N (arcQ N) q), ‖majorProfile N q t‖ ^ 2
        ≤ ∑ _a ∈ (Finset.range q).filter (fun a => a.Coprime q),
            (Real.pi * N / (q.totient : ℝ) ^ 2) :=
          Finset.sum_le_sum (fun _ _ => majorProfile_interval_energy hN0 hq1 hw0)
      _ = (q.totient : ℝ) * (Real.pi * N / (q.totient : ℝ) ^ 2) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ = Real.pi * N * ((q.totient : ℝ))⁻¹ := by field_simp [hφ_pos.ne']
  -- Bound ∑_{q=1}^Q 1/φ(q) via divisor expansion (1/φ(q) ≤ (1/q) * ∑_{d | q} 1/φ(d))
  have hinv_tot_le (q : ℕ) (hq : 1 ≤ q) :
      ((q.totient : ℝ))⁻¹ ≤ ((q : ℝ))⁻¹ * ∑ d ∈ q.divisors, ((d.totient : ℝ))⁻¹ := by
    have hq0 : q ≠ 0 := by omega
    have htot : (q.totient : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
      have hq' := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors q)
      push_cast at hq'
      exact hq'
    have hinv_eq : ((q.totient : ℝ))⁻¹ =
        ((q : ℝ))⁻¹ * ∏ p ∈ q.primeFactors, (1 + ((p : ℝ) - 1)⁻¹) := by
      rw [htot, mul_inv, ← Finset.prod_inv_distrib]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
      ring
    rw [hinv_eq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.prod_one_add]
    -- Map s ∈ q.primeFactors.powerset to d = ∏ p ∈ s, p ∈ q.divisors
    let f : Finset ℕ → ℕ := fun s => ∏ p ∈ s, p
    have hf_inj : ∀ s1 ∈ q.primeFactors.powerset, ∀ s2 ∈ q.primeFactors.powerset,
        f s1 = f s2 → s1 = s2 := by
      intro s1 hs1 s2 hs2 heq
      have hpf : ∀ s ∈ q.primeFactors.powerset, (f s).primeFactors = s := by
        intro s hs
        rw [Finset.mem_powerset] at hs
        have hprime : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hs hp)
        clear hs hs1 hs2 heq
        induction s using Finset.induction_on with
        | empty => simp [f]
        | @insert p s hp ih =>
          have hp_pr : p.Prime := hprime p (Finset.mem_insert_self p s)
          have hs_pr : ∀ r ∈ s, r.Prime := fun r hr => hprime r (Finset.mem_insert_of_mem hr)
          have hf_pos : f s ≠ 0 := by
            dsimp only [f]
            exact Finset.prod_ne_zero_iff.mpr (fun r hr => (hs_pr r hr).ne_zero)
          have hprod : f (insert p s) = p * f s := Finset.prod_insert hp
          rw [hprod, Nat.primeFactors_mul hp_pr.ne_zero hf_pos, hp_pr.primeFactors, ih hs_pr]
          ext x; simp [Finset.mem_insert]
      rw [← hpf s1 hs1, ← hpf s2 hs2, heq]
    have hf_val : ∀ s ∈ q.primeFactors.powerset,
        ∏ p ∈ s, ((p : ℝ) - 1)⁻¹ = ((f s).totient : ℝ)⁻¹ := by
      intro s hs
      rw [Finset.mem_powerset] at hs
      have hprime : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hs hp)
      have htot_fs : (f s).totient = ∏ p ∈ s, (p - 1) := by
        clear hs
        induction s using Finset.induction_on with
        | empty => simp [f]
        | @insert p s hp ih =>
          have hp_pr : p.Prime := hprime p (Finset.mem_insert_self p s)
          have hs_pr : ∀ r ∈ s, r.Prime := fun r hr => hprime r (Finset.mem_insert_of_mem hr)
          have hcop : p.Coprime (f s) := by
            rw [Nat.Prime.coprime_iff_not_dvd hp_pr]
            intro hdvd
            have hdvd_prod : ∀ (t : Finset ℕ), (∀ r ∈ t, r.Prime) → p ∣ ∏ r ∈ t, r → p ∈ t := by
              intro t
              induction t using Finset.induction_on with
              | empty => intro _ h; simp at h; exact absurd h hp_pr.ne_one
              | @insert r t hr iht =>
                intro ht h
                rw [Finset.prod_insert hr] at h
                rcases hp_pr.dvd_mul.mp h with h1 | h2
                · have hrp := ht r (Finset.mem_insert_self r t)
                  rw [(Nat.prime_dvd_prime_iff_eq hp_pr hrp).mp h1]
                  exact Finset.mem_insert_self r t
                · exact Finset.mem_insert_of_mem (iht (fun x hx => ht x (Finset.mem_insert_of_mem hx)) h2)
            exact hp (hdvd_prod s hs_pr hdvd)
          rw [show f (insert p s) = p * f s from Finset.prod_insert hp,
            Nat.totient_mul hcop, Nat.totient_prime hp_pr, Finset.prod_insert hp, ih hs_pr]
      rw [htot_fs, Nat.cast_prod, ← Finset.prod_inv_distrib]
      push_cast
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp1 : 1 ≤ p := (hprime p hp).one_le
      rw [Nat.cast_sub hp1, Nat.cast_one]
    have hf_mem : ∀ s ∈ q.primeFactors.powerset, f s ∈ q.divisors := by
      intro s hs
      rw [Finset.mem_powerset] at hs
      rw [Nat.mem_divisors]
      refine ⟨?_, hq0⟩
      have hdvd1 : ∏ p ∈ s, p ∣ ∏ p ∈ q.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hs
      exact dvd_trans hdvd1 (Nat.prod_primeFactors_dvd q)
    calc ∑ s ∈ q.primeFactors.powerset, ∏ p ∈ s, ((p : ℝ) - 1)⁻¹
        = ∑ s ∈ q.primeFactors.powerset, ((f s).totient : ℝ)⁻¹ :=
          Finset.sum_congr rfl hf_val
      _ = ∑ d ∈ q.primeFactors.powerset.image f, ((d.totient : ℝ))⁻¹ :=
          (Finset.sum_image (f := fun d : ℕ => ((d.totient : ℝ))⁻¹) hf_inj).symm
      _ ≤ ∑ d ∈ q.divisors, ((d.totient : ℝ))⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun d hd => by
              rw [Finset.mem_image] at hd
              obtain ⟨s, hs, rfl⟩ := hd
              exact hf_mem s hs)
            (fun _ _ _ => by positivity)
  -- Swap sum over q and d: ∑_{q=1}^Q (1/q) ∑_{d | q} 1/φ(d) ≤ (∑_{d=1}^Q 1/(d φ(d))) * (∑_{m=1}^Q 1/m)
  have hsum_tot : ∑ q ∈ Finset.Icc 1 (arcQ N), ((q.totient : ℝ))⁻¹ ≤
      (2 * S32) * (1 + Real.log (arcQ N : ℝ)) := by
    have hstep1 : ∑ q ∈ Finset.Icc 1 (arcQ N), ((q.totient : ℝ))⁻¹ ≤
        ∑ q ∈ Finset.Icc 1 (arcQ N), ∑ d ∈ q.divisors, ((q : ℝ))⁻¹ * ((d.totient : ℝ))⁻¹ := by
      refine Finset.sum_le_sum fun q hq => ?_
      rw [← Finset.mul_sum]
      exact hinv_tot_le q (Finset.mem_Icc.mp hq).1
    have hstep2 :
        ∑ q ∈ Finset.Icc 1 (arcQ N), ∑ d ∈ q.divisors, ((q : ℝ))⁻¹ * ((d.totient : ℝ))⁻¹ ≤
        ∑ d ∈ Finset.Icc 1 (arcQ N), ∑ m ∈ Finset.Icc 1 (arcQ N),
          (((d : ℝ) * (d.totient : ℝ))⁻¹ * ((m : ℝ))⁻¹) := by
      -- Rewrite both as sums over Sigma / pairs and inject (q, d) ↦ (d, q / d)
      rw [← Finset.sum_sigma (Finset.Icc 1 (arcQ N)) (fun q => q.divisors)
        (fun p => ((p.1 : ℝ))⁻¹ * ((p.2.totient : ℝ))⁻¹), ← Finset.sum_product']
      let g : (Σ _q : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 / p.2)
      have hg_inj : ∀ x ∈ (Finset.Icc 1 (arcQ N)).sigma Nat.divisors,
          ∀ y ∈ (Finset.Icc 1 (arcQ N)).sigma Nat.divisors, g x = g y → x = y := by
        intro ⟨q1, d1⟩ hx ⟨q2, d2⟩ hy heq
        rw [Finset.mem_sigma, Nat.mem_divisors] at hx hy
        dsimp only at hx hy
        dsimp only [g] at heq
        rw [Prod.mk.injEq] at heq
        have hd : d1 = d2 := heq.1
        subst hd
        have hq : q1 = q2 := by
          have h1 := Nat.mul_div_cancel' hx.2.1
          have h2 := Nat.mul_div_cancel' hy.2.1
          rw [← h1, ← h2, heq.2]
        subst hq; rfl
      have hg_mem : ∀ x ∈ (Finset.Icc 1 (arcQ N)).sigma Nat.divisors,
          g x ∈ Finset.Icc 1 (arcQ N) ×ˢ Finset.Icc 1 (arcQ N) := by
        intro ⟨q, d⟩ hx
        rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hx.2.1 hx.1.1
        have hd_le : d ≤ q := Nat.le_of_dvd hx.1.1 hx.2.1
        have hm_pos : 1 ≤ q / d := Nat.div_pos hd_le hd_pos
        have hm_le : q / d ≤ q := Nat.div_le_self q d
        exact ⟨⟨hd_pos, le_trans hd_le hx.1.2⟩, ⟨hm_pos, le_trans hm_le hx.1.2⟩⟩
      have hg_eq : ∀ x ∈ (Finset.Icc 1 (arcQ N)).sigma Nat.divisors,
          ((x.1 : ℝ))⁻¹ * ((x.2.totient : ℝ))⁻¹ =
          (((g x).1 : ℝ) * ((g x).1.totient : ℝ))⁻¹ * (((g x).2 : ℝ))⁻¹ := by
        intro ⟨q, d⟩ hx
        rw [Finset.mem_sigma, Nat.mem_divisors] at hx
        dsimp only [g]
        have hmul : d * (q / d) = q := Nat.mul_div_cancel' hx.2.1
        have hmulR : (q : ℝ) = (d : ℝ) * ((q / d : ℕ) : ℝ) := by exact_mod_cast hmul.symm
        rw [hmulR]
        ring
      calc ∑ x ∈ (Finset.Icc 1 (arcQ N)).sigma Nat.divisors, ((x.1 : ℝ))⁻¹ * ((x.2.totient : ℝ))⁻¹
          = ∑ x ∈ (Finset.Icc 1 (arcQ N)).sigma Nat.divisors,
              (((g x).1 : ℝ) * ((g x).1.totient : ℝ))⁻¹ * (((g x).2 : ℝ))⁻¹ :=
            Finset.sum_congr rfl hg_eq
        _ = ∑ y ∈ ((Finset.Icc 1 (arcQ N)).sigma Nat.divisors).image g,
              ((y.1 : ℝ) * (y.1.totient : ℝ))⁻¹ * ((y.2 : ℝ))⁻¹ :=
            (Finset.sum_image (f := fun y : ℕ × ℕ => ((y.1 : ℝ) * (y.1.totient : ℝ))⁻¹ * ((y.2 : ℝ))⁻¹) hg_inj).symm
        _ ≤ ∑ y ∈ Finset.Icc 1 (arcQ N) ×ˢ Finset.Icc 1 (arcQ N),
              ((y.1 : ℝ) * (y.1.totient : ℝ))⁻¹ * ((y.2 : ℝ))⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun y hy => by
                rw [Finset.mem_image] at hy
                obtain ⟨x, hx, rfl⟩ := hy
                exact hg_mem x hx)
              (fun _ _ _ => by positivity)
    have hfactor :
        ∑ d ∈ Finset.Icc 1 (arcQ N), ∑ m ∈ Finset.Icc 1 (arcQ N),
          (((d : ℝ) * (d.totient : ℝ))⁻¹ * ((m : ℝ))⁻¹) =
        (∑ d ∈ Finset.Icc 1 (arcQ N), ((d : ℝ) * (d.totient : ℝ))⁻¹) *
        (∑ m ∈ Finset.Icc 1 (arcQ N), ((m : ℝ))⁻¹) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
    have hd_sum : ∑ d ∈ Finset.Icc 1 (arcQ N), ((d : ℝ) * (d.totient : ℝ))⁻¹ ≤ 2 * S32 := by
      have hterm (d : ℕ) (hd : d ∈ Finset.Icc 1 (arcQ N)) :
          ((d : ℝ) * (d.totient : ℝ))⁻¹ ≤ 2 * (d : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
        have hφ_pos : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd1
        have hrat := totient_ratio_le_two_sqrt hd1
        have hpow : (d : ℝ) ^ (-(3 / 2 : ℝ)) = Real.sqrt (d : ℝ) / (d : ℝ) ^ 2 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_sub hd_pos]
          norm_num
        rw [hpow]
        calc ((d : ℝ) * (d.totient : ℝ))⁻¹ = ((d : ℝ) / (d.totient : ℝ)) / (d : ℝ) ^ 2 := by
              field_simp [hd_pos.ne', hφ_pos.ne']
          _ ≤ (2 * Real.sqrt (d : ℝ)) / (d : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right hrat (by positivity)
          _ = 2 * (Real.sqrt (d : ℝ) / (d : ℝ) ^ 2) := by ring
      calc ∑ d ∈ Finset.Icc 1 (arcQ N), ((d : ℝ) * (d.totient : ℝ))⁻¹
          ≤ ∑ d ∈ Finset.Icc 1 (arcQ N), (2 * (d : ℝ) ^ (-(3 / 2 : ℝ))) :=
            Finset.sum_le_sum hterm
        _ = 2 * ∑ d ∈ Finset.Icc 1 (arcQ N), (d : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [← Finset.mul_sum]
        _ ≤ 2 * S32 := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact hs32.sum_le_tsum (Finset.Icc 1 (arcQ N))
              (fun d _ => Real.rpow_nonneg (Nat.cast_nonneg d) _)
    have hharm := harmonic_sum_le hQ1
    have hmul := mul_le_mul hd_sum hharm
      (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
    linarith [hstep1, hstep2, hfactor, hmul]
  have hlogQ : 1 + Real.log (arcQ N : ℝ) ≤ 2 * Real.log (3 * N) := by
    have h1 : Real.log (arcQ N : ℝ) ≤ Real.log (3 * N) :=
      Real.log_le_log (by exact_mod_cast hQ1) (le_trans (arcQ_le_N hN) (by linarith))
    have h2 : 1 ≤ Real.log (3 * N) := by
      have h9 : Real.exp 1 ≤ 3 * N := by linarith [Real.exp_one_lt_d9]
      have := Real.log_le_log (Real.exp_pos 1) h9
      rwa [Real.log_exp] at this
    linarith
  calc ∑ q ∈ Finset.Icc 1 (arcQ N),
        ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          ∫ t in -(arcWidth N (arcQ N) q)..(arcWidth N (arcQ N) q), ‖majorProfile N q t‖ ^ 2
      ≤ ∑ q ∈ Finset.Icc 1 (arcQ N), (Real.pi * N * ((q.totient : ℝ))⁻¹) :=
        Finset.sum_le_sum hinner
    _ = Real.pi * N * ∑ q ∈ Finset.Icc 1 (arcQ N), ((q.totient : ℝ))⁻¹ := by
        rw [← Finset.mul_sum]
    _ ≤ Real.pi * N * ((2 * S32) * (1 + Real.log (arcQ N : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_tot (by positivity)
    _ ≤ Real.pi * N * ((2 * S32) * (2 * Real.log (3 * N))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hlogQ (by positivity)
    _ ≤ Real.pi * (4 * S32 + 4) * N * Real.log (3 * N) := by
        have hlog0 : 0 ≤ Real.log (3 * N) := Real.log_nonneg (by linarith)
        have hNN : 0 ≤ Real.pi * N * Real.log (3 * N) := by positivity
        nlinarith

/-- Parseval on `[0, 1 / k]` for a `1 / k`-periodic trigonometric polynomial `g(t) = ∑ n ∈ B, c n * e(-2π i (n - n0) t)`. -/
lemma trig_poly_parseval_period (B : Finset ℕ) (n0 k : ℕ) (hk : 1 ≤ k)
    (hge : ∀ n ∈ B, n0 ≤ n) (hdvd : ∀ n ∈ B, k ∣ (n - n0)) (c : ℕ → ℂ) :
    ∫ t in (0 : ℝ)..(1 / (k : ℝ)),
      ‖∑ n ∈ B, c n * Complex.exp (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ))‖ ^ 2 =
    ((k : ℝ))⁻¹ * ∑ n ∈ B, ‖c n‖ ^ 2 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  -- Prove complex identity and take real part
  have hterm_cont (n m : ℕ) : Continuous (fun t : ℝ =>
      (c n * starRingEnd ℂ (c m)) *
      Complex.exp (2 * Real.pi * Complex.I * ((((m - n0 : ℕ) : ℤ) - ((n - n0 : ℕ) : ℤ) : ℤ) : ℂ) * (t : ℂ))) := by
    refine continuous_const.mul (Complex.continuous_exp.comp ?_)
    exact continuous_const.mul Complex.continuous_ofReal
  have horth (n m : ℕ) (hn : n ∈ B) (hm : m ∈ B) :
      ∫ t in (0 : ℝ)..(1 / (k : ℝ)),
        Complex.exp (2 * Real.pi * Complex.I * ((((m - n0 : ℕ) : ℤ) - ((n - n0 : ℕ) : ℤ) : ℤ) : ℂ) * (t : ℂ)) =
      if n = m then ((1 / (k : ℝ) : ℝ) : ℂ) else 0 := by
    by_cases hnm : n = m
    · subst hnm
      simp [intervalIntegral.integral_const, smul_eq_mul]
    · rw [ite_eq_right hnm]
      set dZ : ℤ := ((m - n0 : ℕ) : ℤ) - ((n - n0 : ℕ) : ℤ)
      have hdZ_ne : dZ ≠ 0 := by
        intro h0
        have h1 : m - n0 = n - n0 := by omega
        have h2 := hge n hn
        have h3 := hge m hm
        exact hnm (by omega)
      obtain ⟨qn, hqn⟩ := hdvd n hn
      obtain ⟨qm, hqm⟩ := hdvd m hm
      have hdZ_div : dZ = ((qm : ℤ) - (qn : ℤ)) * (k : ℤ) := by
        dsimp only [dZ]
        rw [hqm, hqn]
        push_cast; ring
      set α : ℂ := 2 * Real.pi * Complex.I * (dZ : ℂ)
      have hα_ne : α ≠ 0 := by
        dsimp only [α]
        have h1 : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
        have h2 : (dZ : ℂ) ≠ 0 := by exact_mod_cast hdZ_ne
        exact mul_ne_zero (mul_ne_zero h1 Complex.I_ne_zero) h2
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / (k : ℝ)),
          HasDerivAt (fun x : ℝ => Complex.exp (α * (x : ℂ)) / α) (Complex.exp (α * (t : ℂ))) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ => α * (x : ℂ)) α t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α
        have h2 : HasDerivAt (fun x : ℝ => Complex.exp (α * (x : ℂ))) (Complex.exp (α * (t : ℂ)) * α) t :=
          h1.cexp
        have h3 := h2.div_const α
        simpa [mul_div_cancel_right₀ _ hα_ne] using h3
      have hcont : Continuous (fun t : ℝ => Complex.exp (α * (t : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable (μ := volume) 0 (1 / (k : ℝ)))
      change ∫ t in (0 : ℝ)..(1 / (k : ℝ)), Complex.exp (α * (t : ℂ)) = 0
      rw [hftc]
      have hexp1 : Complex.exp (α * ((1 / (k : ℝ) : ℝ) : ℂ)) = 1 := by
        have harg : α * ((1 / (k : ℝ) : ℝ) : ℂ) = (((qm : ℤ) - (qn : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          dsimp only [α]
          have hdZ_c : (dZ : ℂ) = (((qm : ℤ) - (qn : ℤ) : ℤ) : ℂ) * (k : ℂ) := by exact_mod_cast hdZ_div
          have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
          rw [hdZ_c]
          push_cast
          field_simp [hk_ne]
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      rw [hexp1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]
  have hnorm_expand (t : ℝ) :
      ((‖∑ n ∈ B, c n * Complex.exp (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ B, ∑ m ∈ B,
        (c n * starRingEnd ℂ (c m)) *
        Complex.exp (2 * Real.pi * Complex.I * ((((m - n0 : ℕ) : ℤ) - ((n - n0 : ℕ) : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (-2 * Real.pi * Complex.I * (((m - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ)) =
        2 * Real.pi * Complex.I * (((m - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ) := by
      simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj]
    calc c n * Complex.exp (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ)) *
          (starRingEnd ℂ (c m) * Complex.exp (2 * Real.pi * Complex.I * (((m - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ)))
        = (c n * starRingEnd ℂ (c m)) *
          (Complex.exp (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ)) *
           Complex.exp (2 * Real.pi * Complex.I * (((m - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ))) := by ring
      _ = (c n * starRingEnd ℂ (c m)) *
          Complex.exp (2 * Real.pi * Complex.I * ((((m - n0 : ℕ) : ℤ) - ((n - n0 : ℕ) : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
          rw [← Complex.exp_add]
          congr 2
          push_cast; ring
  have hC_int :
      ((∫ t in (0 : ℝ)..(1 / (k : ℝ)),
        ‖∑ n ∈ B, c n * Complex.exp (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ((((k : ℝ))⁻¹ * ∑ n ∈ B, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hnorm_expand]
    have hsum_int : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℂ),
        (∀ i ∈ s, Continuous (f i)) →
        ∫ t in (0 : ℝ)..(1 / (k : ℝ)), (∑ i ∈ s, f i t) =
        ∑ i ∈ s, ∫ t in (0 : ℝ)..(1 / (k : ℝ)), f i t := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        simp_rw [Finset.sum_insert hi]
        have h1 := (hf i (Finset.mem_insert_self i s)).intervalIntegrable (μ := volume) 0 (1 / (k : ℝ))
        have h2 : IntervalIntegrable (fun t => ∑ j ∈ s, f j t) volume 0 (1 / (k : ℝ)) := by
          have hgen_c : ∀ (u : Finset ℕ), (∀ j ∈ u, Continuous (f j)) →
              Continuous (fun t => ∑ j ∈ u, f j t) := by
            intro u
            induction u using Finset.induction_on with
            | empty => intro _; simp [continuous_const]
            | @insert a t ha iht =>
              intro hu
              simp_rw [Finset.sum_insert ha]
              exact (hu a (Finset.mem_insert_self a t)).add
                (iht (fun j hj => hu j (Finset.mem_insert_of_mem hj)))
          exact (hgen_c s (fun j hj => hf j (Finset.mem_insert_of_mem hj))).intervalIntegrable (μ := volume) 0 (1 / (k : ℝ))
        rw [intervalIntegral.integral_add h1 h2, ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]
    have hcont_inner (n : ℕ) : Continuous (fun t : ℝ => ∑ m ∈ B,
        (c n * starRingEnd ℂ (c m)) *
        Complex.exp (2 * Real.pi * Complex.I * ((((m - n0 : ℕ) : ℤ) - ((n - n0 : ℕ) : ℤ) : ℤ) : ℂ) * (t : ℂ))) := by
      have hgen_c : ∀ (u : Finset ℕ), Continuous (fun t : ℝ => ∑ m ∈ u,
          (c n * starRingEnd ℂ (c m)) *
          Complex.exp (2 * Real.pi * Complex.I * ((((m - n0 : ℕ) : ℤ) - ((n - n0 : ℕ) : ℤ) : ℤ) : ℂ) * (t : ℂ))) := by
        intro u
        induction u using Finset.induction_on with
        | empty => simp [continuous_const]
        | @insert a t ha iht =>
          simp_rw [Finset.sum_insert ha]
          exact (hterm_cont n a).add iht
      exact hgen_c B
    rw [hsum_int B _ (fun n _ => hcont_inner n)]
    have hinner_eq (n : ℕ) (hn : n ∈ B) :
        (∫ t in (0 : ℝ)..(1 / (k : ℝ)), ∑ m ∈ B,
          (c n * starRingEnd ℂ (c m)) *
          Complex.exp (2 * Real.pi * Complex.I * ((((m - n0 : ℕ) : ℤ) - ((n - n0 : ℕ) : ℤ) : ℤ) : ℂ) * (t : ℂ))) =
        ((1 / (k : ℝ) : ℝ) : ℂ) * ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
      rw [hsum_int B _ (fun m _ => hterm_cont n m)]
      have hterm_int (m : ℕ) (hm : m ∈ B) :
          (∫ t in (0 : ℝ)..(1 / (k : ℝ)),
            (c n * starRingEnd ℂ (c m)) *
            Complex.exp (2 * Real.pi * Complex.I * ((((m - n0 : ℕ) : ℤ) - ((n - n0 : ℕ) : ℤ) : ℤ) : ℂ) * (t : ℂ))) =
          if n = m then ((1 / (k : ℝ) : ℝ) : ℂ) * ((‖c n‖ ^ 2 : ℝ) : ℂ) else 0 := by
        rw [intervalIntegral.integral_const_mul, horth n m hn hm]
        split_ifs with hnm
        · subst hnm
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; ring
        · simp
      rw [Finset.sum_congr rfl hterm_int]
      simp [hn]
    rw [Finset.sum_congr rfl hinner_eq, ← Finset.mul_sum]
    push_cast
    simp_rw [← Complex.ofReal_pow]
    ring
  exact Complex.ofReal_injective hC_int

/-- Elementary Cauchy-Schwarz for nonnegative integrable functions on a measure space. -/
lemma integral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf2 : Integrable (fun x => (f x) ^ 2) μ) (hg2 : Integrable (fun x => (g x) ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ) := by
  set A := ∫ x, (f x) ^ 2 ∂μ
  set B := ∫ x, (g x) ^ 2 ∂μ
  set C := ∫ x, f x * g x ∂μ
  have hA : 0 ≤ A := MeasureTheory.integral_nonneg (fun x => sq_nonneg _)
  have hB : 0 ≤ B := MeasureTheory.integral_nonneg (fun x => sq_nonneg _)
  have hC : 0 ≤ C := MeasureTheory.integral_nonneg (fun x => mul_nonneg (hf0 x) (hg0 x))
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    have hpt : ∀ x, 0 ≤ t ^ 2 * (f x) ^ 2 - 2 * t * (f x * g x) + (g x) ^ 2 := fun x => by
      have : t ^ 2 * (f x) ^ 2 - 2 * t * (f x * g x) + (g x) ^ 2 = (t * f x - g x) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
    have hge : 0 ≤ ∫ x, (t ^ 2 * (f x) ^ 2 - 2 * t * (f x * g x) + (g x) ^ 2) ∂μ :=
      MeasureTheory.integral_nonneg (μ := μ) hpt
    have h1 := MeasureTheory.integral_add ((hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))) hg2
    have h2 := MeasureTheory.integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t))
    have h3 := MeasureTheory.integral_const_mul (μ := μ) (t ^ 2) (fun x => (f x) ^ 2)
    have h4 := MeasureTheory.integral_const_mul (μ := μ) (2 * t) (fun x => f x * g x)
    dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2
    linarith
  by_cases hA0 : A = 0
  · -- If A = 0, then -2 t C + B ≥ 0 for all t, so C = 0
    have hC0 : C = 0 := by
      by_contra hne
      have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hne)
      have h1 := hquad ((B + 1) / (2 * C))
      rw [hA0, mul_zero, zero_sub] at h1
      have h2 : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hCpos.ne']
      linarith
    rw [hC0, hA0]; norm_num
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have h1 := hquad (C / A)
    have h2 : (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A := by
      field_simp [hApos.ne']; ring
    rw [h2] at h1
    have h3 : C ^ 2 / A ≤ B := by linarith
    have := (div_le_iff₀ hApos).mp h3
    linarith

/-- Elementary Cauchy-Schwarz for continuous nonnegative functions on an interval `[a, b]`. -/
lemma intervalIntegral_mul_sq_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    (∫ x in a..b, f x * g x) ^ 2 ≤ (∫ x in a..b, (f x) ^ 2) * (∫ x in a..b, (g x) ^ 2) := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab]
  exact integral_mul_sq_le hf0 hg0
    ((hf.pow 2).integrableOn_Ioc) ((hg.pow 2).integrableOn_Ioc) ((hf.mul hg).integrableOn_Ioc)


/-- Pointwise upper bound on `‖circleDiscrepancy N x‖^2`. -/
lemma circleDiscrepancy_norm_sq_bounded {N : ℝ} (hN : 3 ≤ N) :
    ∃ MD : ℝ, ∀ x : AddCircle (1 : ℝ), ‖circleDiscrepancy N x‖ ^ 2 ≤ MD := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  let MF : ℝ := ∑' n : ℕ, ‖mangoldtWeight N n‖
  refine ⟨(MF + N) ^ 2, fun x => ?_⟩
  have hF : ‖positiveFrequencySeries (mangoldtWeight N) x‖ ≤ MF := by
    unfold positiveFrequencySeries
    have hs : Summable (fun n : ℕ => ‖mangoldtWeight N n * fourier (n : ℤ) x‖) := by
      simpa [norm_mul] using mangoldtWeight_summable hN1
    refine (norm_tsum_le_tsum_norm hs).trans ?_
    refine hs.tsum_le_tsum (fun n => by simp [norm_mul]) (mangoldtWeight_summable hN1)
  have hJ : ‖arcModel N (arcQ N) (arcQ N) (majorProfile N) x‖ ≤ N := by
    have hQ0 : (0 : ℝ) ≤ (arcQ N : ℝ) := Nat.cast_nonneg _
    have hsmall := two_mul_arcQ_sq_lt hN
    by_cases hmem : ∃ i ∈ majorArcIndices (arcQ N), |arcCoordinate i x| ≤ arcWidth N (arcQ N) i.1
    · obtain ⟨i, hi, hm⟩ := hmem
      rw [arcModel_eq_of_mem (majorProfile N) hN0 hQ0 hsmall x hi hm]
      unfold majorProfile
      rw [norm_div, norm_div]
      have hμ := norm_moebius_le i.1
      have hi1 : 1 ≤ i.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hi).1).1).1
      have hφ : (1 : ℝ) ≤ (i.1.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hi1
      have hφn : ‖(i.1.totient : ℂ)‖ = (i.1.totient : ℝ) := by simp
      have hden : N⁻¹ ≤ ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (arcCoordinate i x : ℂ) * Complex.I‖ := by
        have hre : (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (arcCoordinate i x : ℂ) * Complex.I).re = N⁻¹ := by
          simp [Complex.mul_re]
        calc N⁻¹ = |(((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (arcCoordinate i x : ℂ) * Complex.I).re| := by
              rw [hre, abs_of_pos (inv_pos.mpr hN0)]
          _ ≤ _ := Complex.abs_re_le_norm _
      rw [hφn]
      calc ‖((moebius i.1 : ℤ) : ℂ)‖ / (i.1.totient : ℝ) /
            ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (arcCoordinate i x : ℂ) * Complex.I‖
          ≤ 1 / N⁻¹ := div_le_div₀ zero_le_one ((div_le_one (by linarith)).mpr (by linarith))
            (inv_pos.mpr hN0) hden
        _ = N := by simp
    · push Not at hmem
      rw [arcModel_eq_zero_of_not_mem (majorProfile N) x hmem, norm_zero]
      linarith
  have hsub : ‖circleDiscrepancy N x‖ ≤ MF + N := (norm_sub_le _ _).trans (by linarith)
  exact pow_le_pow_left₀ (norm_nonneg _) hsub 2


set_option maxHeartbeats 800000 in
/-- General Sobolev + grid L2 bound for any bounded measurable `D : AddCircle 1 → ℂ`. -/
lemma sobolev_grid_energy_bound_general
    {D : AddCircle (1 : ℝ) → ℂ} {h_grid M_grid MD : ℝ} {B' : Finset ℕ} {n0 n1 k_step m' : ℕ}
    (hk_step_pos : 1 ≤ k_step) (hm'_ge2 : 2 ≤ m')
    (hh_def : h_grid = ((n1 - n0 : ℕ) : ℝ))
    (hh_eq : h_grid = ((m' - 1 : ℕ) : ℝ) * (k_step : ℝ))
    (hk_le_h : (k_step : ℝ) ≤ h_grid) (hM_nn : 0 ≤ M_grid)
    (hge_n0 : ∀ n ∈ B', n0 ≤ n) (hle_n1 : ∀ n ∈ B', n ≤ n1) (hdvd_step : ∀ n ∈ B', k_step ∣ (n - n0))
    (hD_meas : Measurable (fun x : AddCircle (1 : ℝ) => ‖D x‖ ^ 2))
    (hMD : ∀ x : AddCircle (1 : ℝ), ‖D x‖ ^ 2 ≤ MD)
    (hgrid : ∀ β : ℝ, ∑ j ∈ Finset.range k_step,
      ∫ t in -(1 / h_grid)..(1 / h_grid),
        ‖D ((β + (j : ℝ) / (k_step : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 ≤ M_grid) :
    ∫ x : AddCircle (1 : ℝ),
      ‖D x‖ ^ 2 * ‖∑ n ∈ B', fourier (-(n : ℤ)) x‖ ^ 2 ∂haarAddCircle ≤
      14 * M_grid * (m' : ℝ) * (B'.card : ℝ) := by
  have hh_pos : 0 < h_grid := lt_of_lt_of_le (by exact_mod_cast hk_step_pos) hk_le_h
  let TB : AddCircle (1 : ℝ) → ℂ := fun x => ∑ n ∈ B', fourier (-(n : ℤ)) x
  change ∫ x : AddCircle (1 : ℝ), ‖D x‖ ^ 2 * ‖TB x‖ ^ 2 ∂haarAddCircle ≤
    14 * M_grid * (m' : ℝ) * (B'.card : ℝ)
  let g : ℝ → ℂ := fun t =>
    ∑ n ∈ B', Complex.exp (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ))
  let g' : ℝ → ℂ := fun t =>
    ∑ n ∈ B', (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ)) *
      Complex.exp (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ))
  have hg_norm (t : ℝ) : ‖g t‖ = ‖TB (t : AddCircle (1 : ℝ))‖ := by
    have hfac : TB (t : AddCircle (1 : ℝ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (n0 : ℂ) * (t : ℂ)) * g t := by
      dsimp only [TB, g]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [fourier_coe_apply, ← Complex.exp_add]
      congr 1
      have hge := hge_n0 n hn
      have hsub : (((n - n0 : ℕ) : ℝ) : ℂ) = (n : ℂ) - (n0 : ℂ) := by
        rw [Nat.cast_sub hge]; push_cast; rfl
      rw [hsub]
      push_cast; ring
    rw [hfac, norm_mul]
    have hexp1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (n0 : ℂ) * (t : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (-2 * Real.pi * Complex.I * (n0 : ℂ) * (t : ℂ)).re = 0 := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre, Real.exp_zero]
    rw [hexp1, one_mul]
  have hg_per (t : ℝ) (j : ℕ) : g (t + (j : ℝ) / (k_step : ℝ)) = g t := by
    dsimp only [g]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨qn, hqn⟩ := hdvd_step n hn
    have harg : -2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ) * ((t + (j : ℝ) / (k_step : ℝ) : ℝ) : ℂ) =
        -2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ) +
        ((-(qn * j : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hk_ne : (k_step : ℂ) ≠ 0 := by exact_mod_cast (by omega : k_step ≠ 0)
      have hqnC : (((n - n0 : ℕ) : ℝ) : ℂ) = (k_step : ℂ) * (qn : ℂ) := by exact_mod_cast hqn
      rw [hqnC]
      push_cast
      field_simp [hk_ne]
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hg_deriv (t : ℝ) : HasDerivAt g (g' t) t := by
    dsimp only [g, g']
    have hgen_d : ∀ (u : Finset ℕ),
        HasDerivAt (fun x : ℝ => ∑ n ∈ u,
          Complex.exp (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ) * (x : ℂ)))
          (∑ n ∈ u, (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ))) t := by
      intro u
      induction u using Finset.induction_on with
      | empty => simpa using hasDerivAt_const t (0 : ℂ)
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have h1 : HasDerivAt (fun x : ℝ =>
            (-2 * Real.pi * Complex.I * (((a - n0 : ℕ) : ℝ) : ℂ)) * (x : ℂ))
            (-2 * Real.pi * Complex.I * (((a - n0 : ℕ) : ℝ) : ℂ)) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
            (-2 * Real.pi * Complex.I * (((a - n0 : ℕ) : ℝ) : ℂ))
        have h2 := h1.cexp
        have h3 : Complex.exp (-2 * Real.pi * Complex.I * (((a - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ)) *
            (-2 * Real.pi * Complex.I * (((a - n0 : ℕ) : ℝ) : ℂ)) =
            (-2 * Real.pi * Complex.I * (((a - n0 : ℕ) : ℝ) : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (((a - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ)) := by ring
        rw [h3] at h2
        exact h2.add ih
    exact hgen_d B'
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr (fun t => (hg_deriv t).continuousAt)
  have hg'_cont : Continuous g' := by
    dsimp only [g']
    have hgen_c : ∀ (u : Finset ℕ), Continuous (fun t : ℝ => ∑ n ∈ u,
        (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ))) := by
      intro u
      induction u using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).add ih
    exact hgen_c B'
  have hg_pars : ∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g t‖ ^ 2 = (B'.card : ℝ) / (k_step : ℝ) := by
    have hp := trig_poly_parseval_period B' n0 k_step hk_step_pos
      (fun n hn => hge_n0 n hn)
      (fun n hn => hdvd_step n hn) (fun _ => 1)
    simpa [g, div_eq_inv_mul] using hp
  have hg'_pars : ∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g' t‖ ^ 2 ≤
      (2 * Real.pi * h_grid) ^ 2 * ((B'.card : ℝ) / (k_step : ℝ)) := by
    have hp := trig_poly_parseval_period B' n0 k_step hk_step_pos
      (fun n hn => hge_n0 n hn)
      (fun n hn => hdvd_step n hn)
      (fun n => -2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ))
    rw [show (∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g' t‖ ^ 2) =
        ((k_step : ℝ))⁻¹ * ∑ n ∈ B', ‖-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ)‖ ^ 2 from hp]
    have hterm_le (n : ℕ) (hn : n ∈ B') :
        ‖-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ)‖ ^ 2 ≤ (2 * Real.pi * h_grid) ^ 2 := by
      have hle : ((n - n0 : ℕ) : ℝ) ≤ h_grid := by
        rw [hh_def]
        have h1 := hle_n1 n hn
        exact_mod_cast Nat.sub_le_sub_right h1 n0
      have hnorm : ‖-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ)‖ =
          2 * Real.pi * ((n - n0 : ℕ) : ℝ) := by
        rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
          Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos, abs_of_nonneg (Nat.cast_nonneg _)]
      rw [hnorm]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith [Real.pi_pos]) 2
    calc ((k_step : ℝ))⁻¹ * ∑ n ∈ B', ‖-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ)‖ ^ 2
        ≤ ((k_step : ℝ))⁻¹ * ∑ _n ∈ B', (2 * Real.pi * h_grid) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
      _ = (2 * Real.pi * h_grid) ^ 2 * ((B'.card : ℝ) / (k_step : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  let S : ℕ → ℝ := fun i =>
    h_grid * (∫ t in ((i : ℝ) / h_grid)..(((i + 1 : ℕ) : ℝ) / h_grid), ‖g t‖ ^ 2) +
    2 * (∫ t in ((i : ℝ) / h_grid)..(((i + 1 : ℕ) : ℝ) / h_grid), ‖g' t‖ * ‖g t‖)
  have hS_bd (i : ℕ) (t : ℝ) (ht : t ∈ Set.Icc ((i : ℝ) / h_grid) (((i + 1 : ℕ) : ℝ) / h_grid)) :
      ‖g t‖ ^ 2 ≤ S i := by
    have hab : (i : ℝ) / h_grid < ((i + 1 : ℕ) : ℝ) / h_grid := by
      apply div_lt_div_of_pos_right _ hh_pos
      push_cast; linarith
    have hlen : (((i + 1 : ℕ) : ℝ) / h_grid - (i : ℝ) / h_grid)⁻¹ = h_grid := by
      push_cast; field_simp [hh_pos.ne']; ring
    have hsob := sobolev_sup_sq_le hab (fun x _ => hg_deriv x) hg'_cont.continuousOn t ht
    rwa [hlen] at hsob
  have hS_sum : ∑ i ∈ Finset.range (m' - 1), S i ≤ 14 * (m' : ℝ) * (B'.card : ℝ) := by
    have hlen_end : (((m' - 1 : ℕ) : ℝ) / h_grid) = 1 / (k_step : ℝ) := by
      rw [hh_eq]
      have hm1_ne : ((m' - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m' - 1 ≠ 0)
      have hk_ne : (k_step : ℝ) ≠ 0 := by exact_mod_cast (by omega : k_step ≠ 0)
      field_simp [hm1_ne, hk_ne]
    have hcg2 : Continuous (fun t : ℝ => ‖g t‖ ^ 2) := (hg_cont.norm).pow 2
    have hcg'g : Continuous (fun t : ℝ => ‖g' t‖ * ‖g t‖) := hg'_cont.norm.mul hg_cont.norm
    have hsum1 : ∑ i ∈ Finset.range (m' - 1),
        ∫ t in ((i : ℝ) / h_grid)..(((i + 1 : ℕ) : ℝ) / h_grid), ‖g t‖ ^ 2 =
        ∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g t‖ ^ 2 := by
      rw [intervalIntegral.sum_integral_adjacent_intervals
        (a := fun i : ℕ => (i : ℝ) / h_grid)
        (fun i _ => hcg2.intervalIntegrable (μ := volume) _ _)]
      rw [Nat.cast_zero, zero_div, hlen_end]
    have hsum2 : ∑ i ∈ Finset.range (m' - 1),
        ∫ t in ((i : ℝ) / h_grid)..(((i + 1 : ℕ) : ℝ) / h_grid), ‖g' t‖ * ‖g t‖ =
        ∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g' t‖ * ‖g t‖ := by
      rw [intervalIntegral.sum_integral_adjacent_intervals
        (a := fun i : ℕ => (i : ℝ) / h_grid)
        (fun i _ => hcg'g.intervalIntegrable (μ := volume) _ _)]
      rw [Nat.cast_zero, zero_div, hlen_end]
    have hCS_g : ∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g' t‖ * ‖g t‖ ≤
        2 * Real.pi * h_grid * ((B'.card : ℝ) / (k_step : ℝ)) := by
      have hsq := intervalIntegral_mul_sq_le (by positivity : (0 : ℝ) ≤ 1 / (k_step : ℝ))
        hg'_cont.norm hg_cont.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g' t‖ * ‖g t‖ :=
        intervalIntegral.integral_nonneg (by positivity) (fun _ _ => by positivity)
      have hprod_le :
          (∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g' t‖ ^ 2) *
          (∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g t‖ ^ 2) ≤
          (2 * Real.pi * h_grid * ((B'.card : ℝ) / (k_step : ℝ))) ^ 2 := by
        rw [hg_pars]
        have h1 := mul_le_mul_of_nonneg_right hg'_pars (by positivity : 0 ≤ (B'.card : ℝ) / (k_step : ℝ))
        linarith [show (2 * Real.pi * h_grid) ^ 2 * ((B'.card : ℝ) / (k_step : ℝ)) * ((B'.card : ℝ) / (k_step : ℝ)) =
          (2 * Real.pi * h_grid * ((B'.card : ℝ) / (k_step : ℝ))) ^ 2 by ring]
      have hsq2 : (∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g' t‖ * ‖g t‖) ^ 2 ≤
          (2 * Real.pi * h_grid * ((B'.card : ℝ) / (k_step : ℝ))) ^ 2 := le_trans hsq hprod_le
      nlinarith only [hsq2, hnn, show 0 ≤ 2 * Real.pi * h_grid * ((B'.card : ℝ) / (k_step : ℝ)) by positivity]
    have hsum_eq : ∑ i ∈ Finset.range (m' - 1), S i =
        h_grid * (∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g t‖ ^ 2) +
        2 * (∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g' t‖ * ‖g t‖) := by
      dsimp only [S]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum1, hsum2]
    rw [hsum_eq, hg_pars]
    have hhk : h_grid * ((B'.card : ℝ) / (k_step : ℝ)) = ((m' - 1 : ℕ) : ℝ) * (B'.card : ℝ) := by
      rw [hh_eq]
      have hk_ne : (k_step : ℝ) ≠ 0 := by exact_mod_cast (by omega : k_step ≠ 0)
      field_simp [hk_ne]
    have hm1_le : ((m' - 1 : ℕ) : ℝ) ≤ (m' : ℝ) := by exact_mod_cast Nat.sub_le m' 1
    have hpi : Real.pi < 3.2 := Real.pi_lt_d2.trans (by norm_num)
    have h1 : h_grid * ((B'.card : ℝ) / (k_step : ℝ)) + 2 * (2 * Real.pi * h_grid * ((B'.card : ℝ) / (k_step : ℝ))) =
        (1 + 4 * Real.pi) * (((m' - 1 : ℕ) : ℝ) * (B'.card : ℝ)) := by
      rw [← hhk]; ring
    have hnn_mB : 0 ≤ ((m' - 1 : ℕ) : ℝ) * (B'.card : ℝ) := by positivity
    have h2 : (1 + 4 * Real.pi) * (((m' - 1 : ℕ) : ℝ) * (B'.card : ℝ)) ≤
        14 * ((m' : ℝ) * (B'.card : ℝ)) := by
      have h14 : 1 + 4 * Real.pi ≤ 14 := by linarith
      have h3 : ((m' - 1 : ℕ) : ℝ) * (B'.card : ℝ) ≤ (m' : ℝ) * (B'.card : ℝ) :=
        mul_le_mul_of_nonneg_right hm1_le (Nat.cast_nonneg _)
      nlinarith only [h14, h3, hnn_mB]
    linarith only [hCS_g, h1, h2]
  have hD_ii (a b : ℝ) :
      IntervalIntegrable (fun t : ℝ => ‖D (t : AddCircle (1 : ℝ))‖ ^ 2) volume a b := by
    have hm : Measurable (fun t : ℝ => ‖D (t : AddCircle (1 : ℝ))‖ ^ 2) :=
      hD_meas.comp (QuotientAddGroup.continuous_mk).measurable
    refine (intervalIntegrable_const (c := MD) (μ := volume) (a := a) (b := b)).mono_fun'
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hMD _
  have hDTB_ii (a b : ℝ) :
      IntervalIntegrable (fun t : ℝ =>
        ‖D (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2) volume a b := by
    have hm : Measurable (fun t : ℝ =>
        ‖D (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2) :=
      (hD_meas.comp (QuotientAddGroup.continuous_mk).measurable).mul ((hg_cont.norm).pow 2).measurable
    have hg_bd : ∀ t : ℝ, ‖g t‖ ^ 2 ≤ (B'.card : ℝ) ^ 2 := fun t => by
      rw [hg_norm]
      have h1 : ‖TB (t : AddCircle (1 : ℝ))‖ ≤ (B'.card : ℝ) := by
        dsimp only [TB]
        calc ‖∑ n ∈ B', fourier (-(n : ℤ)) (t : AddCircle (1 : ℝ))‖
            ≤ ∑ n ∈ B', ‖fourier (-(n : ℤ)) (t : AddCircle (1 : ℝ))‖ := norm_sum_le _ _
          _ = (B'.card : ℝ) := by simp
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine (intervalIntegrable_const (c := MD * (B'.card : ℝ) ^ 2) (μ := volume) (a := a) (b := b)).mono_fun'
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul (hMD _) (hg_bd t) (sq_nonneg _) (le_trans (sq_nonneg _) (hMD (t : AddCircle (1 : ℝ))))
  have hcircle_to_grid :
      ∫ x : AddCircle (1 : ℝ), ‖D x‖ ^ 2 * ‖TB x‖ ^ 2 ∂haarAddCircle =
      ∑ i ∈ Finset.range (m' - 1), ∑ j ∈ Finset.range k_step,
        ∫ t in ((j : ℝ) / (k_step : ℝ) + (i : ℝ) / h_grid)..((j : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h_grid),
          ‖D (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 := by
    haveI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    have hvol : (volume : Measure (AddCircle (1 : ℝ))) = haarAddCircle := by
      simp [AddCircle.volume_eq_smul_haarAddCircle]
    rw [← hvol, ← AddCircle.integral_preimage (T := (1 : ℝ)) (t := (0 : ℝ)), zero_add,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hcongr : ∫ t in (0 : ℝ)..1,
        ‖D (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖TB (t : AddCircle (1 : ℝ))‖ ^ 2 =
        ∫ t in (0 : ℝ)..1,
        ‖D (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 := by
      refine intervalIntegral.integral_congr fun t _ => by rw [hg_norm]
    rw [hcongr]
    have houter : ∫ t in (0 : ℝ)..1,
        ‖D (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 =
        ∑ j ∈ Finset.range k_step,
          ∫ t in ((j : ℝ) / (k_step : ℝ))..(((j + 1 : ℕ) : ℝ) / (k_step : ℝ)),
            ‖D (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 := by
      rw [intervalIntegral.sum_integral_adjacent_intervals
        (a := fun j : ℕ => (j : ℝ) / (k_step : ℝ)) (fun j _ => hDTB_ii _ _)]
      have hk_ne : (k_step : ℝ) ≠ 0 := by exact_mod_cast (by omega : k_step ≠ 0)
      simp [div_self hk_ne]
    rw [houter, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (a := fun i : ℕ => (j : ℝ) / (k_step : ℝ) + (i : ℝ) / h_grid) (fun i _ => hDTB_ii _ _)]
    congr 1
    · simp
    · rw [hh_eq]
      have hm1_ne : ((m' - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m' - 1 ≠ 0)
      have hk_ne : (k_step : ℝ) ≠ 0 := by exact_mod_cast (by omega : k_step ≠ 0)
      push_cast
      field_simp [hm1_ne, hk_ne]
  rw [hcircle_to_grid]
  have hinner_i (i : ℕ) :
      ∑ j ∈ Finset.range k_step,
        ∫ t in ((j : ℝ) / (k_step : ℝ) + (i : ℝ) / h_grid)..((j : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h_grid),
          ‖D (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 ≤
      S i * M_grid := by
    have hterm_j (j : ℕ) :
        ∫ t in ((j : ℝ) / (k_step : ℝ) + (i : ℝ) / h_grid)..((j : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h_grid),
          ‖D (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 ≤
        S i * ∫ u in -(1 / h_grid)..(1 / h_grid),
          ‖D ((((i : ℝ) / h_grid) + (j : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 := by
      have hle_ab : (j : ℝ) / (k_step : ℝ) + (i : ℝ) / h_grid ≤
          (j : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h_grid := by
        have : (i : ℝ) / h_grid ≤ ((i + 1 : ℕ) : ℝ) / h_grid :=
          div_le_div_of_nonneg_right (by push_cast; linarith) hh_pos.le
        linarith
      have hmono :
          ∫ t in ((j : ℝ) / (k_step : ℝ) + (i : ℝ) / h_grid)..((j : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h_grid),
            ‖D (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 ≤
          ∫ t in ((j : ℝ) / (k_step : ℝ) + (i : ℝ) / h_grid)..((j : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h_grid),
            (S i * ‖D (t : AddCircle (1 : ℝ))‖ ^ 2) := by
        refine intervalIntegral.integral_mono_on hle_ab (hDTB_ii _ _) ((hD_ii _ _).const_mul (S i))
          (fun t ht => ?_)
        have ht_shift : t - (j : ℝ) / (k_step : ℝ) ∈ Set.Icc ((i : ℝ) / h_grid) (((i + 1 : ℕ) : ℝ) / h_grid) :=
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hg_eq : g t = g (t - (j : ℝ) / (k_step : ℝ)) := by
          have := hg_per (t - (j : ℝ) / (k_step : ℝ)) j
          simpa [sub_add_cancel] using this
        rw [hg_eq, mul_comm (S i)]
        exact mul_le_mul_of_nonneg_left (hS_bd i _ ht_shift) (sq_nonneg _)
      rw [intervalIntegral.integral_const_mul] at hmono
      have hshift :
          ∫ t in ((j : ℝ) / (k_step : ℝ) + (i : ℝ) / h_grid)..((j : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h_grid),
            ‖D (t : AddCircle (1 : ℝ))‖ ^ 2 =
          ∫ u in (0 : ℝ)..(1 / h_grid),
            ‖D ((((i : ℝ) / h_grid) + (j : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 := by
        rw [intervalIntegral.integral_comp_add_left
          (fun t : ℝ => ‖D (t : AddCircle (1 : ℝ))‖ ^ 2)
          ((i : ℝ) / h_grid + (j : ℝ) / (k_step : ℝ)) (a := 0) (b := 1 / h_grid)]
        congr 1
        · ring
        · push_cast; field_simp [hh_pos.ne']; ring
      have henlarge :
          ∫ u in (0 : ℝ)..(1 / h_grid),
            ‖D ((((i : ℝ) / h_grid) + (j : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 ≤
          ∫ u in -(1 / h_grid)..(1 / h_grid),
            ‖D ((((i : ℝ) / h_grid) + (j : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 := by
        have hii_u (a b : ℝ) : IntervalIntegrable (fun u : ℝ =>
            ‖D ((((i : ℝ) / h_grid) + (j : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2)
            volume a b := by
          simpa using (hD_ii (a + ((i : ℝ) / h_grid + (j : ℝ) / (k_step : ℝ)))
            (b + ((i : ℝ) / h_grid + (j : ℝ) / (k_step : ℝ)))).comp_add_left
            ((i : ℝ) / h_grid + (j : ℝ) / (k_step : ℝ))
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hii_u (-(1 / h_grid)) 0) (hii_u 0 (1 / h_grid))
        have hneg0 : 0 ≤ ∫ u in -(1 / h_grid)..(0 : ℝ),
            ‖D ((((i : ℝ) / h_grid) + (j : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 :=
          intervalIntegral.integral_nonneg (by linarith [show (0 : ℝ) < 1 / h_grid by positivity])
            (fun _ _ => sq_nonneg _)
        linarith
      have hS0 : 0 ≤ S i := le_trans (sq_nonneg _) (hS_bd i ((i : ℝ) / h_grid) ⟨le_rfl,
        div_le_div_of_nonneg_right (by push_cast; linarith) hh_pos.le⟩)
      have hmul := mul_le_mul_of_nonneg_left henlarge hS0
      rw [hshift] at hmono
      exact le_trans hmono hmul
    have hS0 : 0 ≤ S i := le_trans (sq_nonneg _) (hS_bd i ((i : ℝ) / h_grid) ⟨le_rfl,
      div_le_div_of_nonneg_right (by push_cast; linarith) hh_pos.le⟩)
    calc ∑ j ∈ Finset.range k_step,
          ∫ t in ((j : ℝ) / (k_step : ℝ) + (i : ℝ) / h_grid)..((j : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h_grid),
            ‖D (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2
        ≤ ∑ j ∈ Finset.range k_step,
            (S i * ∫ u in -(1 / h_grid)..(1 / h_grid),
              ‖D ((((i : ℝ) / h_grid) + (j : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) :=
          Finset.sum_le_sum (fun j _ => hterm_j j)
      _ = S i * ∑ j ∈ Finset.range k_step,
            ∫ u in -(1 / h_grid)..(1 / h_grid),
              ‖D ((((i : ℝ) / h_grid) + (j : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ S i * M_grid := mul_le_mul_of_nonneg_left (hgrid ((i : ℝ) / h_grid)) hS0
  calc ∑ i ∈ Finset.range (m' - 1), ∑ j ∈ Finset.range k_step,
        ∫ t in ((j : ℝ) / (k_step : ℝ) + (i : ℝ) / h_grid)..((j : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h_grid),
          ‖D (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2
      ≤ ∑ i ∈ Finset.range (m' - 1), (S i * M_grid) :=
        Finset.sum_le_sum (fun i _ => hinner_i i)
    _ = (∑ i ∈ Finset.range (m' - 1), S i) * M_grid := by rw [← Finset.sum_mul]
    _ ≤ (14 * (m' : ℝ) * (B'.card : ℝ)) * M_grid :=
        mul_le_mul_of_nonneg_right hS_sum hM_nn
    _ = 14 * M_grid * (m' : ℝ) * (B'.card : ℝ) := by ring

/-- Pointwise Cauchy-Schwarz for convolution on `AddCircle 1`:
`‖∫ θ, D (x - θ) * K θ‖^2 ≤ (∫ θ, ‖K θ‖) * (∫ θ, ‖D (x - θ)‖^2 * ‖K θ‖)`. -/
lemma norm_conv_sq_le
    {D K : AddCircle (1 : ℝ) → ℂ} {MD MK : ℝ}
    (hD_meas : Measurable D) (hK_meas : Measurable K)
    (hMD : ∀ x, ‖D x‖ ≤ MD) (hMK : ∀ θ, ‖K θ‖ ≤ MK)
    (x : AddCircle (1 : ℝ)) :
    ‖∫ θ : AddCircle (1 : ℝ), D (x - θ) * K θ ∂haarAddCircle‖ ^ 2 ≤
      (∫ θ : AddCircle (1 : ℝ), ‖K θ‖ ∂haarAddCircle) *
      (∫ θ : AddCircle (1 : ℝ), ‖D (x - θ)‖ ^ 2 * ‖K θ‖ ∂haarAddCircle) := by
  have hMD0 : 0 ≤ MD := le_trans (norm_nonneg _) (hMD 0)
  have hMK0 : 0 ≤ MK := le_trans (norm_nonneg _) (hMK 0)
  have hnorm_le :
      ‖∫ θ : AddCircle (1 : ℝ), D (x - θ) * K θ ∂haarAddCircle‖ ≤
      ∫ θ : AddCircle (1 : ℝ), ‖D (x - θ)‖ * ‖K θ‖ ∂haarAddCircle := by
    calc ‖∫ θ : AddCircle (1 : ℝ), D (x - θ) * K θ ∂haarAddCircle‖
        ≤ ∫ θ : AddCircle (1 : ℝ), ‖D (x - θ) * K θ‖ ∂haarAddCircle :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ θ : AddCircle (1 : ℝ), ‖D (x - θ)‖ * ‖K θ‖ ∂haarAddCircle := by
          simp_rw [norm_mul]
  have hsq1 :
      ‖∫ θ : AddCircle (1 : ℝ), D (x - θ) * K θ ∂haarAddCircle‖ ^ 2 ≤
      (∫ θ : AddCircle (1 : ℝ), ‖D (x - θ)‖ * ‖K θ‖ ∂haarAddCircle) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hf_meas : Measurable (fun θ : AddCircle (1 : ℝ) => Real.sqrt ‖K θ‖) :=
    hK_meas.norm.sqrt
  have hg_meas : Measurable (fun θ : AddCircle (1 : ℝ) => ‖D (x - θ)‖ * Real.sqrt ‖K θ‖) :=
    ((hD_meas.comp (measurable_const.sub measurable_id)).norm).mul hf_meas
  have hprod_eq : ∀ θ : AddCircle (1 : ℝ),
      Real.sqrt ‖K θ‖ * (‖D (x - θ)‖ * Real.sqrt ‖K θ‖) = ‖D (x - θ)‖ * ‖K θ‖ := fun θ => by
    have h1 : Real.sqrt ‖K θ‖ * Real.sqrt ‖K θ‖ = ‖K θ‖ := Real.mul_self_sqrt (norm_nonneg _)
    calc Real.sqrt ‖K θ‖ * (‖D (x - θ)‖ * Real.sqrt ‖K θ‖)
        = ‖D (x - θ)‖ * (Real.sqrt ‖K θ‖ * Real.sqrt ‖K θ‖) := by ring
      _ = ‖D (x - θ)‖ * ‖K θ‖ := by rw [h1]
  have hf2_eq : ∀ θ : AddCircle (1 : ℝ), (Real.sqrt ‖K θ‖) ^ 2 = ‖K θ‖ := fun θ =>
    Real.sq_sqrt (norm_nonneg _)
  have hg2_eq : ∀ θ : AddCircle (1 : ℝ),
      (‖D (x - θ)‖ * Real.sqrt ‖K θ‖) ^ 2 = ‖D (x - θ)‖ ^ 2 * ‖K θ‖ := fun θ => by
    rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
  have hf2_int : Integrable (fun θ : AddCircle (1 : ℝ) => (Real.sqrt ‖K θ‖) ^ 2) haarAddCircle := by
    simp_rw [hf2_eq]
    exact (integrable_const MK).mono' hK_meas.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ => by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hMK θ)
  have hg2_int : Integrable (fun θ : AddCircle (1 : ℝ) =>
      (‖D (x - θ)‖ * Real.sqrt ‖K θ‖) ^ 2) haarAddCircle := by
    simp_rw [hg2_eq]
    have hm : Measurable (fun θ : AddCircle (1 : ℝ) => ‖D (x - θ)‖ ^ 2 * ‖K θ‖) :=
      (((hD_meas.comp (measurable_const.sub measurable_id)).norm).pow_const 2).mul hK_meas.norm
    exact (integrable_const (MD ^ 2 * MK)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hMD _) 2) (hMK θ) (norm_nonneg _) (by positivity))
  have hfg_int : Integrable (fun θ : AddCircle (1 : ℝ) =>
      Real.sqrt ‖K θ‖ * (‖D (x - θ)‖ * Real.sqrt ‖K θ‖)) haarAddCircle := by
    simp_rw [hprod_eq]
    have hm : Measurable (fun θ : AddCircle (1 : ℝ) => ‖D (x - θ)‖ * ‖K θ‖) :=
      ((hD_meas.comp (measurable_const.sub measurable_id)).norm).mul hK_meas.norm
    exact (integrable_const (MD * MK)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul (hMD _) (hMK θ) (norm_nonneg _) hMD0)
  have hcs := integral_mul_sq_le (μ := haarAddCircle)
    (fun θ => Real.sqrt_nonneg _) (fun θ => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
    hf2_int hg2_int hfg_int
  simp_rw [hprod_eq, hf2_eq, hg2_eq] at hcs
  exact le_trans hsq1 hcs

/-- L2 norm bound for convolution on `AddCircle 1`:
`∫ x, ‖D * K‖^2 ≤ (∫ ‖K‖)^2 * ∫ x, ‖D x‖^2`. -/
lemma conv_l2_norm_sq_le
    {D K : AddCircle (1 : ℝ) → ℂ} {MD MK : ℝ}
    (hD_meas : Measurable D) (hK_meas : Measurable K)
    (hMD : ∀ x, ‖D x‖ ≤ MD) (hMK : ∀ θ, ‖K θ‖ ≤ MK) :
    ∫ x : AddCircle (1 : ℝ),
      ‖∫ θ : AddCircle (1 : ℝ), D (x - θ) * K θ ∂haarAddCircle‖ ^ 2 ∂haarAddCircle ≤
      (∫ θ : AddCircle (1 : ℝ), ‖K θ‖ ∂haarAddCircle) ^ 2 *
      (∫ x : AddCircle (1 : ℝ), ‖D x‖ ^ 2 ∂haarAddCircle) := by
  have hMD0 : 0 ≤ MD := le_trans (norm_nonneg _) (hMD 0)
  have hMK0 : 0 ≤ MK := le_trans (norm_nonneg _) (hMK 0)
  set L1 := ∫ θ : AddCircle (1 : ℝ), ‖K θ‖ ∂haarAddCircle
  have hL1_nn : 0 ≤ L1 := MeasureTheory.integral_nonneg (fun _ => norm_nonneg _)
  have hprod_meas : Measurable (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) =>
      ‖D (p.1 - p.2)‖ ^ 2 * ‖K p.2‖) :=
    (((hD_meas.comp (measurable_fst.sub measurable_snd)).norm).pow_const 2).mul
      (hK_meas.comp measurable_snd).norm
  have hprod_int : Integrable (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) =>
      ‖D (p.1 - p.2)‖ ^ 2 * ‖K p.2‖) (haarAddCircle.prod haarAddCircle) :=
    (integrable_const (MD ^ 2 * MK)).mono' hprod_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hMD _) 2) (hMK _) (norm_nonneg _) (by positivity))
  have hconv_meas : Measurable (fun x : AddCircle (1 : ℝ) =>
      ∫ θ : AddCircle (1 : ℝ), D (x - θ) * K θ ∂haarAddCircle) := by
    have hm : Measurable (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) => D (p.1 - p.2) * K p.2) :=
      (hD_meas.comp (measurable_fst.sub measurable_snd)).mul (hK_meas.comp measurable_snd)
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  have hconv_int : Integrable (fun x : AddCircle (1 : ℝ) =>
      ‖∫ θ : AddCircle (1 : ℝ), D (x - θ) * K θ ∂haarAddCircle‖ ^ 2) haarAddCircle := by
    refine (integrable_const ((MD * MK) ^ 2)).mono' ((hconv_meas.norm).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : ‖∫ θ : AddCircle (1 : ℝ), D (x - θ) * K θ ∂haarAddCircle‖ ≤ MD * MK := by
      calc ‖∫ θ : AddCircle (1 : ℝ), D (x - θ) * K θ ∂haarAddCircle‖
          ≤ ∫ θ : AddCircle (1 : ℝ), ‖D (x - θ) * K θ‖ ∂haarAddCircle :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ _θ : AddCircle (1 : ℝ), (MD * MK) ∂haarAddCircle := by
            refine MeasureTheory.integral_mono_of_nonneg
              (Filter.Eventually.of_forall fun _ => norm_nonneg _) (integrable_const _)
              (Filter.Eventually.of_forall fun θ => ?_)
            dsimp only
            rw [norm_mul]
            exact mul_le_mul (hMD _) (hMK _) (norm_nonneg _) hMD0
        _ = MD * MK := by simp
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hrhs_int : Integrable (fun x : AddCircle (1 : ℝ) =>
      L1 * ∫ θ : AddCircle (1 : ℝ), ‖D (x - θ)‖ ^ 2 * ‖K θ‖ ∂haarAddCircle) haarAddCircle :=
    hprod_int.integral_prod_left.const_mul L1
  have hmono := MeasureTheory.integral_mono hconv_int hrhs_int (fun x => norm_conv_sq_le hD_meas hK_meas hMD hMK x)
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_integral_swap hprod_int] at hmono
  have hinner (θ : AddCircle (1 : ℝ)) :
      ∫ x : AddCircle (1 : ℝ), ‖D (x - θ)‖ ^ 2 * ‖K θ‖ ∂haarAddCircle =
      (∫ x : AddCircle (1 : ℝ), ‖D x‖ ^ 2 ∂haarAddCircle) * ‖K θ‖ := by
    rw [MeasureTheory.integral_mul_const]
    congr 1
    simpa [sub_eq_add_neg] using
      MeasureTheory.integral_add_right_eq_self (μ := haarAddCircle)
        (fun x : AddCircle (1 : ℝ) => ‖D x‖ ^ 2) (-θ)
  simp_rw [hinner] at hmono
  rw [MeasureTheory.integral_const_mul] at hmono
  calc ∫ x : AddCircle (1 : ℝ),
        ‖∫ θ : AddCircle (1 : ℝ), D (x - θ) * K θ ∂haarAddCircle‖ ^ 2 ∂haarAddCircle
      ≤ L1 * ((∫ x : AddCircle (1 : ℝ), ‖D x‖ ^ 2 ∂haarAddCircle) * L1) := hmono
    _ = L1 ^ 2 * ∫ x : AddCircle (1 : ℝ), ‖D x‖ ^ 2 ∂haarAddCircle := by ring

/-- Weighted Sobolev grid bound for a convolved function `D * K` against `‖T_{B'}‖^2`. -/
lemma sobolev_grid_conv_bound
    {D K : AddCircle (1 : ℝ) → ℂ} {h_grid M_grid MD MK : ℝ} {B' : Finset ℕ} {n0 n1 k_step m' : ℕ}
    (hk_step_pos : 1 ≤ k_step) (hm'_ge2 : 2 ≤ m')
    (hh_def : h_grid = ((n1 - n0 : ℕ) : ℝ))
    (hh_eq : h_grid = ((m' - 1 : ℕ) : ℝ) * (k_step : ℝ))
    (hk_le_h : (k_step : ℝ) ≤ h_grid) (hM_nn : 0 ≤ M_grid)
    (hge_n0 : ∀ n ∈ B', n0 ≤ n) (hle_n1 : ∀ n ∈ B', n ≤ n1) (hdvd_step : ∀ n ∈ B', k_step ∣ (n - n0))
    (hD_meas : Measurable D) (hK_meas : Measurable K)
    (hMD : ∀ x, ‖D x‖ ≤ MD) (hMK : ∀ θ, ‖K θ‖ ≤ MK)
    (hgrid : ∀ β : ℝ, ∑ j ∈ Finset.range k_step,
      ∫ t in -(1 / h_grid)..(1 / h_grid),
        ‖D ((β + (j : ℝ) / (k_step : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 ≤ M_grid) :
    ∫ x : AddCircle (1 : ℝ),
      ‖∫ θ : AddCircle (1 : ℝ), D (x - θ) * K θ ∂haarAddCircle‖ ^ 2 *
        ‖∑ n ∈ B', fourier (-(n : ℤ)) x‖ ^ 2 ∂haarAddCircle ≤
      (∫ θ : AddCircle (1 : ℝ), ‖K θ‖ ∂haarAddCircle) ^ 2 *
        (14 * M_grid * (m' : ℝ) * (B'.card : ℝ)) := by
  have hMD0 : 0 ≤ MD := le_trans (norm_nonneg _) (hMD 0)
  have hMK0 : 0 ≤ MK := le_trans (norm_nonneg _) (hMK 0)
  set L1 := ∫ θ : AddCircle (1 : ℝ), ‖K θ‖ ∂haarAddCircle
  let TB : AddCircle (1 : ℝ) → ℂ := fun x => ∑ n ∈ B', fourier (-(n : ℤ)) x
  have hTB_cont : Continuous TB := by
    have hgen : ∀ (u : Finset ℕ), Continuous (fun x : AddCircle (1 : ℝ) => ∑ n ∈ u, fourier (-(n : ℤ)) x) := by
      intro u
      induction u using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (fourier (-(a : ℤ))).continuous.add ih
    exact hgen B'
  have hTB_bd : ∀ x, ‖TB x‖ ^ 2 ≤ (B'.card : ℝ) ^ 2 := fun x => by
    have h1 : ‖TB x‖ ≤ (B'.card : ℝ) := by
      dsimp only [TB]
      calc ‖∑ n ∈ B', fourier (-(n : ℤ)) x‖ ≤ ∑ n ∈ B', ‖fourier (-(n : ℤ)) x‖ := norm_sum_le _ _
        _ = (B'.card : ℝ) := by simp
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hprod_meas : Measurable (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) =>
      (‖D (p.1 - p.2)‖ ^ 2 * ‖TB p.1‖ ^ 2) * ‖K p.2‖) :=
    ((((hD_meas.comp (measurable_fst.sub measurable_snd)).norm).pow_const 2).mul
      (((hTB_cont.measurable.comp measurable_fst).norm).pow_const 2)).mul
      (hK_meas.comp measurable_snd).norm
  have hprod_int : Integrable (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) =>
      (‖D (p.1 - p.2)‖ ^ 2 * ‖TB p.1‖ ^ 2) * ‖K p.2‖) (haarAddCircle.prod haarAddCircle) :=
    (integrable_const ((MD ^ 2 * (B'.card : ℝ) ^ 2) * MK)).mono' hprod_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul
          (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hMD _) 2) (hTB_bd _) (sq_nonneg _) (by positivity))
          (hMK _) (norm_nonneg _) (by positivity))
  have hconv_meas : Measurable (fun x : AddCircle (1 : ℝ) =>
      ∫ θ : AddCircle (1 : ℝ), D (x - θ) * K θ ∂haarAddCircle) := by
    have hm : Measurable (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) => D (p.1 - p.2) * K p.2) :=
      (hD_meas.comp (measurable_fst.sub measurable_snd)).mul (hK_meas.comp measurable_snd)
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  have hlhs_int : Integrable (fun x : AddCircle (1 : ℝ) =>
      ‖∫ θ : AddCircle (1 : ℝ), D (x - θ) * K θ ∂haarAddCircle‖ ^ 2 * ‖TB x‖ ^ 2) haarAddCircle := by
    refine (integrable_const ((MD * MK) ^ 2 * (B'.card : ℝ) ^ 2)).mono'
      ((((hconv_meas.norm).pow_const 2).mul ((hTB_cont.norm).pow 2).measurable).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : ‖∫ θ : AddCircle (1 : ℝ), D (x - θ) * K θ ∂haarAddCircle‖ ≤ MD * MK := by
      calc ‖∫ θ : AddCircle (1 : ℝ), D (x - θ) * K θ ∂haarAddCircle‖
          ≤ ∫ θ : AddCircle (1 : ℝ), ‖D (x - θ) * K θ‖ ∂haarAddCircle :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ _θ : AddCircle (1 : ℝ), (MD * MK) ∂haarAddCircle := by
            refine MeasureTheory.integral_mono_of_nonneg
              (Filter.Eventually.of_forall fun _ => norm_nonneg _) (integrable_const _)
              (Filter.Eventually.of_forall fun θ => ?_)
            dsimp only
            rw [norm_mul]
            exact mul_le_mul (hMD _) (hMK _) (norm_nonneg _) hMD0
        _ = MD * MK := by simp
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 2) (hTB_bd x) (sq_nonneg _) (by positivity)
  have hrhs_int : Integrable (fun x : AddCircle (1 : ℝ) =>
      L1 * ∫ θ : AddCircle (1 : ℝ), (‖D (x - θ)‖ ^ 2 * ‖TB x‖ ^ 2) * ‖K θ‖ ∂haarAddCircle) haarAddCircle :=
    hprod_int.integral_prod_left.const_mul L1
  have hpt (x : AddCircle (1 : ℝ)) :
      ‖∫ θ : AddCircle (1 : ℝ), D (x - θ) * K θ ∂haarAddCircle‖ ^ 2 * ‖TB x‖ ^ 2 ≤
      L1 * ∫ θ : AddCircle (1 : ℝ), (‖D (x - θ)‖ ^ 2 * ‖TB x‖ ^ 2) * ‖K θ‖ ∂haarAddCircle := by
    have h1 := mul_le_mul_of_nonneg_right (norm_conv_sq_le hD_meas hK_meas hMD hMK x) (sq_nonneg ‖TB x‖)
    have h2 : (∫ θ : AddCircle (1 : ℝ), ‖D (x - θ)‖ ^ 2 * ‖K θ‖ ∂haarAddCircle) * ‖TB x‖ ^ 2 =
        ∫ θ : AddCircle (1 : ℝ), (‖D (x - θ)‖ ^ 2 * ‖TB x‖ ^ 2) * ‖K θ‖ ∂haarAddCircle := by
      rw [← MeasureTheory.integral_mul_const]
      congr 1; ext θ; ring
    change _ ≤ L1 * (∫ θ : AddCircle (1 : ℝ), ‖D (x - θ)‖ ^ 2 * ‖K θ‖ ∂haarAddCircle) * ‖TB x‖ ^ 2 at h1
    rw [mul_assoc, h2] at h1
    exact h1
  have hmono := MeasureTheory.integral_mono hlhs_int hrhs_int hpt
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_integral_swap hprod_int] at hmono
  have hθ_bd (θ : AddCircle (1 : ℝ)) :
      ∫ x : AddCircle (1 : ℝ), (‖D (x - θ)‖ ^ 2 * ‖TB x‖ ^ 2) * ‖K θ‖ ∂haarAddCircle ≤
      (14 * M_grid * (m' : ℝ) * (B'.card : ℝ)) * ‖K θ‖ := by
    rw [MeasureTheory.integral_mul_const]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    -- Apply sobolev_grid_energy_bound_general to shifted function D_θ(x) = D(x - θ)
    obtain ⟨θR, rfl⟩ := QuotientAddGroup.mk_surjective θ
    refine sobolev_grid_energy_bound_general (D := fun x => D (x - (θR : AddCircle (1 : ℝ))))
      (MD := MD ^ 2) hk_step_pos hm'_ge2 hh_def hh_eq hk_le_h hM_nn hge_n0 hle_n1 hdvd_step
      (((hD_meas.comp (measurable_id.sub measurable_const)).norm).pow_const 2)
      (fun x => pow_le_pow_left₀ (norm_nonneg _) (hMD _) 2) ?_
    intro β
    have hshift_eq : ∀ j : ℕ, ∀ t : ℝ,
        (((β + (j : ℝ) / (k_step : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) - (θR : AddCircle (1 : ℝ))) =
        ((((β - θR) + (j : ℝ) / (k_step : ℝ) + t : ℝ) : AddCircle (1 : ℝ))) := fun j t => by
      rw [← AddCircle.coe_sub]
      congr 1; ring
    simp_rw [hshift_eq]
    exact hgrid (β - θR)
  have hL1_nn : 0 ≤ L1 := MeasureTheory.integral_nonneg (fun _ => norm_nonneg _)
  have hK_int : Integrable (fun θ : AddCircle (1 : ℝ) => ‖K θ‖) haarAddCircle :=
    (integrable_const MK).mono' hK_meas.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ => by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hMK θ)
  have hint_θ :
      ∫ θ : AddCircle (1 : ℝ),
        (∫ x : AddCircle (1 : ℝ), (‖D (x - θ)‖ ^ 2 * ‖TB x‖ ^ 2) * ‖K θ‖ ∂haarAddCircle) ∂haarAddCircle ≤
      (14 * M_grid * (m' : ℝ) * (B'.card : ℝ)) * L1 := by
    have h2 := MeasureTheory.integral_mono hprod_int.integral_prod_right
      (hK_int.const_mul (14 * M_grid * (m' : ℝ) * (B'.card : ℝ))) hθ_bd
    rwa [MeasureTheory.integral_const_mul] at h2
  have hstep := mul_le_mul_of_nonneg_left hint_θ hL1_nn
  calc ∫ x : AddCircle (1 : ℝ),
        ‖∫ θ : AddCircle (1 : ℝ), D (x - θ) * K θ ∂haarAddCircle‖ ^ 2 * ‖TB x‖ ^ 2 ∂haarAddCircle
      ≤ L1 * ((14 * M_grid * (m' : ℝ) * (B'.card : ℝ)) * L1) := le_trans hmono hstep
    _ = L1 ^ 2 * (14 * M_grid * (m' : ℝ) * (B'.card : ℝ)) := by ring

end KcDeviation
