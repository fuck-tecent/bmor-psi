import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part3Aux
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2Factor
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2Smooth

/-!
`Part1FundLemma`: Shared analytic and sieve foundations for Part 1 (Maynard 2025 uniform AP
lower bound):
1. GRH Chebyshev `ψ(X)` error, interval PNT (`π(L, U]` upper & lower), and GRH Mertens
   (`∑_{p ∈ (L, U]} 1/p`) with `O((log(2U))^2 / √L)` error.
2. Unified GRH small-conductor bound `grh_prime_fiber_char_bound` for prime-fibered sequences
   (covers both `d_tree` and `m_rough` in `Part1Type2A`).
3. Brun pure sieve (`brunSievePlus`, `brunSieveMinus`) with `S^-(m) ≤ 1_{P^-(m) > z₀} ≤ S^+(m)`,
   divisor support `≤ z₀^(2k)`, and main-term error `≤ M * (e * H(z₀) / (2k))^(2k)`.
4. Exact Selberg upper sieve (`selbergLambda`, `selbergWeight`) with `λ₁ = 1`, `|λ_d| ≤ 1`,
   `g_Sel(p) = 1` for primes `p > R`, and `∑_{m ≤ M} g_Sel(m) ≤ M / log R + R^2`.
5. Pointwise `Icc (L+1) U` AP discrepancy `≤ 2` and GRH prime lower bound for `q ≤ x^(1/2 - 1/100)`.
-/

namespace MaynardPascadi.Part1Fund

open Complex Finset ArithmeticFunction Real
open scoped BigOperators Classical
open MaynardPascadi

noncomputable section

/-! ### 1. GRH `ψ(X)`, interval PNT, and GRH Mertens -/

/-- Under GRH (`LFunction_eq_zero_re`), `|∑_{n ≤ X} Λ(n) - X| ≤ C_ψ √X (log(2X))²`. -/
theorem grh_psi_error :
    ∃ C_ψ : ℝ, 0 < C_ψ ∧ ∀ X : ℕ, 2 ≤ X →
      |(∑ n ∈ Finset.Icc 1 X, vonMangoldt n) - (X : ℝ)| ≤
        C_ψ * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by
  obtain ⟨C_grh, hC_grh, hGRH⟩ :=
    Conjectures.Goldbach.GrhProgressionError
      (fun Q _ χ s h0 h1 hz => LFunction_eq_zero_re Q χ s h0 h1 hz)
  refine ⟨C_grh, hC_grh, fun X hX => ?_⟩
  have h1 := hGRH 1 0 X (by omega) (Nat.coprime_one_right 0) hX
  have hsum_eq : (∑ n ∈ (Finset.range (X + 1)).filter (fun k => k % 1 = 0 % 1), vonMangoldt n) =
      ∑ n ∈ Finset.Icc 1 X, vonMangoldt n := by
    simp only [Nat.mod_one, Finset.filter_true]
    have hsplit : Finset.range (X + 1) = insert 0 (Finset.Icc 1 X) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  rw [hsum_eq, Nat.totient_one, Nat.cast_one, div_one, mul_one] at h1
  exact h1

/-- Elementary telescoping bound `∑_{n ∈ Icc (L+1) U} 1 / n^(3/2) ≤ 2 / √L` for `1 ≤ L`. -/
theorem sum_inv_rpow_three_halves_le (L U : ℕ) (hL : 1 ≤ L) :
    ∑ n ∈ Finset.Icc (L + 1) U, (1 / ((n : ℝ) * Real.sqrt (n : ℝ))) ≤
      2 / Real.sqrt (L : ℝ) := by
  by_cases hLU : L + 1 ≤ U
  · have htele : ∀ K : ℕ,
        ∑ n ∈ Finset.Icc (L + 1) (L + K),
          (2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ)) =
        2 / Real.sqrt (L : ℝ) - 2 / Real.sqrt ((L + K : ℕ) : ℝ) := by
      intro K
      induction K with
      | zero => simp
      | succ k ih =>
        have hI : Finset.Icc (L + 1) (L + (k + 1)) =
            insert (L + k + 1) (Finset.Icc (L + 1) (L + k)) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp), ih]
        have hsub : L + k + 1 - 1 = L + k := by omega
        rw [hsub]; ring
    have hle : ∑ n ∈ Finset.Icc (L + 1) U, (1 / ((n : ℝ) * Real.sqrt (n : ℝ))) ≤
        ∑ n ∈ Finset.Icc (L + 1) U,
          (2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ)) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
      rw [hcast]
      have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hsn1 : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr (by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith only [this])
      have hdiff : 2 / Real.sqrt ((n : ℝ) - 1) - 2 / Real.sqrt (n : ℝ) =
          2 / (Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) *
            (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1))) := by
        have hsq : Real.sqrt (n : ℝ) ^ 2 - Real.sqrt ((n : ℝ) - 1) ^ 2 = 1 := by
          rw [Real.sq_sqrt hn_pos.le, Real.sq_sqrt (by
            have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
            linarith only [this])]; ring
        have hsp : 0 < Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1) := by positivity
        field_simp [hsn.ne', hsn1.ne', hsp.ne']
        nlinarith only [hsq]
      rw [hdiff]
      have hden : Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) *
          (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1)) ≤ 2 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
        have hsl : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith)
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        have h1 : Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) *
            (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1)) ≤
            Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) *
            (Real.sqrt (n : ℝ) + Real.sqrt (n : ℝ)) := by
          have hnn1 : 0 ≤ Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) := by positivity
          have hnn2 : 0 ≤ Real.sqrt (n : ℝ) + Real.sqrt (n : ℝ) := by positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_right hsl hsn.le) (add_le_add_right hsl _)
            (by positivity) (by positivity)
        rw [hsq] at h1
        linarith only [h1]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hden]
    refine hle.trans ?_
    have hUeq : U = L + (U - L) := by omega
    conv_lhs => rw [hUeq]
    rw [htele (U - L)]
    have hnn : (0 : ℝ) ≤ 2 / Real.sqrt ((L + (U - L) : ℕ) : ℝ) := by positivity
    linarith only [hnn]
  · rw [Finset.Icc_eq_empty hLU, Finset.sum_empty]
    positivity

/-- Elementary telescoping bound `∑_{r ∈ Icc 1 K} 1 / √r ≤ 2 * √K`. -/
theorem sum_inv_sqrt_Icc_le (K : ℕ) :
    ∑ r ∈ Finset.Icc 1 K, (1 / Real.sqrt (r : ℝ)) ≤ 2 * Real.sqrt (K : ℝ) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hs1 : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
    have hstep : 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ) := by
      have hsq : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (k : ℝ) ^ 2 = 1 := by
        rw [Real.sq_sqrt hk1_pos.le, Real.sq_sqrt (Nat.cast_nonneg k)]
        push_cast; ring
      have hsl : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
      rw [div_le_iff₀ hs1]
      nlinarith only [hsq, hsl, hs1]
    linarith only [ih, hstep]

/-- Exact real summation by parts on `Icc (L + 1) U` (`L < U`). -/
theorem sum_by_parts_real (a w : ℕ → ℝ) {L U : ℕ} (hLU : L < U) :
    ∑ n ∈ Finset.Icc (L + 1) U, a n * w n =
      (∑ k ∈ Finset.Icc 1 U, a k) * w U -
      (∑ k ∈ Finset.Icc 1 L, a k) * w (L + 1) +
      ∑ n ∈ Finset.Ico (L + 1) U, (∑ k ∈ Finset.Icc 1 n, a k) * (w n - w (n + 1)) := by
  set S : ℕ → ℝ := fun t => ∑ k ∈ Finset.Icc 1 t, a k
  have hrec : ∀ n : ℕ, L + 1 ≤ n → a n = S n - S (n - 1) := by
    intro n hn
    dsimp only [S]
    have h1 : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp; omega)]
    ring
  have haux : ∀ m : ℕ, L + 1 ≤ m →
      ∑ n ∈ Finset.Icc (L + 1) m, a n * w n =
        S m * w m - S L * w (L + 1) +
        ∑ n ∈ Finset.Ico (L + 1) m, S n * (w n - w (n + 1)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero]
      rw [hrec (L + 1) le_rfl]
      have : L + 1 - 1 = L := by omega
      rw [this]; ring
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Ico_succ_top hk, ih, hrec (k + 1) (by omega)]
      have : k + 1 - 1 = k := by omega
      rw [this]; ring
  exact haux U (by omega)

/-- GRH interval prime count approximation:
`|π((L, U]) - ∑_{n ∈ (L, U]} 1 / log n| ≤ C_pi √U (log(2U))²` for `2 ≤ L ≤ U`. -/
theorem grh_pi_Icc_approx :
    ∃ C_pi : ℝ, 0 < C_pi ∧ ∀ (L U : ℕ), 2 ≤ L → L ≤ U →
      |(((Finset.Icc (L + 1) U).filter Nat.Prime).card : ℝ) -
        ∑ n ∈ Finset.Icc (L + 1) U, (1 / Real.log (n : ℝ))| ≤
      C_pi * Real.sqrt (U : ℝ) * (Real.log (2 * (U : ℝ))) ^ 2 := by
  obtain ⟨C_ψ, hC_ψ, hψ⟩ := grh_psi_error
  refine ⟨2 * C_ψ + 6, by positivity, ?_⟩
  intro L U hL hLU
  by_cases hEq : L = U
  · subst hEq
    have hemp : Finset.Icc (L + 1) L = ∅ := Finset.Icc_eq_empty (by omega)
    simp only [hemp, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, Finset.sum_empty,
      sub_zero, abs_zero]
    positivity
  have hlt : L < U := lt_of_le_of_ne hLU hEq
  have hU2 : 2 ≤ U := by omega
  have hLlog : (1 : ℝ) ≤ Real.log ((L + 1 : ℕ) : ℝ) := by
    have h3 : Real.exp 1 ≤ ((L + 1 : ℕ) : ℝ) := by
      have h3' : (3 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ L + 1 by omega)
      linarith only [h3', Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr h3
  have h2U_log : (1 : ℝ) ≤ Real.log (2 * (U : ℝ)) := by
    have h4 : Real.exp 1 ≤ 2 * (U : ℝ) := by
      have hU' : (2 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU2
      linarith only [hU', Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr h4
  -- Step 1: Compare `π(L, U]` with `∑ Λ(n) / log n`
  have hpp : |(((Finset.Icc (L + 1) U).filter Nat.Prime).card : ℝ) -
      ∑ n ∈ Finset.Icc (L + 1) U, vonMangoldt n / Real.log (n : ℝ)| ≤
      2 * Real.sqrt (U : ℝ) * (Real.log (U : ℝ) + 2) := by
    have hsplit : ∑ n ∈ Finset.Icc (L + 1) U, vonMangoldt n / Real.log (n : ℝ) =
        (((Finset.Icc (L + 1) U).filter Nat.Prime).card : ℝ) +
        ∑ n ∈ (Finset.Icc (L + 1) U).filter (fun n => ¬ n.Prime),
          vonMangoldt n / Real.log (n : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (L + 1) U) Nat.Prime]
      congr 1
      trans ∑ _n ∈ (Finset.Icc (L + 1) U).filter Nat.Prime, (1 : ℝ)
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hp : n.Prime := (Finset.mem_filter.mp hn).2
        rw [vonMangoldt_apply_prime hp, div_self (Real.log_pos (by exact_mod_cast hp.one_lt)).ne']
      · simp
    rw [hsplit]
    have hneg : (((Finset.Icc (L + 1) U).filter Nat.Prime).card : ℝ) -
        ((((Finset.Icc (L + 1) U).filter Nat.Prime).card : ℝ) +
          ∑ n ∈ (Finset.Icc (L + 1) U).filter (fun n => ¬ n.Prime),
            vonMangoldt n / Real.log (n : ℝ)) =
        -(∑ n ∈ (Finset.Icc (L + 1) U).filter (fun n => ¬ n.Prime),
          vonMangoldt n / Real.log (n : ℝ)) := by ring
    rw [hneg, abs_neg, abs_of_nonneg (Finset.sum_nonneg fun n hn =>
      div_nonneg vonMangoldt_nonneg (Real.log_nonneg (by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
        exact_mod_cast (show 1 ≤ n by omega))))]
    calc ∑ n ∈ (Finset.Icc (L + 1) U).filter (fun n => ¬ n.Prime), vonMangoldt n / Real.log (n : ℝ)
        ≤ ∑ _n ∈ (Finset.Icc 1 U).filter (fun n : ℕ => ¬ n.Prime ∧ vonMangoldt n ≠ 0), (1 : ℝ) := by
          rw [← Finset.sum_filter_of_ne (p := fun n => vonMangoldt n ≠ 0)]
          · refine (Finset.sum_le_sum fun n hn => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => zero_le_one))
            · have hn2 : 2 ≤ n := by
                have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1
                omega
              have hlp : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
              exact (div_le_one hlp).mpr vonMangoldt_le_log
            · intro n hn
              simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
              exact ⟨⟨by omega, hn.1.1.2⟩, hn.1.2, hn.2⟩
          · intro n _ hne h0; simp [h0] at hne
      _ = (((Finset.Icc 1 U).filter (fun n : ℕ => ¬ n.Prime ∧ vonMangoldt n ≠ 0)).card : ℝ) := by simp
      _ ≤ 2 * Real.sqrt (U : ℝ) * (Real.log (U : ℝ) + 2) := card_proper_prime_powers_le U hU2
  -- Step 2: Abel summation on `∑_{n ∈ (L, U]} (Λ(n) - 1) / log n`
  let f : ℕ → ℂ := fun n => (((vonMangoldt n - 1 : ℝ)) : ℂ)
  let w : ℕ → ℝ := fun n => 1 / Real.log (n : ℝ)
  have hB : ∀ t ∈ Finset.Icc (L + 1) U,
      ‖∑ n ∈ Finset.Icc (L + 1) t, f n‖ ≤
        2 * C_ψ * Real.sqrt (U : ℝ) * (Real.log (2 * (U : ℝ))) ^ 2 := by
    intro t ht
    have htL : L ≤ t := by have := (Finset.mem_Icc.mp ht).1; omega
    have htU : t ≤ U := (Finset.mem_Icc.mp ht).2
    have hre : ∑ n ∈ Finset.Icc (L + 1) t, f n =
        ((((∑ n ∈ Finset.Icc 1 t, vonMangoldt n) - (t : ℝ)) -
          ((∑ n ∈ Finset.Icc 1 L, vonMangoldt n) - (L : ℝ)) : ℝ) : ℂ) := by
      simp only [f, ← Complex.ofReal_sum]
      congr 1
      have hdisj : Disjoint (Finset.Icc 1 L) (Finset.Icc (L + 1) t) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        have := (Finset.mem_Icc.mp hk1).2; have := (Finset.mem_Icc.mp hk2).1; omega
      have hu : Finset.Icc 1 t = Finset.Icc 1 L ∪ Finset.Icc (L + 1) t := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hsum : ∑ n ∈ Finset.Icc 1 t, vonMangoldt n =
          (∑ n ∈ Finset.Icc 1 L, vonMangoldt n) + ∑ n ∈ Finset.Icc (L + 1) t, vonMangoldt n := by
        rw [hu, Finset.sum_union hdisj]
      have hcard : ∑ _n ∈ Finset.Icc (L + 1) t, (1 : ℝ) = (t : ℝ) - (L : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
        have h1 : t + 1 - (L + 1) = t - L := by omega
        rw [h1, Nat.cast_sub htL]
      rw [Finset.sum_sub_distrib, hcard]; linarith only [hsum]
    rw [hre, Complex.norm_real, Real.norm_eq_abs]
    have e1 := hψ t (by omega)
    have e2 := hψ L hL
    have hmon : ∀ X' : ℕ, 2 ≤ X' → X' ≤ U →
        C_ψ * Real.sqrt (X' : ℝ) * (Real.log (2 * (X' : ℝ))) ^ 2 ≤
          C_ψ * Real.sqrt (U : ℝ) * (Real.log (2 * (U : ℝ))) ^ 2 := by
      intro X' hX2 hXU
      have hlog_nn : 0 ≤ Real.log (2 * (X' : ℝ)) := by
        apply Real.log_nonneg
        have hX2R : (2 : ℝ) ≤ (X' : ℝ) := by exact_mod_cast hX2
        linarith only [hX2R]
      have hlog_le : Real.log (2 * (X' : ℝ)) ≤ Real.log (2 * (U : ℝ)) := by
        apply Real.log_le_log (by exact_mod_cast (show 0 < 2 * X' by omega))
        have hXUR : (X' : ℝ) ≤ (U : ℝ) := by exact_mod_cast hXU
        linarith only [hXUR]
      have hsq : Real.sqrt (X' : ℝ) ≤ Real.sqrt (U : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hXU)
      have hsq_l : (Real.log (2 * (X' : ℝ))) ^ 2 ≤ (Real.log (2 * (U : ℝ))) ^ 2 :=
        pow_le_pow_left₀ hlog_nn hlog_le 2
      have h1 : C_ψ * Real.sqrt (X' : ℝ) ≤ C_ψ * Real.sqrt (U : ℝ) :=
        mul_le_mul_of_nonneg_left hsq hC_ψ.le
      exact mul_le_mul h1 hsq_l (sq_nonneg _) (by positivity)
    have b1 := e1.trans (hmon t (by omega) htU)
    have b2 := e2.trans (hmon L hL hLU)
    have htri := abs_sub ((∑ n ∈ Finset.Icc 1 t, vonMangoldt n) - (t : ℝ))
      ((∑ n ∈ Finset.Icc 1 L, vonMangoldt n) - (L : ℝ))
    linarith only [htri, b1, b2]
  have habel := norm_sum_Icc_mul_antitone_le f w
    (2 * C_ψ * Real.sqrt (U : ℝ) * (Real.log (2 * (U : ℝ))) ^ 2)
    hlt (by positivity)
    (fun n hn => div_nonneg zero_le_one (Real.log_nonneg (by
      have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (show 1 ≤ n by omega))))
    (fun n hn _ => by
      dsimp only [w]
      have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hlp : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      exact one_div_le_one_div_of_le hlp (Real.log_le_log hnp (by exact_mod_cast Nat.le_succ n)))
    hB
  have habel_real : |(∑ n ∈ Finset.Icc (L + 1) U, vonMangoldt n / Real.log (n : ℝ)) -
      ∑ n ∈ Finset.Icc (L + 1) U, (1 / Real.log (n : ℝ))| ≤
      2 * C_ψ * Real.sqrt (U : ℝ) * (Real.log (2 * (U : ℝ))) ^ 2 := by
    have hEq : ∑ n ∈ Finset.Icc (L + 1) U, f n * (w n : ℂ) =
        (((∑ n ∈ Finset.Icc (L + 1) U, vonMangoldt n / Real.log (n : ℝ)) -
          ∑ n ∈ Finset.Icc (L + 1) U, (1 / Real.log (n : ℝ)) : ℝ) : ℂ) := by
      simp only [f, w, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
      congr 1; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hEq, Complex.norm_real, Real.norm_eq_abs] at habel
    have hwL : w (L + 1) ≤ 1 := (one_div_le (by linarith only [hLlog]) zero_lt_one).mpr (by simpa using hLlog)
    calc _ ≤ 2 * C_ψ * Real.sqrt (U : ℝ) * (Real.log (2 * (U : ℝ))) ^ 2 * w (L + 1) := habel
      _ ≤ 2 * C_ψ * Real.sqrt (U : ℝ) * (Real.log (2 * (U : ℝ))) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hwL (by positivity)
      _ = _ := mul_one _
  have hlogU_le : Real.log (U : ℝ) + 2 ≤ 3 * (Real.log (2 * (U : ℝ))) ^ 2 := by
    have h1 : Real.log (U : ℝ) ≤ Real.log (2 * (U : ℝ)) :=
      Real.log_le_log (by positivity) (by have : (0 : ℝ) ≤ (U : ℝ) := Nat.cast_nonneg U; linarith only [this])
    nlinarith only [h1, h2U_log]
  have hpp2 : 2 * Real.sqrt (U : ℝ) * (Real.log (U : ℝ) + 2) ≤
      6 * Real.sqrt (U : ℝ) * (Real.log (2 * (U : ℝ))) ^ 2 := by
    have hs : 0 ≤ Real.sqrt (U : ℝ) := Real.sqrt_nonneg _
    nlinarith only [hlogU_le, hs]
  have htri := abs_sub_le
    (((Finset.Icc (L + 1) U).filter Nat.Prime).card : ℝ)
    (∑ n ∈ Finset.Icc (L + 1) U, vonMangoldt n / Real.log (n : ℝ))
    (∑ n ∈ Finset.Icc (L + 1) U, (1 / Real.log (n : ℝ)))
  linarith only [htri, hpp, hpp2, habel_real]

/-- GRH interval prime count upper & lower bounds:
`(U - L)/log U - C √U (log(2U))² ≤ π((L, U]) ≤ (U - L)/log L + C √U (log(2U))²`. -/
theorem grh_pi_Icc_bounds :
    ∃ C_pi : ℝ, 0 < C_pi ∧ ∀ (L U : ℕ), 2 ≤ L → L ≤ U →
      ((U : ℝ) - (L : ℝ)) / Real.log (U : ℝ) -
        C_pi * Real.sqrt (U : ℝ) * (Real.log (2 * (U : ℝ))) ^ 2 ≤
      (((Finset.Icc (L + 1) U).filter Nat.Prime).card : ℝ) ∧
      (((Finset.Icc (L + 1) U).filter Nat.Prime).card : ℝ) ≤
      ((U : ℝ) - (L : ℝ)) / Real.log (L : ℝ) +
        C_pi * Real.sqrt (U : ℝ) * (Real.log (2 * (U : ℝ))) ^ 2 := by
  obtain ⟨C_pi, hC_pi, happ⟩ := grh_pi_Icc_approx
  refine ⟨C_pi, hC_pi, fun L U hL hLU => ?_⟩
  have hLpos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  have hUpos : 0 < Real.log (U : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < U by omega))
  have hcard : ((Finset.Icc (L + 1) U).card : ℝ) = (U : ℝ) - (L : ℝ) := by
    rw [Nat.card_Icc]
    have h1 : U + 1 - (L + 1) = U - L := by omega
    rw [h1, Nat.cast_sub hLU]
  have hlo : ((U : ℝ) - (L : ℝ)) / Real.log (U : ℝ) ≤
      ∑ n ∈ Finset.Icc (L + 1) U, (1 / Real.log (n : ℝ)) := by
    calc ((U : ℝ) - (L : ℝ)) / Real.log (U : ℝ)
        = ∑ _n ∈ Finset.Icc (L + 1) U, (1 / Real.log (U : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
      _ ≤ ∑ n ∈ Finset.Icc (L + 1) U, (1 / Real.log (n : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : L + 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hnU : n ≤ U := (Finset.mem_Icc.mp hn).2
          have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
          exact one_div_le_one_div_of_le hln (Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hnU))
  have hhi : ∑ n ∈ Finset.Icc (L + 1) U, (1 / Real.log (n : ℝ)) ≤
      ((U : ℝ) - (L : ℝ)) / Real.log (L : ℝ) := by
    calc ∑ n ∈ Finset.Icc (L + 1) U, (1 / Real.log (n : ℝ))
        ≤ ∑ _n ∈ Finset.Icc (L + 1) U, (1 / Real.log (L : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : L + 1 ≤ n := (Finset.mem_Icc.mp hn).1
          exact one_div_le_one_div_of_le hLpos
            (Real.log_le_log (by positivity) (by exact_mod_cast (show L ≤ n by omega)))
      _ = ((U : ℝ) - (L : ℝ)) / Real.log (L : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
  have hbd := abs_le.mp (happ L U hL hLU)
  constructor <;> linarith only [hlo, hhi, hbd.1, hbd.2]

/-- GRH Mertens bound on `(L, U]` (`3 ≤ L ≤ U`):
`|∑_{p ∈ (L, U] prime} 1/p - ∑_{n ∈ (L, U]} 1/(n log n)| ≤ C_M (log(2U))² / √L`,
and in particular `∑_{p ∈ (L, U] prime} 1/p ≤ log(log U / log L) + C_M (log(2U))² / √L`. -/
theorem grh_mertens_Icc_upper :
    ∃ C_M : ℝ, 0 < C_M ∧ ∀ (L U : ℕ), 3 ≤ L → L ≤ U →
      ∑ p ∈ (Finset.Icc (L + 1) U).filter Nat.Prime, (1 / (p : ℝ)) ≤
        Real.log (Real.log (U : ℝ) / Real.log (L : ℝ)) +
          C_M * (Real.log (2 * (U : ℝ))) ^ 2 / Real.sqrt (L : ℝ) := by
  obtain ⟨C_ψ, hC_ψ, hψ⟩ := grh_psi_error
  refine ⟨6 * C_ψ + 18, by positivity, ?_⟩
  intro L U hL hLU
  by_cases hEq : L = U
  · subst hEq
    have hemp : Finset.Icc (L + 1) L = ∅ := Finset.Icc_eq_empty (by omega)
    have hLlog : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
    simp only [hemp, Finset.filter_empty, Finset.sum_empty, div_self hLlog.ne', Real.log_one, zero_add]
    positivity
  have hlt : L < U := lt_of_le_of_ne hLU hEq
  have hU3 : 3 ≤ U := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hLlog : (1 : ℝ) ≤ Real.log (L : ℝ) := by
    have h3 : Real.exp 1 ≤ (L : ℝ) := by
      have : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith only [this, Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le hL_pos).mpr h3
  have h2U_log : (1 : ℝ) ≤ Real.log (2 * (U : ℝ)) := by
    have h4 : Real.exp 1 ≤ 2 * (U : ℝ) := by
      have : (3 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU3
      linarith only [this, Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr h4
  -- Step 1: `∑_{p ∈ (L, U]} 1/p ≤ ∑_{n ∈ (L, U]} Λ(n) / (n log n)` (since Λ(n) ≥ 0!)
  have hprime_le_vm :
      ∑ p ∈ (Finset.Icc (L + 1) U).filter Nat.Prime, (1 / (p : ℝ)) ≤
      ∑ n ∈ Finset.Icc (L + 1) U, vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) := by
    have h1 : ∑ p ∈ (Finset.Icc (L + 1) U).filter Nat.Prime, (1 / (p : ℝ)) =
        ∑ p ∈ (Finset.Icc (L + 1) U).filter Nat.Prime,
          vonMangoldt p / ((p : ℝ) * Real.log (p : ℝ)) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
      rw [vonMangoldt_apply_prime hpr]
      field_simp [hlp.ne']
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n hn _ =>
      div_nonneg vonMangoldt_nonneg (mul_nonneg (Nat.cast_nonneg n)
        (Real.log_nonneg (by have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (show 1 ≤ n by omega))))
  -- Step 2: Summation by parts on `∑_{n ∈ (L, U]} (Λ(n) - 1) * w(n)` with `w(n) = 1/(n log n)`
  let w : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.log (n : ℝ))
  let a : ℕ → ℝ := fun n => vonMangoldt n - 1
  have hsbp := sum_by_parts_real a w hlt
  have hS_bd : ∀ t : ℕ, L ≤ t → t ≤ U →
      |∑ k ∈ Finset.Icc 1 t, a k| ≤
        C_ψ * Real.sqrt (t : ℝ) * (Real.log (2 * (U : ℝ))) ^ 2 := by
    intro t htL htU
    have h1 : ∑ k ∈ Finset.Icc 1 t, a k = (∑ k ∈ Finset.Icc 1 t, vonMangoldt k) - (t : ℝ) := by
      simp only [a, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
      have : t + 1 - 1 = t := by omega
      rw [this]
    rw [h1]
    have h2 := hψ t (by omega)
    have hlog_nn : 0 ≤ Real.log (2 * (t : ℝ)) := by
      apply Real.log_nonneg
      have ht3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 3 ≤ t by omega)
      linarith only [ht3]
    have hlog_le : Real.log (2 * (t : ℝ)) ≤ Real.log (2 * (U : ℝ)) := by
      apply Real.log_le_log (by exact_mod_cast (show 0 < 2 * t by omega))
      have htUR : (t : ℝ) ≤ (U : ℝ) := by exact_mod_cast htU
      linarith only [htUR]
    exact h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_le 2) (by positivity))
  have hw_le_inv : ∀ n : ℕ, L ≤ n → 0 ≤ w n ∧ w n ≤ 1 / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hln : (1 : ℝ) ≤ Real.log (n : ℝ) :=
      hLlog.trans (Real.log_le_log hL_pos (by exact_mod_cast hn))
    refine ⟨by dsimp only [w]; positivity, ?_⟩
    dsimp only [w]
    exact one_div_le_one_div_of_le hn_pos (le_mul_of_one_le_right hn_pos.le hln)
  have hw_diff : ∀ n : ℕ, L + 1 ≤ n → 0 ≤ w n - w (n + 1) ∧ w n - w (n + 1) ≤ 2 / ((n : ℝ) ^ 2) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hln : (1 : ℝ) ≤ Real.log (n : ℝ) :=
      hLlog.trans (Real.log_le_log hL_pos (by exact_mod_cast (show L ≤ n by omega)))
    have hln1 : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n)
    have hln_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith only [hln]
    have hln1_pos : (0 : ℝ) < Real.log ((n + 1 : ℕ) : ℝ) := by linarith only [hln, hln1]
    have hden_le : (n : ℝ) * Real.log (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) :=
      mul_le_mul (by exact_mod_cast Nat.le_succ n) hln1 (by linarith only [hln]) (by positivity)
    have hnonneg : 0 ≤ w n - w (n + 1) := sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) hden_le)
    refine ⟨hnonneg, ?_⟩
    have hdecomp : w n - w (n + 1) =
        1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) +
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
          (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
      dsimp only [w]
      field_simp [hn_pos.ne', hn1_pos.ne', hln_pos.ne', hln1_pos.ne']
      push_cast; ring
    rw [hdecomp]
    have hpart1 : 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) ≤ 1 / ((n : ℝ) ^ 2) := by
      have h3 : (n : ℝ) ^ 2 ≤ (n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ) := by
        have h4 : (n : ℝ) ^ 2 ≤ (n : ℝ) * ((n + 1 : ℕ) : ℝ) := by push_cast; nlinarith only [hn_pos]
        exact h4.trans (le_mul_of_one_le_right (by positivity) hln)
      exact one_div_le_one_div_of_le (by positivity) h3
    have hlog_diff : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
      rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
      have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
        push_cast; field_simp [hn_pos.ne']; ring
      linarith only [h1, h2]
    have hpart2 : (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
          (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) ≤ 1 / ((n : ℝ) ^ 2) := by
      have hden_ge : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
        have hprod1 : (1 : ℝ) ≤ Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
          nlinarith only [hln, hln1]
        have hnle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
        calc (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := hnle
          _ ≤ ((n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) :=
              le_mul_of_one_le_right hn1_pos.le hprod1
          _ = ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by ring
      calc (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
              (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))
          ≤ (1 / (n : ℝ)) / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right hlog_diff (by positivity)
        _ ≤ (1 / (n : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_left (by positivity) hn_pos hden_ge
        _ = 1 / ((n : ℝ) ^ 2) := by field_simp [hn_pos.ne']
    have hadd : 1 / ((n : ℝ) ^ 2) + 1 / ((n : ℝ) ^ 2) = 2 / ((n : ℝ) ^ 2) := by ring
    linarith only [hpart1, hpart2, hadd]
  have hdiff_bd : (∑ n ∈ Finset.Icc (L + 1) U, vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ))) -
      (∑ n ∈ Finset.Icc (L + 1) U, w n) ≤
      6 * C_ψ * (Real.log (2 * (U : ℝ))) ^ 2 / Real.sqrt (L : ℝ) := by
    have hrew : (∑ n ∈ Finset.Icc (L + 1) U, vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ))) -
        (∑ n ∈ Finset.Icc (L + 1) U, w n) = ∑ n ∈ Finset.Icc (L + 1) U, a n * w n := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => by dsimp only [a, w]; ring
    rw [hrew, hsbp]
    have ht1 : (∑ k ∈ Finset.Icc 1 U, a k) * w U ≤
        C_ψ * (Real.log (2 * (U : ℝ))) ^ 2 / Real.sqrt (L : ℝ) := by
      calc (∑ k ∈ Finset.Icc 1 U, a k) * w U
          ≤ |∑ k ∈ Finset.Icc 1 U, a k| * w U :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (hw_le_inv U hLU).1
        _ ≤ (C_ψ * Real.sqrt (U : ℝ) * (Real.log (2 * (U : ℝ))) ^ 2) * (1 / (U : ℝ)) :=
            mul_le_mul (hS_bd U hLU le_rfl) (hw_le_inv U hLU).2 (hw_le_inv U hLU).1 (by positivity)
        _ = C_ψ * (Real.log (2 * (U : ℝ))) ^ 2 / Real.sqrt (U : ℝ) := by
            have hsq : Real.sqrt (U : ℝ) * Real.sqrt (U : ℝ) = (U : ℝ) := Real.mul_self_sqrt hU_pos.le
            have hsp : 0 < Real.sqrt (U : ℝ) := Real.sqrt_pos.mpr hU_pos
            field_simp [hU_pos.ne', hsp.ne']; nlinarith only [hsq]
        _ ≤ C_ψ * (Real.log (2 * (U : ℝ))) ^ 2 / Real.sqrt (L : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hL_pos)
              (Real.sqrt_le_sqrt (by exact_mod_cast hLU))
    have ht2 : -((∑ k ∈ Finset.Icc 1 L, a k) * w (L + 1)) ≤
        C_ψ * (Real.log (2 * (U : ℝ))) ^ 2 / Real.sqrt (L : ℝ) := by
      calc -((∑ k ∈ Finset.Icc 1 L, a k) * w (L + 1))
          = (-(∑ k ∈ Finset.Icc 1 L, a k)) * w (L + 1) := by ring
        _ ≤ |∑ k ∈ Finset.Icc 1 L, a k| * w (L + 1) :=
            mul_le_mul_of_nonneg_right (neg_le_abs _) (hw_le_inv (L + 1) (by omega)).1
        _ ≤ (C_ψ * Real.sqrt (L : ℝ) * (Real.log (2 * (U : ℝ))) ^ 2) * (1 / (L : ℝ)) := by
            have hwl : w (L + 1) ≤ 1 / (L : ℝ) :=
              (hw_le_inv (L + 1) (by omega)).2.trans (one_div_le_one_div_of_le hL_pos (by exact_mod_cast Nat.le_succ L))
            exact mul_le_mul (hS_bd L le_rfl hLU) hwl (hw_le_inv (L + 1) (by omega)).1 (by positivity)
        _ = C_ψ * (Real.log (2 * (U : ℝ))) ^ 2 / Real.sqrt (L : ℝ) := by
            have hsq : Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) := Real.mul_self_sqrt hL_pos.le
            have hsp : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
            field_simp [hL_pos.ne', hsp.ne']; nlinarith only [hsq]
    have ht3 : ∑ n ∈ Finset.Ico (L + 1) U, (∑ k ∈ Finset.Icc 1 n, a k) * (w n - w (n + 1)) ≤
        4 * C_ψ * (Real.log (2 * (U : ℝ))) ^ 2 / Real.sqrt (L : ℝ) := by
      calc ∑ n ∈ Finset.Ico (L + 1) U, (∑ k ∈ Finset.Icc 1 n, a k) * (w n - w (n + 1))
          ≤ ∑ n ∈ Finset.Ico (L + 1) U,
              (2 * C_ψ * (Real.log (2 * (U : ℝ))) ^ 2) * (1 / ((n : ℝ) * Real.sqrt (n : ℝ))) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnL : L + 1 ≤ n := (Finset.mem_Ico.mp hn).1
            have hnU : n < U := (Finset.mem_Ico.mp hn).2
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
            have hd := hw_diff n hnL
            calc (∑ k ∈ Finset.Icc 1 n, a k) * (w n - w (n + 1))
                ≤ |∑ k ∈ Finset.Icc 1 n, a k| * (w n - w (n + 1)) :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) hd.1
              _ ≤ (C_ψ * Real.sqrt (n : ℝ) * (Real.log (2 * (U : ℝ))) ^ 2) * (2 / ((n : ℝ) ^ 2)) :=
                  mul_le_mul (hS_bd n (by omega) hnU.le) hd.2 hd.1 (by positivity)
              _ = (2 * C_ψ * (Real.log (2 * (U : ℝ))) ^ 2) * (1 / ((n : ℝ) * Real.sqrt (n : ℝ))) := by
                  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
                  have hsp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
                  field_simp [hn_pos.ne', hsp.ne']; nlinarith only [hsq]
        _ ≤ ∑ n ∈ Finset.Icc (L + 1) U,
              (2 * C_ψ * (Real.log (2 * (U : ℝ))) ^ 2) * (1 / ((n : ℝ) * Real.sqrt (n : ℝ))) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self (fun _ _ _ => by positivity)
        _ = (2 * C_ψ * (Real.log (2 * (U : ℝ))) ^ 2) *
              ∑ n ∈ Finset.Icc (L + 1) U, (1 / ((n : ℝ) * Real.sqrt (n : ℝ))) := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 * C_ψ * (Real.log (2 * (U : ℝ))) ^ 2) * (2 / Real.sqrt (L : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_rpow_three_halves_le L U (by omega)) (by positivity)
        _ = 4 * C_ψ * (Real.log (2 * (U : ℝ))) ^ 2 / Real.sqrt (L : ℝ) := by ring
    have hsum6 : C_ψ * (Real.log (2 * (U : ℝ))) ^ 2 / Real.sqrt (L : ℝ) +
        C_ψ * (Real.log (2 * (U : ℝ))) ^ 2 / Real.sqrt (L : ℝ) +
        4 * C_ψ * (Real.log (2 * (U : ℝ))) ^ 2 / Real.sqrt (L : ℝ) =
        6 * C_ψ * (Real.log (2 * (U : ℝ))) ^ 2 / Real.sqrt (L : ℝ) := by ring
    linarith only [ht1, ht2, ht3, hsum6]
  -- Step 3: `∑_{n ∈ (L, U]} 1 / (n log n) ≤ log(log U / log L)` via MVT on `log (log t)`!
  have hmain_le : ∑ n ∈ Finset.Icc (L + 1) U, w n ≤ Real.log (Real.log (U : ℝ) / Real.log (L : ℝ)) := by
    have hstep : ∀ n ∈ Finset.Icc (L + 1) U,
        w n ≤ Real.log (Real.log (n : ℝ)) - Real.log (Real.log ((n - 1 : ℕ) : ℝ)) := by
      intro n hn
      have hn4 : 4 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
      have ha_lt : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (show n - 1 < n by omega)
      have ha_ge : (3 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ n - 1 by omega)
      let g : ℝ → ℝ := fun t => Real.log (Real.log t)
      have hderiv : ∀ t ∈ Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ),
          HasDerivAt g (1 / (t * Real.log t)) t := by
        intro t ht
        have ht3 : (3 : ℝ) ≤ t := ha_ge.trans ht.1
        have ht_pos : 0 < t := by linarith only [ht3]
        have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith only [ht3])
        have hd := (Real.hasDerivAt_log ht_pos.ne').log hlt_pos.ne'
        convert hd using 1
        field_simp [ht_pos.ne', hlt_pos.ne']
      have hcont : ContinuousOn g (Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ)) :=
        fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      have hdiff_on : DifferentiableOn ℝ g (Set.Ioo ((n - 1 : ℕ) : ℝ) (n : ℝ)) :=
        fun t ht => (hderiv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g ha_lt hcont hdiff_on
      have hgc : deriv g c = 1 / (c * Real.log c) := (hderiv c (Set.Ioo_subset_Icc_self hc)).deriv
      have hsub1 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
        have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
        linarith only [this]
      rw [hgc, hsub1, div_one] at hslope
      rw [← hslope]
      dsimp only [w]
      have hc_pos : 0 < c := by linarith only [ha_ge, hc.1]
      have hlc_pos : 0 < Real.log c := Real.log_pos (by linarith only [ha_ge, hc.1])
      exact one_div_le_one_div_of_le (mul_pos hc_pos hlc_pos)
        (mul_le_mul hc.2.le (Real.log_le_log hc_pos hc.2.le) hlc_pos.le (by positivity))
    have htele : ∀ K : ℕ,
        ∑ n ∈ Finset.Icc (L + 1) (L + K),
          (Real.log (Real.log (n : ℝ)) - Real.log (Real.log ((n - 1 : ℕ) : ℝ))) =
        Real.log (Real.log ((L + K : ℕ) : ℝ)) - Real.log (Real.log (L : ℝ)) := by
      intro K
      induction K with
      | zero => simp
      | succ k ih =>
        have hI : Finset.Icc (L + 1) (L + (k + 1)) =
            insert (L + k + 1) (Finset.Icc (L + 1) (L + k)) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp), ih]
        have hsub : L + k + 1 - 1 = L + k := by omega
        rw [hsub]; ring
    calc ∑ n ∈ Finset.Icc (L + 1) U, w n
        ≤ ∑ n ∈ Finset.Icc (L + 1) U,
            (Real.log (Real.log (n : ℝ)) - Real.log (Real.log ((n - 1 : ℕ) : ℝ))) :=
          Finset.sum_le_sum hstep
      _ = Real.log (Real.log (U : ℝ)) - Real.log (Real.log (L : ℝ)) := by
          have hUeq : U = L + (U - L) := by omega
          conv_lhs => rw [hUeq]
          rw [htele (U - L), ← hUeq]
      _ = Real.log (Real.log (U : ℝ) / Real.log (L : ℝ)) := by
          have hUlog : 0 < Real.log (U : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < U by omega))
          rw [Real.log_div hUlog.ne' (by linarith only [hLlog])]
  have h18_nn : (0 : ℝ) ≤ 18 * (Real.log (2 * (U : ℝ))) ^ 2 / Real.sqrt (L : ℝ) := by positivity
  calc ∑ p ∈ (Finset.Icc (L + 1) U).filter Nat.Prime, (1 / (p : ℝ))
      ≤ ∑ n ∈ Finset.Icc (L + 1) U, vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) := hprime_le_vm
    _ = (∑ n ∈ Finset.Icc (L + 1) U, w n) +
          ((∑ n ∈ Finset.Icc (L + 1) U, vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ))) -
            ∑ n ∈ Finset.Icc (L + 1) U, w n) := by ring
    _ ≤ Real.log (Real.log (U : ℝ) / Real.log (L : ℝ)) +
          6 * C_ψ * (Real.log (2 * (U : ℝ))) ^ 2 / Real.sqrt (L : ℝ) := by
        exact add_le_add hmain_le hdiff_bd
    _ ≤ Real.log (Real.log (U : ℝ) / Real.log (L : ℝ)) +
          (6 * C_ψ + 18) * (Real.log (2 * (U : ℝ))) ^ 2 / Real.sqrt (L : ℝ) := by
        have : 6 * C_ψ * (Real.log (2 * (U : ℝ))) ^ 2 / Real.sqrt (L : ℝ) +
            18 * (Real.log (2 * (U : ℝ))) ^ 2 / Real.sqrt (L : ℝ) =
            (6 * C_ψ + 18) * (Real.log (2 * (U : ℝ))) ^ 2 / Real.sqrt (L : ℝ) := by ring
        linarith only [h18_nn, this]

/-- Mertens bound from `p = 2` up to `z₀ ≥ 3`:
`∑_{p ≤ z₀ prime} 1/p ≤ 5 * log (log z₀) + C_M0`. -/
theorem grh_mertens_upto_le :
    ∃ C_M0 : ℝ, 0 < C_M0 ∧ ∀ z₀ : ℕ, 3 ≤ z₀ →
      ∑ p ∈ (Finset.Icc 2 z₀).filter Nat.Prime, (1 / (p : ℝ)) ≤
        5 * Real.log (Real.log (z₀ : ℝ)) + C_M0 := by
  obtain ⟨C_M, hC_M, hM⟩ := grh_mertens_Icc_upper
  refine ⟨C_M + 20, by positivity, fun z₀ hz₀ => ?_⟩
  have hz_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (show 0 < z₀ by omega)
  have hlogz_ge1 : (1 : ℝ) ≤ Real.log (z₀ : ℝ) := by
    have h3 : Real.exp 1 ≤ (z₀ : ℝ) := by
      have : (3 : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast hz₀
      linarith only [this, Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le hz_pos).mpr h3
  have hlog2z_ge1 : (1 : ℝ) ≤ Real.log (2 * (z₀ : ℝ)) :=
    hlogz_ge1.trans (Real.log_le_log hz_pos (by linarith only [hz_pos]))
  set L : ℕ := min z₀ (⌈(Real.log (2 * (z₀ : ℝ))) ^ 4⌉₊ + 3)
  have hL3 : 3 ≤ L := by dsimp only [L]; omega
  have hLz : L ≤ z₀ := Nat.min_le_left _ _
  have hdisj : Disjoint ((Finset.Icc 2 L).filter Nat.Prime) ((Finset.Icc (L + 1) z₀).filter Nat.Prime) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1; omega
  have hunion : (Finset.Icc 2 z₀).filter Nat.Prime =
      (Finset.Icc 2 L).filter Nat.Prime ∪ (Finset.Icc (L + 1) z₀).filter Nat.Prime := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hpr⟩
      by_cases hle : p ≤ L
      · exact Or.inl ⟨⟨h1, hle⟩, hpr⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hpr⟩
    · rintro (⟨⟨h1, h2⟩, hpr⟩ | ⟨⟨h1, h2⟩, hpr⟩) <;> exact ⟨⟨by omega, by omega⟩, hpr⟩
  rw [hunion, Finset.sum_union hdisj]
  -- Bound head `[2, L]` trivially by `log L ≤ 4 * log(log z₀) + 10`
  have hhead_log : ∑ p ∈ (Finset.Icc 2 L).filter Nat.Prime, (1 / (p : ℝ)) ≤ Real.log (L : ℝ) := by
    calc ∑ p ∈ (Finset.Icc 2 L).filter Nat.Prime, (1 / (p : ℝ))
        ≤ ∑ n ∈ Finset.Icc 2 L, (1 / (n : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ ∑ n ∈ Finset.Icc 2 L, (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
          have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
            have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
            linarith only [hn2R]
          rw [hnm1, ← Real.log_div hn_pos.ne' hnm1_pos.ne']
          have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn_pos hnm1_pos)
          have h2 : 1 - ((n : ℝ) / ((n : ℝ) - 1))⁻¹ = 1 / (n : ℝ) := by
            field_simp [hn_pos.ne', hnm1_pos.ne']; ring
          linarith only [h1, h2]
      _ = Real.log (L : ℝ) := by
          have htele : ∀ K : ℕ,
              ∑ n ∈ Finset.Icc 2 (1 + K), (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) =
              Real.log ((1 + K : ℕ) : ℝ) := by
            intro K; induction K with
            | zero => simp
            | succ k ih =>
              have hI : Finset.Icc 2 (1 + (k + 1)) = insert (1 + k + 1) (Finset.Icc 2 (1 + k)) := by
                ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hI, Finset.sum_insert (by simp), ih]
              have hsub : 1 + k + 1 - 1 = 1 + k := by omega
              rw [hsub]; ring
          have hLeq : L = 1 + (L - 1) := by omega
          conv_lhs => rw [hLeq]
          rw [htele (L - 1), ← hLeq]
  have hlogL_le : Real.log (L : ℝ) ≤ 4 * Real.log (Real.log (z₀ : ℝ)) + 10 := by
    have hL_ub : (L : ℝ) ≤ 6 * (Real.log (2 * (z₀ : ℝ))) ^ 4 := by
      have h1 : (L : ℝ) ≤ ((⌈(Real.log (2 * (z₀ : ℝ))) ^ 4⌉₊ + 3 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.min_le_right z₀ (⌈(Real.log (2 * (z₀ : ℝ))) ^ 4⌉₊ + 3))
      have hceil : (⌈(Real.log (2 * (z₀ : ℝ))) ^ 4⌉₊ : ℝ) < (Real.log (2 * (z₀ : ℝ))) ^ 4 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hpow1 : (1 : ℝ) ≤ (Real.log (2 * (z₀ : ℝ))) ^ 4 := one_le_pow₀ hlog2z_ge1
      rw [Nat.cast_add, Nat.cast_ofNat] at h1
      linarith only [h1, hceil, hpow1]
    have hlog2z_le : Real.log (2 * (z₀ : ℝ)) ≤ 2 * Real.log (z₀ : ℝ) := by
      rw [Real.log_mul (by norm_num) hz_pos.ne']
      have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
      linarith only [hlog2, hlogz_ge1]
    have hL_ub2 : (L : ℝ) ≤ 96 * (Real.log (z₀ : ℝ)) ^ 4 := by
      have h4 := pow_le_pow_left₀ (by linarith only [hlog2z_ge1]) hlog2z_le 4
      linarith only [hL_ub, h4]
    have hlog96 : Real.log 96 ≤ 10 := by
      have h1 : (96 : ℝ) ≤ Real.exp 10 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have h3 : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h2 10
        rw [← Real.exp_nat_mul, mul_one] at h3
        norm_num at h3 ⊢
        linarith only [h3]
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr h1
    calc Real.log (L : ℝ)
        ≤ Real.log (96 * (Real.log (z₀ : ℝ)) ^ 4) :=
          Real.log_le_log (by exact_mod_cast (show 0 < L by omega)) hL_ub2
      _ = Real.log 96 + 4 * Real.log (Real.log (z₀ : ℝ)) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
      _ ≤ 4 * Real.log (Real.log (z₀ : ℝ)) + 10 := by linarith only [hlog96]
  have htail_bd : ∑ p ∈ (Finset.Icc (L + 1) z₀).filter Nat.Prime, (1 / (p : ℝ)) ≤
      Real.log (Real.log (z₀ : ℝ)) + C_M := by
    by_cases hEq : L = z₀
    · rw [hEq, Finset.Icc_eq_empty (by omega), Finset.filter_empty, Finset.sum_empty]
      have hll_nn : 0 ≤ Real.log (Real.log (z₀ : ℝ)) := Real.log_nonneg hlogz_ge1
      linarith only [hll_nn, hC_M]
    · have hL_eq : L = ⌈(Real.log (2 * (z₀ : ℝ))) ^ 4⌉₊ + 3 := by
        dsimp only [L] at hEq ⊢; omega
      have hL_ge : (Real.log (2 * (z₀ : ℝ))) ^ 4 ≤ (L : ℝ) := by
        rw [hL_eq]; push_cast
        linarith only [Nat.le_ceil ((Real.log (2 * (z₀ : ℝ))) ^ 4)]
      have hsqrt_ge : (Real.log (2 * (z₀ : ℝ))) ^ 2 ≤ Real.sqrt (L : ℝ) := by
        rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg L)]
        linarith only [hL_ge]
      have hratio : (Real.log (2 * (z₀ : ℝ))) ^ 2 / Real.sqrt (L : ℝ) ≤ 1 :=
        (div_le_one (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < L by omega)))).mpr hsqrt_ge
      have hlogL1 : (1 : ℝ) ≤ Real.log (L : ℝ) := by
        have h3 : Real.exp 1 ≤ (L : ℝ) := by
          have : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL3
          linarith only [this, Real.exp_one_lt_d9]
        exact (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < L by omega))).mpr h3
      have hlog_div : Real.log (Real.log (z₀ : ℝ) / Real.log (L : ℝ)) ≤ Real.log (Real.log (z₀ : ℝ)) := by
        apply Real.log_le_log (div_pos (by linarith only [hlogz_ge1]) (by linarith only [hlogL1]))
        exact div_le_self (by linarith only [hlogz_ge1]) hlogL1
      have hM_z := hM L z₀ hL3 hLz
      have herr : C_M * (Real.log (2 * (z₀ : ℝ))) ^ 2 / Real.sqrt (L : ℝ) ≤ C_M := by
        rw [mul_div_assoc]
        exact (mul_le_mul_of_nonneg_left hratio hC_M.le).trans_eq (mul_one C_M)
      linarith only [hM_z, hlog_div, herr]
  linarith only [hhead_log, hlogL_le, htail_bd]

/-! ### 2. Unified GRH character-sum bound for prime-fibered sequences -/

/-- Prime-factor count bound `ω(K) ≤ 2 log K + 1` for `1 ≤ K`. -/
theorem card_primeFactors_le (K : ℕ) (hK : 1 ≤ K) :
    (K.primeFactors.card : ℝ) ≤ 2 * Real.log (K : ℝ) + 1 := by
  have h2pow : 2 ^ K.primeFactors.card ≤ K := by
    have hprod : ∀ s : Finset ℕ, s ⊆ K.primeFactors → ∏ _p ∈ s, 2 ≤ ∏ p ∈ s, p := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert p s hp ih =>
        intro hsub
        rw [Finset.prod_insert hp, Finset.prod_insert hp]
        exact Nat.mul_le_mul
          (Nat.prime_of_mem_primeFactors (hsub (Finset.mem_insert_self p s))).two_le
          (ih (fun x hx => hsub (Finset.mem_insert_of_mem hx)))
    calc 2 ^ K.primeFactors.card = ∏ _p ∈ K.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ K.primeFactors, p := hprod K.primeFactors subset_rfl
      _ ≤ K := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd K)
  have hlog : (K.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (K : ℝ) := by
    have hcast : ((2 : ℝ) ^ K.primeFactors.card) ≤ (K : ℝ) := by exact_mod_cast h2pow
    have h1 := Real.log_le_log (by positivity) hcast
    rwa [Real.log_pow] at h1
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  nlinarith only [hlog, hl2]

/-- Unified GRH small-conductor bound for any prime-fibered sum:
if `β` is written over fibers `r ∈ R_set ⊆ Icc 1 (N / P₀)` with primes `p ∈ (L r, U r]`
(`2 ≤ L r`, `U r ≤ N / r`), then for every non-principal `χ` mod `f` and coprimality modulus `K ≥ 1`:
`‖∑ r, γ r * ∑_{p ∈ (L r, U r] prime, (r*p).Coprime K} χ(r*p)‖ ≤
  (2 * C_p * φ(f) * (log(2 f N))² + 2 log K + 1) * (N / √P₀)`. -/
theorem grh_prime_fiber_char_bound :
    ∃ C_pf : ℝ, 0 < C_pf ∧
      ∀ (f : ℕ) [NeZero f] (χ : DirichletCharacter ℂ f), χ ≠ 1 →
        ∀ (N P₀ K : ℕ), 2 ≤ N → 1 ≤ P₀ → P₀ ≤ N → 1 ≤ K →
          ∀ (R_set : Finset ℕ) (γ : ℕ → ℂ) (L U : ℕ → ℕ),
            R_set ⊆ Finset.Icc 1 (N / P₀) →
            (∀ r ∈ R_set, ‖γ r‖ ≤ 1) →
            (∀ r ∈ R_set, 2 ≤ L r ∧ U r ≤ N / r) →
            ‖∑ r ∈ R_set, γ r *
                ∑ p ∈ (Finset.Icc (L r + 1) (U r)).filter
                    (fun p : ℕ => p.Prime ∧ Nat.Coprime (r * p) K),
                  χ ((r * p : ℕ) : ZMod f)‖ ≤
              (C_pf * (Nat.totient f : ℝ) * (Real.log (2 * (f : ℝ) * (N : ℝ))) ^ 2 +
                2 * Real.log (K : ℝ) + 1) * ((N : ℝ) / Real.sqrt (P₀ : ℝ)) := by
  obtain ⟨C_p, hC_p, hchar⟩ := grh_prime_Icc_char_bound
  refine ⟨2 * C_p, by positivity, ?_⟩
  intro f _ χ hχ N P₀ K hN hP₀ hP₀N hK R_set γ L U hRsub hγ hLU
  have hf1 : 1 ≤ f := NeZero.pos f
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hP0_pos : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast (show 0 < P₀ by omega)
  -- Per-fiber bound
  have hfib : ∀ r ∈ R_set,
      ‖γ r * ∑ p ∈ (Finset.Icc (L r + 1) (U r)).filter
          (fun p : ℕ => p.Prime ∧ Nat.Coprime (r * p) K), χ ((r * p : ℕ) : ZMod f)‖ ≤
        C_p * (Nat.totient f : ℝ) * (Real.log (2 * (f : ℝ) * (N : ℝ))) ^ 2 *
          Real.sqrt ((N : ℝ) / (r : ℝ)) + (2 * Real.log (K : ℝ) + 1) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (hRsub hr)).1
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hL2 : 2 ≤ L r := (hLU r hr).1
    have hUr : U r ≤ N / r := (hLU r hr).2
    by_cases hLU_le : L r ≤ U r
    · by_cases hrK : Nat.Coprime r K
      · -- Split `Nat.Coprime (r * p) K ↔ ¬ p ∣ K` for prime `p`
        have hfilt_eq : (Finset.Icc (L r + 1) (U r)).filter
            (fun p : ℕ => p.Prime ∧ Nat.Coprime (r * p) K) =
            ((Finset.Icc (L r + 1) (U r)).filter Nat.Prime).filter (fun p : ℕ => ¬ p ∣ K) := by
          ext p; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hpI, hpr, hcop⟩
            exact ⟨⟨hpI, hpr⟩, hpr.coprime_iff_not_dvd.mp hcop.coprime_mul_left⟩
          · rintro ⟨⟨hpI, hpr⟩, hndvd⟩
            exact ⟨hpI, hpr, hrK.mul_left (hpr.coprime_iff_not_dvd.mpr hndvd)⟩
        have hmul_pull : ∑ p ∈ (Finset.Icc (L r + 1) (U r)).filter
              (fun p : ℕ => p.Prime ∧ Nat.Coprime (r * p) K), χ ((r * p : ℕ) : ZMod f) =
            χ (r : ZMod f) *
              ∑ p ∈ ((Finset.Icc (L r + 1) (U r)).filter Nat.Prime).filter (fun p : ℕ => ¬ p ∣ K),
                χ (p : ZMod f) := by
          rw [hfilt_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Nat.cast_mul, map_mul]
        rw [hmul_pull, norm_mul, norm_mul]
        have hpart : ∑ p ∈ (Finset.Icc (L r + 1) (U r)).filter Nat.Prime, χ (p : ZMod f) =
            (∑ p ∈ ((Finset.Icc (L r + 1) (U r)).filter Nat.Prime).filter (fun p : ℕ => ¬ p ∣ K),
              χ (p : ZMod f)) +
            (∑ p ∈ ((Finset.Icc (L r + 1) (U r)).filter Nat.Prime).filter (fun p : ℕ => p ∣ K),
              χ (p : ZMod f)) := by
          have h := Finset.sum_filter_add_sum_filter_not
            ((Finset.Icc (L r + 1) (U r)).filter Nat.Prime) (fun p : ℕ => p ∣ K)
            (fun p => χ (p : ZMod f))
          rw [add_comm] at h; exact h.symm
        have hsub_eq : ∑ p ∈ ((Finset.Icc (L r + 1) (U r)).filter Nat.Prime).filter (fun p : ℕ => ¬ p ∣ K),
              χ (p : ZMod f) =
            (∑ p ∈ (Finset.Icc (L r + 1) (U r)).filter Nat.Prime, χ (p : ZMod f)) -
            (∑ p ∈ ((Finset.Icc (L r + 1) (U r)).filter Nat.Prime).filter (fun p : ℕ => p ∣ K),
              χ (p : ZMod f)) := eq_sub_of_add_eq hpart.symm
        have hbad : ‖∑ p ∈ ((Finset.Icc (L r + 1) (U r)).filter Nat.Prime).filter (fun p : ℕ => p ∣ K),
              χ (p : ZMod f)‖ ≤ 2 * Real.log (K : ℝ) + 1 := by
          have hsubK : ((Finset.Icc (L r + 1) (U r)).filter Nat.Prime).filter (fun p : ℕ => p ∣ K) ⊆
              K.primeFactors := by
            intro p hp
            obtain ⟨hp1, hpd⟩ := Finset.mem_filter.mp hp
            exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hp1).2, hpd, by omega⟩
          calc ‖∑ p ∈ ((Finset.Icc (L r + 1) (U r)).filter Nat.Prime).filter (fun p : ℕ => p ∣ K),
                  χ (p : ZMod f)‖
              ≤ ∑ p ∈ ((Finset.Icc (L r + 1) (U r)).filter Nat.Prime).filter (fun p : ℕ => p ∣ K),
                  ‖χ (p : ZMod f)‖ := norm_sum_le _ _
            _ ≤ ∑ _p ∈ ((Finset.Icc (L r + 1) (U r)).filter Nat.Prime).filter (fun p : ℕ => p ∣ K),
                  (1 : ℝ) := Finset.sum_le_sum fun p _ => χ.norm_le_one _
            _ = ((((Finset.Icc (L r + 1) (U r)).filter Nat.Prime).filter (fun p : ℕ => p ∣ K)).card : ℝ) := by simp
            _ ≤ (K.primeFactors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsubK
            _ ≤ 2 * Real.log (K : ℝ) + 1 := card_primeFactors_le K hK
        have hgood := hchar f χ (L r) (U r) hχ hL2 hLU_le
        have hUr_le_N : U r ≤ N := hUr.trans (Nat.div_le_self N r)
        have hUr_le_div : (U r : ℝ) ≤ (N : ℝ) / (r : ℝ) := by
          rw [le_div_iff₀ hr_pos]
          have : U r * r ≤ N := (Nat.mul_le_mul_right r hUr).trans (Nat.div_mul_le_self N r)
          exact_mod_cast this
        have hlog_le : (Real.log (2 * (f : ℝ) * (U r : ℝ))) ^ 2 ≤
            (Real.log (2 * (f : ℝ) * (N : ℝ))) ^ 2 := by
          have hlnn : 0 ≤ Real.log (2 * (f : ℝ) * (U r : ℝ)) :=
            Real.log_nonneg (by
              have : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf1
              have : (2 : ℝ) ≤ (U r : ℝ) := by exact_mod_cast (show 2 ≤ U r by omega)
              nlinarith only [‹(1 : ℝ) ≤ (f : ℝ)›, ‹(2 : ℝ) ≤ (U r : ℝ)›])
          exact pow_le_pow_left₀ hlnn (Real.log_le_log
            (by exact_mod_cast Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (by omega : 0 < f)) (by omega : 0 < U r)) (by
            have hfnn : (0 : ℝ) ≤ (f : ℝ) := Nat.cast_nonneg f
            have hUN : (U r : ℝ) ≤ (N : ℝ) := by exact_mod_cast hUr_le_N
            nlinarith only [hfnn, hUN])) 2
        have hgood2 : ‖∑ p ∈ (Finset.Icc (L r + 1) (U r)).filter Nat.Prime, χ (p : ZMod f)‖ ≤
            C_p * (Nat.totient f : ℝ) * (Real.log (2 * (f : ℝ) * (N : ℝ))) ^ 2 *
              Real.sqrt ((N : ℝ) / (r : ℝ)) := by
          refine hgood.trans ?_
          have h1 : Real.sqrt (U r : ℝ) ≤ Real.sqrt ((N : ℝ) / (r : ℝ)) := Real.sqrt_le_sqrt hUr_le_div
          have h2 : C_p * (Nat.totient f : ℝ) * Real.sqrt (U r : ℝ) ≤
              C_p * (Nat.totient f : ℝ) * Real.sqrt ((N : ℝ) / (r : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          calc C_p * (Nat.totient f : ℝ) * Real.sqrt (U r : ℝ) * (Real.log (2 * (f : ℝ) * (U r : ℝ))) ^ 2
              ≤ C_p * (Nat.totient f : ℝ) * Real.sqrt ((N : ℝ) / (r : ℝ)) *
                  (Real.log (2 * (f : ℝ) * (N : ℝ))) ^ 2 :=
                mul_le_mul h2 hlog_le (sq_nonneg _) (by positivity)
            _ = _ := by ring
        have htri : ‖∑ p ∈ ((Finset.Icc (L r + 1) (U r)).filter Nat.Prime).filter (fun p : ℕ => ¬ p ∣ K),
              χ (p : ZMod f)‖ ≤
            C_p * (Nat.totient f : ℝ) * (Real.log (2 * (f : ℝ) * (N : ℝ))) ^ 2 *
              Real.sqrt ((N : ℝ) / (r : ℝ)) + (2 * Real.log (K : ℝ) + 1) := by
          rw [hsub_eq]
          exact (norm_sub_le _ _).trans (add_le_add hgood2 hbad)
        have hcoef : ‖γ r‖ * ‖χ (r : ZMod f)‖ ≤ 1 := by
          have h1 := mul_le_mul (hγ r hr) (χ.norm_le_one (r : ZMod f)) (norm_nonneg _) zero_le_one
          linarith only [h1]
        calc ‖γ r‖ * (‖χ (r : ZMod f)‖ * ‖∑ p ∈ ((Finset.Icc (L r + 1) (U r)).filter Nat.Prime).filter
                (fun p : ℕ => ¬ p ∣ K), χ (p : ZMod f)‖)
            = (‖γ r‖ * ‖χ (r : ZMod f)‖) * ‖∑ p ∈ ((Finset.Icc (L r + 1) (U r)).filter Nat.Prime).filter
                (fun p : ℕ => ¬ p ∣ K), χ (p : ZMod f)‖ := by ring
          _ ≤ 1 * (C_p * (Nat.totient f : ℝ) * (Real.log (2 * (f : ℝ) * (N : ℝ))) ^ 2 *
                Real.sqrt ((N : ℝ) / (r : ℝ)) + (2 * Real.log (K : ℝ) + 1)) :=
              mul_le_mul hcoef htri (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
      · -- `¬ Nat.Coprime r K`, so filter is empty
        have hemp : (Finset.Icc (L r + 1) (U r)).filter
            (fun p : ℕ => p.Prime ∧ Nat.Coprime (r * p) K) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro p _ ⟨_, hcop⟩
          exact hrK hcop.coprime_mul_right
        rw [hemp, Finset.sum_empty, mul_zero, norm_zero]
        have hlogK_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK)
        positivity
    · have hemp : Finset.Icc (L r + 1) (U r) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.filter_empty, Finset.sum_empty, mul_zero, norm_zero]
      have hlogK_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK)
      positivity
  -- Sum over `r ∈ R_set ⊆ Icc 1 (N / P₀)`
  have hKdiv_le : ((N / P₀ : ℕ) : ℝ) ≤ (N : ℝ) / (P₀ : ℝ) := by
    rw [le_div_iff₀ hP0_pos]; exact_mod_cast Nat.div_mul_le_self N P₀
  have hsum_sqrt : ∑ r ∈ R_set, Real.sqrt ((N : ℝ) / (r : ℝ)) ≤ 2 * (N : ℝ) / Real.sqrt (P₀ : ℝ) := by
    calc ∑ r ∈ R_set, Real.sqrt ((N : ℝ) / (r : ℝ))
        ≤ ∑ r ∈ Finset.Icc 1 (N / P₀), Real.sqrt ((N : ℝ) / (r : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hRsub (fun _ _ _ => Real.sqrt_nonneg _)
      _ = Real.sqrt (N : ℝ) * ∑ r ∈ Finset.Icc 1 (N / P₀), (1 / Real.sqrt (r : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
          rw [Real.sqrt_div hN_pos.le]; ring
      _ ≤ Real.sqrt (N : ℝ) * (2 * Real.sqrt ((N / P₀ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sqrt_Icc_le (N / P₀)) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (N : ℝ) * (2 * Real.sqrt ((N : ℝ) / (P₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hKdiv_le) (by norm_num)) (Real.sqrt_nonneg _)
      _ = 2 * (N : ℝ) / Real.sqrt (P₀ : ℝ) := by
          rw [Real.sqrt_div hN_pos.le]
          have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
          have hsP : 0 < Real.sqrt (P₀ : ℝ) := Real.sqrt_pos.mpr hP0_pos
          field_simp [hsP.ne']; nlinarith only [hsq]
  have hcard_R : (R_set.card : ℝ) ≤ (N : ℝ) / Real.sqrt (P₀ : ℝ) := by
    have h1 : R_set.card ≤ N / P₀ := by
      simpa using Finset.card_le_card hRsub
    have h2 : (R_set.card : ℝ) ≤ (N : ℝ) / (P₀ : ℝ) := (by exact_mod_cast h1 : (R_set.card : ℝ) ≤ ((N / P₀ : ℕ) : ℝ)).trans hKdiv_le
    have hsqrt_le : Real.sqrt (P₀ : ℝ) ≤ (P₀ : ℝ) := by
      have hP1 : (1 : ℝ) ≤ (P₀ : ℝ) := by exact_mod_cast hP₀
      have hsq : Real.sqrt (P₀ : ℝ) ^ 2 ≤ (P₀ : ℝ) ^ 2 := by
        rw [Real.sq_sqrt hP0_pos.le]; nlinarith only [hP1]
      exact le_of_sq_le_sq hsq hP0_pos.le
    exact h2.trans (div_le_div_of_nonneg_left hN_pos.le (Real.sqrt_pos.mpr hP0_pos) hsqrt_le)
  have hlogK_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK)
  calc ‖∑ r ∈ R_set, γ r * ∑ p ∈ (Finset.Icc (L r + 1) (U r)).filter
          (fun p : ℕ => p.Prime ∧ Nat.Coprime (r * p) K), χ ((r * p : ℕ) : ZMod f)‖
      ≤ ∑ r ∈ R_set, ‖γ r * ∑ p ∈ (Finset.Icc (L r + 1) (U r)).filter
          (fun p : ℕ => p.Prime ∧ Nat.Coprime (r * p) K), χ ((r * p : ℕ) : ZMod f)‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ R_set, (C_p * (Nat.totient f : ℝ) * (Real.log (2 * (f : ℝ) * (N : ℝ))) ^ 2 *
          Real.sqrt ((N : ℝ) / (r : ℝ)) + (2 * Real.log (K : ℝ) + 1)) := Finset.sum_le_sum hfib
    _ = C_p * (Nat.totient f : ℝ) * (Real.log (2 * (f : ℝ) * (N : ℝ))) ^ 2 *
          (∑ r ∈ R_set, Real.sqrt ((N : ℝ) / (r : ℝ))) +
          (R_set.card : ℝ) * (2 * Real.log (K : ℝ) + 1) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ C_p * (Nat.totient f : ℝ) * (Real.log (2 * (f : ℝ) * (N : ℝ))) ^ 2 *
          (2 * (N : ℝ) / Real.sqrt (P₀ : ℝ)) +
          ((N : ℝ) / Real.sqrt (P₀ : ℝ)) * (2 * Real.log (K : ℝ) + 1) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hsum_sqrt (by positivity))
          (mul_le_mul_of_nonneg_right hcard_R (by linarith only [hlogK_nn]))
    _ = (2 * C_p * (Nat.totient f : ℝ) * (Real.log (2 * (f : ℝ) * (N : ℝ))) ^ 2 +
          2 * Real.log (K : ℝ) + 1) * ((N : ℝ) / Real.sqrt (P₀ : ℝ)) := by ring

/-! ### 5. Pointwise `Icc` AP discrepancy and GRH prime lower bound for small `q` -/

/-- Pointwise `Icc 1 N` AP discrepancy is at most `1` for every `q ≥ 1` and coprime `a`. -/
theorem ap_discrepancy_Icc_one_pointwise (N q : ℕ) (a : ℤ) (hq : 1 ≤ q)
    (_ha : Nat.Coprime (Int.natAbs a) q) :
    |(((Finset.Icc 1 N).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
      (((Finset.Icc 1 N).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) /
        (Nat.totient q : ℝ)| ≤ 1 := by
  have : NeZero q := ⟨by omega⟩
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hinj_short : ∀ a₀ b₀ : ℕ, b₀ < a₀ + q →
      Set.InjOn (fun n : ℕ => (n : ZMod q)) (Finset.Icc a₀ b₀ : Set ℕ) := by
    intro a₀ b₀ hlen x hx y hy hEq
    have hx' := Finset.mem_Icc.mp hx
    have hy' := Finset.mem_Icc.mp hy
    have hdvd : (q : ℤ) ∣ ((x : ℤ) - (y : ℤ)) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub (y : ℤ) (x : ℤ) q).mp (by simpa using hEq.symm)
    have hzero : (x : ℤ) - (y : ℤ) = 0 := by
      by_contra hne
      have hpos : 0 < ((x : ℤ) - (y : ℤ)).natAbs := Int.natAbs_pos.mpr hne
      have hle : q ≤ ((x : ℤ) - (y : ℤ)).natAbs := Nat.le_of_dvd hpos (Int.natCast_dvd.mp hdvd)
      omega
    omega
  have hcard_u : ((Finset.univ : Finset (ZMod q)).filter IsUnit).card = Nat.totient q := by
    rw [← ZMod.card_units_eq_totient]
    symm
    refine Finset.card_bij (fun (u : (ZMod q)ˣ) _ => (u : ZMod q))
      (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩)
      (fun _ _ _ _ h => Units.ext h)
      (fun x hx => ⟨(Finset.mem_filter.mp hx).2.unit, Finset.mem_univ _,
        (Finset.mem_filter.mp hx).2.unit_spec⟩)
  have hblock : ∀ t : ℕ,
      ((Finset.Icc (q * t + 1) (q * (t + 1))).filter
        (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card = 1 ∧
      ((Finset.Icc (q * t + 1) (q * (t + 1))).filter
        (fun n : ℕ => Nat.Coprime n q)).card = Nat.totient q := by
    intro t
    set B := Finset.Icc (q * t + 1) (q * (t + 1))
    have hinj := hinj_short (q * t + 1) (q * (t + 1)) (by nlinarith)
    have hBcard : B.card = q := by
      simp only [B, Nat.card_Icc]
      have hmul : q * (t + 1) = q * t + q := by ring
      omega
    have himg : B.image (fun n : ℕ => (n : ZMod q)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj, hBcard, ZMod.card])
    constructor
    · obtain ⟨n₀, hn₀B, hn₀Eq⟩ := Finset.mem_image.mp (himg.symm ▸ Finset.mem_univ (a : ZMod q))
      have hfilt : B.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)) = {n₀} := by
        ext n; simp only [Finset.mem_filter, Finset.mem_singleton, int_dvd_sub_iff_zmod_eq]
        exact ⟨fun ⟨hnB, hnz⟩ => hinj hnB hn₀B (hnz.trans hn₀Eq.symm), fun h => h ▸ ⟨hn₀B, hn₀Eq⟩⟩
      rw [hfilt, Finset.card_singleton]
    · have hu : (B.filter (fun n : ℕ => Nat.Coprime n q)).image (fun n : ℕ => (n : ZMod q)) =
          (Finset.univ : Finset (ZMod q)).filter IsUnit := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨n, ⟨_, hcop⟩, rfl⟩; exact (ZMod.isUnit_iff_coprime n q).mpr hcop
        · intro hx
          obtain ⟨n, hnB, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ Finset.mem_univ x)
          exact ⟨n, ⟨hnB, (ZMod.isUnit_iff_coprime n q).mp hx⟩, rfl⟩
      rw [← hcard_u, ← hu, Finset.card_image_of_injOn (hinj.mono (fun x hx => (Finset.mem_filter.mp hx).1))]
  set K := N / q
  have hpref : ∀ k : ℕ,
      ((Finset.Icc 1 (q * k)).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card = k ∧
      ((Finset.Icc 1 (q * k)).filter (fun n : ℕ => Nat.Coprime n q)).card = k * Nat.totient q := by
    intro k; induction k with
    | zero => simp
    | succ m ih =>
      have hdisj : Disjoint (Finset.Icc 1 (q * m)) (Finset.Icc (q * m + 1) (q * (m + 1))) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have := (Finset.mem_Icc.mp hx1).2; have := (Finset.mem_Icc.mp hx2).1; omega
      have hu : Finset.Icc 1 (q * (m + 1)) =
          Finset.Icc 1 (q * m) ∪ Finset.Icc (q * m + 1) (q * (m + 1)) := by
        ext x; simp only [Finset.mem_union, Finset.mem_Icc]
        have hmul : q * (m + 1) = q * m + q := by ring
        omega
      have hb := hblock m
      constructor
      · rw [hu, Finset.filter_union, Finset.card_union_of_disjoint
          (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ih.1, hb.1]
      · rw [hu, Finset.filter_union, Finset.card_union_of_disjoint
          (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ih.2, hb.2]; ring
  set T := Finset.Icc (q * K + 1) N
  have hqK_le : q * K ≤ N := Nat.mul_div_le N q
  have hN_lt : N < q * K + q := by
    have h1 := Nat.lt_mul_div_succ N (by omega : 0 < q)
    have h2 : q * (K + 1) = q * K + q := by ring
    omega
  have hdisjT : Disjoint (Finset.Icc 1 (q * K)) T := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have := (Finset.mem_Icc.mp hx1).2; have := (Finset.mem_Icc.mp hx2).1; omega
  have huT : Finset.Icc 1 N = Finset.Icc 1 (q * K) ∪ T := by
    ext x; simp only [T, Finset.mem_union, Finset.mem_Icc]; omega
  have hs1 : ((Finset.Icc 1 N).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card =
      K + (T.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card := by
    rw [huT, Finset.filter_union, Finset.card_union_of_disjoint
      (hdisjT.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), (hpref K).1]
  have hs2 : ((Finset.Icc 1 N).filter (fun n : ℕ => Nat.Coprime n q)).card =
      K * Nat.totient q + (T.filter (fun n : ℕ => Nat.Coprime n q)).card := by
    rw [huT, Finset.filter_union, Finset.card_union_of_disjoint
      (hdisjT.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), (hpref K).2]
  have hdiff : (((Finset.Icc 1 N).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
      (((Finset.Icc 1 N).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ) =
      ((T.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
      ((T.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ) := by
    rw [hs1, hs2]; push_cast; field_simp [hphi_pos.ne']; ring
  rw [hdiff]
  have hinjT := hinj_short (q * K + 1) N (by omega)
  have hT1 : (T.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    have hxz := (int_dvd_sub_iff_zmod_eq q x a).mp (Finset.mem_filter.mp hx).2
    have hyz := (int_dvd_sub_iff_zmod_eq q y a).mp (Finset.mem_filter.mp hy).2
    exact hinjT (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 (hxz.trans hyz.symm)
  have hT2 : (T.filter (fun n : ℕ => Nat.Coprime n q)).card ≤ Nat.totient q := by
    have hsub : (T.filter (fun n : ℕ => Nat.Coprime n q)).image (fun n : ℕ => (n : ZMod q)) ⊆
        (Finset.univ : Finset (ZMod q)).filter IsUnit := by
      intro x hx; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (ZMod.isUnit_iff_coprime n q).mpr (Finset.mem_filter.mp hn).2⟩
    rw [← hcard_u, ← Finset.card_image_of_injOn (hinjT.mono (fun x hx => (Finset.mem_filter.mp hx).1))]
    exact Finset.card_le_card hsub
  have hu1 : ((T.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) ≤ 1 := by exact_mod_cast hT1
  have hu2 : ((T.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ) ≤ 1 :=
    (div_le_one hphi_pos).mpr (by exact_mod_cast hT2)
  have hnn1 : (0 : ℝ) ≤ ((T.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) := Nat.cast_nonneg _
  have hnn2 : (0 : ℝ) ≤ ((T.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ) := by positivity
  rw [abs_le]; constructor <;> linarith only [hu1, hu2, hnn1, hnn2]

/-- Pointwise `Icc (L + 1) U` AP discrepancy is at most `2` for every `q ≥ 1`, coprime `a`. -/
theorem ap_discrepancy_Icc_pointwise (L U q : ℕ) (a : ℤ) (hq : 1 ≤ q)
    (ha : Nat.Coprime (Int.natAbs a) q) :
    |(((Finset.Icc (L + 1) U).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
      (((Finset.Icc (L + 1) U).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) /
        (Nat.totient q : ℝ)| ≤ 2 := by
  by_cases hLU : L ≤ U
  · have hdisj : Disjoint (Finset.Icc 1 L) (Finset.Icc (L + 1) U) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have := (Finset.mem_Icc.mp hx1).2; have := (Finset.mem_Icc.mp hx2).1; omega
    have hu : Finset.Icc 1 U = Finset.Icc 1 L ∪ Finset.Icc (L + 1) U := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hsplit : ∀ (P : ℕ → Prop) [DecidablePred P],
        (((Finset.Icc (L + 1) U).filter P).card : ℝ) =
          (((Finset.Icc 1 U).filter P).card : ℝ) - (((Finset.Icc 1 L).filter P).card : ℝ) := by
      intro P _
      have hc : ((Finset.Icc 1 U).filter P).card =
          ((Finset.Icc 1 L).filter P).card + ((Finset.Icc (L + 1) U).filter P).card := by
        rw [hu, Finset.filter_union, Finset.card_union_of_disjoint
          (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      have hcr : (((Finset.Icc 1 U).filter P).card : ℝ) =
          (((Finset.Icc 1 L).filter P).card : ℝ) + (((Finset.Icc (L + 1) U).filter P).card : ℝ) := by
        exact_mod_cast hc
      linarith only [hcr]
    rw [hsplit (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)), hsplit (fun n : ℕ => Nat.Coprime n q)]
    have hrew : ((((Finset.Icc 1 U).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
        (((Finset.Icc 1 L).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ)) -
        ((((Finset.Icc 1 U).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) -
        (((Finset.Icc 1 L).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ)) / (Nat.totient q : ℝ) =
        ((((Finset.Icc 1 U).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
          (((Finset.Icc 1 U).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ)) -
        ((((Finset.Icc 1 L).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
          (((Finset.Icc 1 L).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ)) := by ring
    rw [hrew]
    have hU := ap_discrepancy_Icc_one_pointwise U q a hq ha
    have hL := ap_discrepancy_Icc_one_pointwise L q a hq ha
    have htri := abs_sub
      ((((Finset.Icc 1 U).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
        (((Finset.Icc 1 U).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ))
      ((((Finset.Icc 1 L).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
        (((Finset.Icc 1 L).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ))
    linarith only [htri, hU, hL]
  · have hemp : Finset.Icc (L + 1) U = ∅ := Finset.Icc_eq_empty (by omega)
    simp only [hemp, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, zero_div, sub_zero, abs_zero]
    norm_num

/-- Scaled `Icc (L + 1) U` AP discrepancy for a fixed multiplier `d ≥ 1`:
`|#{k ∈ (L, U] : q ∣ (d*k - a)} - (1/φ(q)) #{k ∈ (L, U] : (d*k, q) = 1}| ≤ 2`. -/
theorem ap_discrepancy_Icc_mul_pointwise (d L U q : ℕ) (a : ℤ) (hq : 1 ≤ q)
    (ha : Nat.Coprime (Int.natAbs a) q) :
    |(((Finset.Icc (L + 1) U).filter (fun k : ℕ => (q : ℤ) ∣ (((d * k : ℕ) : ℤ) - a))).card : ℝ) -
      (((Finset.Icc (L + 1) U).filter (fun k : ℕ => Nat.Coprime (d * k) q)).card : ℝ) /
        (Nat.totient q : ℝ)| ≤ 2 := by
  have : NeZero q := ⟨by omega⟩
  by_cases hdq : Nat.Coprime d q
  · have hdU : IsUnit (d : ZMod q) := (ZMod.isUnit_iff_coprime d q).mpr hdq
    have haU : IsUnit (a : ZMod q) := isUnit_intCast_zmod_of_coprime ha.symm
    have hdInvU : IsUnit ((d : ZMod q)⁻¹) := isUnit_of_dvd_one ⟨(d : ZMod q), (ZMod.inv_mul_of_unit _ hdU).symm⟩
    set b : ℕ := ((a : ZMod q) * (d : ZMod q)⁻¹).val
    have hb_cast : (b : ZMod q) = (a : ZMod q) * (d : ZMod q)⁻¹ := ZMod.natCast_zmod_val _
    have hbcop : Nat.Coprime (Int.natAbs (b : ℤ)) q := by
      simpa using (ZMod.isUnit_iff_coprime b q).mp (hb_cast ▸ haU.mul hdInvU)
    have hf1 : (Finset.Icc (L + 1) U).filter (fun k : ℕ => (q : ℤ) ∣ (((d * k : ℕ) : ℤ) - a)) =
        (Finset.Icc (L + 1) U).filter (fun k : ℕ => (q : ℤ) ∣ ((k : ℤ) - (b : ℤ))) := by
      ext k; simp only [Finset.mem_filter, int_dvd_sub_iff_zmod_eq]
      refine and_congr_right fun _ => ?_
      rw [Nat.cast_mul, Int.cast_natCast, hb_cast]
      constructor
      · intro h
        calc (k : ZMod q) = ((d : ZMod q) * (k : ZMod q)) * (d : ZMod q)⁻¹ := by
              rw [mul_comm (d : ZMod q), mul_assoc, ZMod.mul_inv_of_unit _ hdU, mul_one]
          _ = (a : ZMod q) * (d : ZMod q)⁻¹ := by rw [h]
      · intro h
        rw [h, mul_comm (a : ZMod q), ← mul_assoc, ZMod.mul_inv_of_unit _ hdU, one_mul]
    have hf2 : (Finset.Icc (L + 1) U).filter (fun k : ℕ => Nat.Coprime (d * k) q) =
        (Finset.Icc (L + 1) U).filter (fun k : ℕ => Nat.Coprime k q) := by
      ext k; simp only [Finset.mem_filter]
      exact and_congr_right fun _ => ⟨fun h => h.coprime_mul_left, fun h => hdq.mul_left h⟩
    rw [hf1, hf2]
    exact ap_discrepancy_Icc_pointwise L U q (b : ℤ) hq hbcop
  · have he1 : (Finset.Icc (L + 1) U).filter (fun k : ℕ => (q : ℤ) ∣ (((d * k : ℕ) : ℤ) - a)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro k _ h
      have hzeq := (int_dvd_sub_iff_zmod_eq q (d * k) a).mp h
      have hunit : IsUnit ((d : ZMod q) * (k : ZMod q)) := by
        rw [← Nat.cast_mul, hzeq]; exact isUnit_intCast_zmod_of_coprime ha.symm
      exact hdq ((ZMod.isUnit_iff_coprime d q).mp (isUnit_of_mul_isUnit_left hunit))
    have he2 : (Finset.Icc (L + 1) U).filter (fun k : ℕ => Nat.Coprime (d * k) q) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro k _ h; exact hdq h.coprime_mul_right
    rw [he1, he2]
    simp only [Finset.card_empty, Nat.cast_zero, zero_div, sub_zero, abs_zero]
    norm_num

/-- GRH prime AP lower bound for all small moduli `1 ≤ q ≤ x^(1/2 - 1/100)` with ZERO exceptions! -/
theorem grh_small_q_prime_lower :
    ∃ x₀ : ℝ, 100 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ q ∈ Finset.Icc 1 ⌊x ^ (((1 : ℝ) / 2) - (1 : ℝ) / 100)⌋₊,
        ∀ (a : ℤ), Nat.Coprime (Int.natAbs a) q →
          (1 / 2 : ℝ) * x / ((Nat.totient q : ℝ) * Real.log x) ≤
            (((Finset.Icc 1 ⌊x⌋₊).filter
              (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a))).card : ℝ) := by
  obtain ⟨C_p, hC_p, hAP⟩ := grh_prime_Icc_ap_error
  obtain ⟨C_pi, hC_pi, hPI⟩ := grh_pi_Icc_bounds
  -- Choose `x₀` large enough that `(C_p + C_pi + 10) * (log(2 x²))³ ≤ 0.2 * x^(1/100)` and `√x ≥ 100`
  have htend : Filter.Tendsto (fun x : ℝ =>
      (C_p + C_pi + 10) * (Real.log (2 * x ^ 2)) ^ 3 / x ^ ((1 : ℝ) / 100))
      Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ 3 / x ^ ((1 : ℝ) / 100))
        Filter.atTop (nhds 0) := by
      have h1 := isLittleO_log_rpow_rpow_atTop (3 : ℝ) (by norm_num : (0 : ℝ) < (1 : ℝ) / 100)
      have h2 := h1.tendsto_div_nhds_zero
      refine h2.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x _
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hbound : ∀ᶠ x : ℝ in Filter.atTop,
        0 ≤ (C_p + C_pi + 10) * (Real.log (2 * x ^ 2)) ^ 3 / x ^ ((1 : ℝ) / 100) ∧
        (C_p + C_pi + 10) * (Real.log (2 * x ^ 2)) ^ 3 / x ^ ((1 : ℝ) / 100) ≤
          (27 * (C_p + C_pi + 10)) * ((Real.log x) ^ 3 / x ^ ((1 : ℝ) / 100)) := by
      filter_upwards [Filter.eventually_ge_atTop (10 : ℝ)] with x hx
      have hlogx : (1 : ℝ) ≤ Real.log x := by
        have : Real.exp 1 ≤ x := by linarith only [hx, Real.exp_one_lt_d9]
        exact (Real.le_log_iff_exp_le (by positivity)).mpr this
      have hlog2x : Real.log (2 * x ^ 2) ≤ 3 * Real.log x := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
        push_cast; linarith only [hlog2, hlogx]
      have hnn : 0 ≤ Real.log (2 * x ^ 2) := Real.log_nonneg (by nlinarith only [hx])
      have hcub : (Real.log (2 * x ^ 2)) ^ 3 ≤ 27 * (Real.log x) ^ 3 := by
        have h3 := pow_le_pow_left₀ hnn hlog2x 3
        linarith only [h3]
      have hxp : 0 < x ^ ((1 : ℝ) / 100) := Real.rpow_pos_of_pos (by positivity) _
      refine ⟨by positivity, ?_⟩
      calc (C_p + C_pi + 10) * (Real.log (2 * x ^ 2)) ^ 3 / x ^ ((1 : ℝ) / 100)
          ≤ (C_p + C_pi + 10) * (27 * (Real.log x) ^ 3) / x ^ ((1 : ℝ) / 100) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcub (by linarith only [hC_p, hC_pi])) hxp.le
        _ = (27 * (C_p + C_pi + 10)) * ((Real.log x) ^ 3 / x ^ ((1 : ℝ) / 100)) := by ring
    have hmul : Filter.Tendsto (fun x : ℝ => (27 * (C_p + C_pi + 10)) * ((Real.log x) ^ 3 / x ^ ((1 : ℝ) / 100)))
        Filter.atTop (nhds 0) := by
      simpa using hsub.const_mul (27 * (C_p + C_pi + 10))
    exact squeeze_zero' (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2) hmul
  have hev := (Metric.tendsto_atTop.mp htend) (1 / 10) (by norm_num)
  obtain ⟨X₁, hX₁⟩ := hev
  refine ⟨max (max X₁ 10000) (Real.exp 20), by
    have h1 : (10000 : ℝ) ≤ max X₁ 10000 := le_max_right X₁ 10000
    have h2 : max X₁ 10000 ≤ max (max X₁ 10000) (Real.exp 20) := le_max_left _ _
    linarith only [h1, h2], ?_⟩
  intro x hx q hq a ha
  have hx10 : 10000 ≤ x := le_trans (le_trans (le_max_right X₁ 10000) (le_max_left _ _)) hx
  have hxX1 : X₁ ≤ x := le_trans (le_trans (le_max_left X₁ 10000) (le_max_left _ _)) hx
  have hxe20 : Real.exp 20 ≤ x := le_trans (le_max_right _ _) hx
  have hlogx_ge : (20 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le (by positivity)).mpr hxe20
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  have hq_le : (q : ℝ) ≤ x ^ (((1 : ℝ) / 2) - (1 : ℝ) / 100) :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans (Nat.floor_le (by positivity))
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
  have hphi_le : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  set L : ℕ := ⌊Real.sqrt x⌋₊
  set U : ℕ := ⌊x⌋₊
  have hL2 : 2 ≤ L := Nat.le_floor (by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; linarith only [hx10])
  have hLU : L ≤ U := Nat.floor_mono (by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith only [hx10])
  have hU_le_x : (U : ℝ) ≤ x := Nat.floor_le (by positivity)
  have hL_le_sq : (L : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
  -- Convert `a : ℤ` to `b : ℕ := (a % (q : ℤ)).toNat`
  set b : ℕ := (a % (q : ℤ)).toNat
  have hb_cast : (b : ℤ) = a % (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg a (by omega))
  have hbcop : Nat.Coprime b q := by
    have ha_mod : IsCoprime (a % (q : ℤ)) (q : ℤ) := by
      have haZ : IsCoprime a (q : ℤ) := by
        have h1 : IsCoprime (a.natAbs : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr ha
        rcases Int.natAbs_eq a with hpos | hneg
        · rwa [← hpos] at h1
        · obtain ⟨u, v, huv⟩ := h1
          exact ⟨-u, v, by linear_combination huv - u * hneg⟩
      have hmod : a = (q : ℤ) * (a / (q : ℤ)) + a % (q : ℤ) := (Int.mul_ediv_add_emod a (q : ℤ)).symm
      obtain ⟨u, v, huv⟩ := haZ
      exact ⟨u, v + u * (a / (q : ℤ)), by linear_combination huv - u * hmod⟩
    rw [← hb_cast] at ha_mod
    exact Nat.isCoprime_iff_coprime.mp ha_mod
  have hfilt_sub : (Finset.Icc (L + 1) U).filter (fun p : ℕ => p.Prime ∧ p % q = b % q) ⊆
      (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a)) := by
    intro p hp
    obtain ⟨hpI, hpr, hmod⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hpI).1; omega, (Finset.mem_Icc.mp hpI).2⟩,
      hpr, ?_⟩
    have : NeZero q := ⟨by omega⟩
    rw [int_dvd_sub_iff_zmod_eq]
    have hpz : (p : ZMod q) = (b : ZMod q) := (ZMod.natCast_eq_natCast_iff' p b q).mpr hmod
    rw [hpz, ← Int.cast_natCast b, hb_cast, ZMod.intCast_mod]
  have hcard_ge : (((Finset.Icc (L + 1) U).filter (fun p : ℕ => p.Prime ∧ p % q = b % q)).card : ℝ) ≤
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hfilt_sub
  have hap := (abs_le.mp (hAP q b L U hq1 hbcop hL2 hLU)).1
  have hpi := (hPI L U hL2 hLU).1
  -- Lower bound `(U - L) / log U ≥ 0.9 * x / log x`
  have hUL : (9 / 10 : ℝ) * x ≤ (U : ℝ) - (L : ℝ) := by
    have hUgt : x - 1 < (U : ℝ) := Nat.sub_one_lt_floor x
    have hsq_le : Real.sqrt x ≤ x / 100 := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith only [hx10]
    linarith only [hUgt, hL_le_sq, hsq_le, hx10]
  have hlogU_le : Real.log (U : ℝ) ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast (show 0 < U by omega)) hU_le_x
  have hlogU_pos : 0 < Real.log (U : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < U by omega))
  have hmain_ge : (9 / 10 : ℝ) * x / Real.log x ≤ ((U : ℝ) - (L : ℝ)) / Real.log (U : ℝ) := by
    calc (9 / 10 : ℝ) * x / Real.log x
        ≤ ((U : ℝ) - (L : ℝ)) / Real.log x := div_le_div_of_nonneg_right hUL (by linarith only [hlogx_ge])
      _ ≤ ((U : ℝ) - (L : ℝ)) / Real.log (U : ℝ) :=
          div_le_div_of_nonneg_left (by linarith only [hUL, hx10]) hlogU_pos hlogU_le
  -- Bound combined error `(C_p + C_pi) * √U * (log(2 q U))² ≤ 0.2 * x / (φ(q) * log x)`
  have hlog2x2_nn : 0 ≤ Real.log (2 * x ^ 2) := Real.log_nonneg (by nlinarith only [hx10])
  have herr_small := hX₁ x hxX1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at herr_small
  have h2qU_le : 2 * (q : ℝ) * (U : ℝ) ≤ 2 * x ^ 2 := by
    have hqx : (q : ℝ) ≤ x := hq_le.trans (by
      have h1 : x ^ (((1 : ℝ) / 2) - (1 : ℝ) / 100) ≤ x ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hx10]) (by norm_num)
      rwa [Real.rpow_one] at h1)
    nlinarith only [hqx, hU_le_x, hx10]
  have hlog_err : (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 ≤ (Real.log (2 * x ^ 2)) ^ 2 := by
    have hnn : 0 ≤ Real.log (2 * (q : ℝ) * (U : ℝ)) :=
      Real.log_nonneg (by
        have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        have hUR : (2 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (show 2 ≤ U by omega)
        nlinarith only [hqR, hUR])
    exact pow_le_pow_left₀ hnn (Real.log_le_log
      (by exact_mod_cast Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (by omega : 0 < q)) (by omega : 0 < U)) h2qU_le) 2
  have hlog_err2 : (Real.log (2 * (U : ℝ))) ^ 2 ≤ (Real.log (2 * x ^ 2)) ^ 2 := by
    have hnn : 0 ≤ Real.log (2 * (U : ℝ)) := by
      apply Real.log_nonneg
      have hUR : (2 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (show 2 ≤ U by omega)
      linarith only [hUR]
    exact pow_le_pow_left₀ hnn (Real.log_le_log (by exact_mod_cast (show 0 < 2 * U by omega)) (by nlinarith only [hU_le_x, hx10])) 2
  have hlogx_le : Real.log x ≤ Real.log (2 * x ^ 2) :=
    Real.log_le_log (by positivity) (by nlinarith only [hx10])
  have hxpos : (0 : ℝ) < x := by linarith only [hx10]
  have hprod_err : (C_p + C_pi) * Real.sqrt (U : ℝ) * (Real.log (2 * x ^ 2)) ^ 2 *
      ((Nat.totient q : ℝ) * Real.log x) ≤ (1 / 10 : ℝ) * x := by
    have hsqU : Real.sqrt (U : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hU_le_x
    have hpow_mul : x ^ ((1 : ℝ) / 2) * x ^ (((1 : ℝ) / 2) - (1 : ℝ) / 100) * x ^ ((1 : ℝ) / 100) = x := by
      rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
      have h1 : (1 : ℝ) / 2 + ((1 : ℝ) / 2 - 1 / 100) + 1 / 100 = 1 := by ring
      rw [h1, Real.rpow_one]
    have h1 : (C_p + C_pi) * (Real.log (2 * x ^ 2)) ^ 2 * Real.log x ≤
        (C_p + C_pi + 10) * (Real.log (2 * x ^ 2)) ^ 3 := by
      have hnn : 0 ≤ (Real.log (2 * x ^ 2)) ^ 2 := sq_nonneg _
      have hnn3 : 0 ≤ (Real.log (2 * x ^ 2)) ^ 3 := pow_nonneg (by linarith only [hlogx_ge, hlogx_le]) 3
      have hsub1 : (Real.log (2 * x ^ 2)) ^ 2 * Real.log x ≤ (Real.log (2 * x ^ 2)) ^ 3 := by
        calc (Real.log (2 * x ^ 2)) ^ 2 * Real.log x
            ≤ (Real.log (2 * x ^ 2)) ^ 2 * Real.log (2 * x ^ 2) := mul_le_mul_of_nonneg_left hlogx_le hnn
          _ = (Real.log (2 * x ^ 2)) ^ 3 := by ring
      nlinarith only [hsub1, hnn3, hC_p, hC_pi]
    have h2 : (C_p + C_pi + 10) * (Real.log (2 * x ^ 2)) ^ 3 ≤ (1 / 10 : ℝ) * x ^ ((1 : ℝ) / 100) := by
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hxpos _)).mp herr_small.le
    have h3 : Real.sqrt (U : ℝ) * (Nat.totient q : ℝ) ≤
        x ^ ((1 : ℝ) / 2) * x ^ (((1 : ℝ) / 2) - (1 : ℝ) / 100) :=
      mul_le_mul hsqU (hphi_le.trans hq_le) hphi_pos.le (by positivity)
    calc (C_p + C_pi) * Real.sqrt (U : ℝ) * (Real.log (2 * x ^ 2)) ^ 2 * ((Nat.totient q : ℝ) * Real.log x)
        = (Real.sqrt (U : ℝ) * (Nat.totient q : ℝ)) * ((C_p + C_pi) * (Real.log (2 * x ^ 2)) ^ 2 * Real.log x) := by ring
      _ ≤ (x ^ ((1 : ℝ) / 2) * x ^ (((1 : ℝ) / 2) - (1 : ℝ) / 100)) * ((1 / 10 : ℝ) * x ^ ((1 : ℝ) / 100)) :=
          mul_le_mul h3 (h1.trans h2) (by positivity) (by positivity)
      _ = (1 / 10 : ℝ) * (x ^ ((1 : ℝ) / 2) * x ^ (((1 : ℝ) / 2) - (1 : ℝ) / 100) * x ^ ((1 : ℝ) / 100)) := by ring
      _ = (1 / 10 : ℝ) * x := by rw [hpow_mul]
  have herr_div : (C_p + C_pi) * Real.sqrt (U : ℝ) * (Real.log (2 * x ^ 2)) ^ 2 ≤
      (1 / 10 : ℝ) * x / ((Nat.totient q : ℝ) * Real.log x) :=
    (le_div_iff₀ (mul_pos hphi_pos (by linarith only [hlogx_ge]))).mpr hprod_err
  have hcomb : C_pi * Real.sqrt (U : ℝ) * (Real.log (2 * (U : ℝ))) ^ 2 / (Nat.totient q : ℝ) +
      C_p * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 ≤
      (C_p + C_pi) * Real.sqrt (U : ℝ) * (Real.log (2 * x ^ 2)) ^ 2 := by
    have hphi1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
    have h1 : C_pi * Real.sqrt (U : ℝ) * (Real.log (2 * (U : ℝ))) ^ 2 / (Nat.totient q : ℝ) ≤
        C_pi * Real.sqrt (U : ℝ) * (Real.log (2 * x ^ 2)) ^ 2 :=
      (div_le_self (by positivity) hphi1).trans (mul_le_mul_of_nonneg_left hlog_err2 (by positivity))
    have h2 : C_p * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 ≤
        C_p * Real.sqrt (U : ℝ) * (Real.log (2 * x ^ 2)) ^ 2 :=
      mul_le_mul_of_nonneg_left hlog_err (by positivity)
    linarith only [h1, h2]
  have hpi_div : (9 / 10 : ℝ) * x / ((Nat.totient q : ℝ) * Real.log x) -
      C_pi * Real.sqrt (U : ℝ) * (Real.log (2 * (U : ℝ))) ^ 2 / (Nat.totient q : ℝ) ≤
      (((Finset.Icc (L + 1) U).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ) := by
    have h1 := div_le_div_of_nonneg_right (hmain_ge.trans (by linarith only [hpi] : ((U : ℝ) - (L : ℝ)) / Real.log (U : ℝ) ≤
      (((Finset.Icc (L + 1) U).filter Nat.Prime).card : ℝ) +
        C_pi * Real.sqrt (U : ℝ) * (Real.log (2 * (U : ℝ))) ^ 2)) hphi_pos.le
    rw [div_div, mul_comm (Real.log x) (Nat.totient q : ℝ), add_div] at h1
    linarith only [h1]
  have hfrac : (1 / 2 : ℝ) * x / ((Nat.totient q : ℝ) * Real.log x) ≤
      (9 / 10 : ℝ) * x / ((Nat.totient q : ℝ) * Real.log x) -
      (1 / 10 : ℝ) * x / ((Nat.totient q : ℝ) * Real.log x) := by
    have hpos : (0 : ℝ) ≤ x / ((Nat.totient q : ℝ) * Real.log x) := by
      have : 0 < Real.log x := by linarith only [hlogx_ge]
      positivity
    have hsub : (9 / 10 : ℝ) * x / ((Nat.totient q : ℝ) * Real.log x) -
        (1 / 10 : ℝ) * x / ((Nat.totient q : ℝ) * Real.log x) -
        (1 / 2 : ℝ) * x / ((Nat.totient q : ℝ) * Real.log x) =
        (3 / 10 : ℝ) * (x / ((Nat.totient q : ℝ) * Real.log x)) := by ring
    linarith only [hpos, hsub]
  linarith only [hcard_ge, hap, hpi_div, hcomb, herr_div, hfrac]

end
end MaynardPascadi.Part1Fund
