import Mathlib
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.TwoStageSieveRichert

/-!
# Iwaniec (1978) Lower Bound for Quadratic Polynomial Almost-Primes `P₂`

Combines:
- `quad_lower_sieve_bound` (`TwoStageSieveBounds`),
- `quad_richert_prime_upper_sieve_bound` (`TwoStageSieveRichert`),
- `richert_prime_sum_le_integral` and `richert_weight_le_zero_of_not_P2` (`RichertP2Helpers`),
- `richert_integral_margin_pos` and `large_square_count_bound` (`RichertP2`),
- `quad_mertens_V_lower` and `quad_mertens_sum_Ico` (`MertensQuad`)

to prove `quad_almost_primes_lower_bound`: for every admissible irreducible quadratic polynomial
`g` with `Even g.b` and `∀ k : ℤ, Nat.Coprime (g.eval k).natAbs g.badMod`,
`#{k ∈ [1, X] : 2 ≤ g(k) ∧ g(k) is P₂} ≥ c_g * X / log X` for all sufficiently large `X`.
-/

noncomputable section

open Finset Real
open scoped BigOperators Classical

namespace Iwaniec1978

set_option maxHeartbeats 800000 in
/-- Main asymptotic lower bound for almost-primes `P₂` represented by a coprime-shifted
even-middle-coefficient irreducible quadratic polynomial `g`. -/
theorem quad_almost_primes_lower_bound (g : QuadPoly) (hb : Even g.b)
    (hcop : ∀ k : ℤ, Nat.Coprime (g.eval k).natAbs g.badMod) :
    ∃ (c_g : ℝ) (X₀ : ℕ), 0 < c_g ∧ 4 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      c_g * (X : ℝ) / Real.log (X : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun (k : ℕ) =>
          (2 : ℤ) ≤ g.eval (k : ℤ) ∧
          ((g.eval (k : ℤ)).natAbs.Prime ∨
            ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ * p₂ = (g.eval (k : ℤ)).natAbs))).card : ℝ) := by
  obtain ⟨X₀_lo, hX₀_lo, hlo⟩ := quad_lower_sieve_bound g hb hcop
  obtain ⟨X₀_hi, hX₀_hi, hhi⟩ := quad_richert_prime_upper_sieve_bound g hb hcop
  obtain ⟨X₀_int, hX₀_int, hint⟩ := richert_prime_sum_le_integral g
  obtain ⟨C_sq, hCsq, hsq⟩ := large_square_count_bound g hcop
  obtain ⟨Cm, hCm, hmert_sum⟩ := quad_mertens_sum_Ico g
  obtain ⟨c_V, hcV_pos, hV_low⟩ := quad_mertens_V_lower g
  set C_poly : ℝ := (g.a : ℝ) + (g.b.natAbs : ℝ) + (g.c.natAbs : ℝ) + 1
  have hCpoly_ge2 : 2 ≤ C_poly := by
    have ha1 : (1 : ℝ) ≤ (g.a : ℝ) := by exact_mod_cast g.ha
    dsimp only [C_poly]; linarith [Nat.cast_nonneg (α := ℝ) g.b.natAbs, Nat.cast_nonneg (α := ℝ) g.c.natAbs]
  set K_pos : ℕ := g.b.natAbs + g.c.natAbs + 3
  set B_log : ℝ := max (max (200000 * Real.log C_poly + 100) (10 * Cm + 100))
    (25 * Real.log (max 2 (2000 * 25 * (C_sq + (K_pos : ℝ)) / c_V)))
  obtain ⟨X₀_nat, hX₀_nat⟩ := exists_nat_gt (Real.exp B_log)
  refine ⟨c_V / 2000, max (max (max X₀_nat X₀_lo) (max X₀_hi X₀_int)) 16, by positivity, by omega, ?_⟩
  intro X hX
  have hX_lo : X₀_lo ≤ X := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hX
  have hX_hi : X₀_hi ≤ X := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hX
  have hX_int : X₀_int ≤ X := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hX
  have hX_16 : 16 ≤ X := le_trans (le_max_right _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 2 ≤ X)
  have hlogX_big : B_log ≤ Real.log (X : ℝ) := by
    have h1 : (X₀_nat : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hX)
    have h2 := Real.log_lt_log (Real.exp_pos B_log) (lt_of_lt_of_le hX₀_nat h1)
    rw [Real.log_exp] at h2; exact h2.le
  have hlogX_100 : 100 ≤ Real.log (X : ℝ) := by
    have h1 : 10 * Cm + 100 ≤ Real.log (X : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlogX_big
    linarith
  set D₁ : ℝ := (X : ℝ) ^ (1081 / 1000 : ℝ)
  set z : ℝ := (X : ℝ) ^ (1081 / 4500 : ℝ)
  set y : ℝ := (X : ℝ) ^ (1081 / 1090 : ℝ)
  set u : ℝ := 9 / 2
  set v : ℝ := 109 / 100
  set g_exp : ℝ := 2000 / 1081
  set lamR : ℝ := 3 - g_exp * v - 1 / 100000
  have hlam_pos : 0 < lamR := by dsimp only [lamR, g_exp, v]; norm_num
  have hlam_ge : (98 / 100 : ℝ) ≤ lamR := by dsimp only [lamR, g_exp, v]; norm_num
  have hz_pos : 0 < z := by dsimp only [z]; positivity
  have hy_pos : 0 < y := by dsimp only [y]; positivity
  have hlogz : Real.log z = (1081 / 4500 : ℝ) * Real.log (X : ℝ) := Real.log_rpow hX_pos _
  have hlogy : Real.log y = (1081 / 1090 : ℝ) * Real.log (X : ℝ) := Real.log_rpow hX_pos _
  have hlogz_pos : 0 < Real.log z := by rw [hlogz]; linarith
  have hlogy_pos : 0 < Real.log y := by rw [hlogy]; linarith
  have hz_ge2 : 2 ≤ z := by
    have h1 : (1 : ℝ) ≤ Real.log z := by rw [hlogz]; linarith
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3 := Real.exp_le_exp.mpr h1; rw [Real.exp_log hz_pos] at h3; linarith
  have hz_le_y : z ≤ y := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hy_gt1 : 1 < y := by linarith
  -- Define the relevant subsets of Icc 1 X
  let S_sift := (Finset.Icc 1 X).filter (fun (k : ℕ) =>
    ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬((p : ℤ) ∣ g.eval (k : ℤ)))
  let S_bad_sq := (Finset.Icc 1 X).filter (fun (k : ℕ) =>
    ∃ p : ℕ, p.Prime ∧ z ≤ (p : ℝ) ∧ ((p ^ 2 : ℕ) : ℤ) ∣ g.eval (k : ℤ))
  let S_small := (Finset.Icc 1 X).filter (fun (k : ℕ) => g.eval (k : ℤ) < 2)
  let S_P2 := (Finset.Icc 1 X).filter (fun (k : ℕ) =>
    (2 : ℤ) ≤ g.eval (k : ℤ) ∧
    ((g.eval (k : ℤ)).natAbs.Prime ∨
      ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ * p₂ = (g.eval (k : ℤ)).natAbs))
  let P_mid := (Finset.Ico ⌈z⌉₊ ⌈y⌉₊).filter Nat.Prime
  let W : ℕ → ℝ := fun k =>
    1 - (1 / lamR) * ∑ q ∈ P_mid,
      if (q : ℤ) ∣ g.eval (k : ℤ) then 1 - Real.log (q : ℝ) / Real.log y else 0
  -- Bound S_small.card ≤ K_pos
  have hSsmall_card : (S_small.card : ℝ) ≤ (K_pos : ℝ) := by
    have hsub : S_small ⊆ Finset.range K_pos := by
      intro k hk
      have hlt := (Finset.mem_filter.mp hk).2
      rw [Finset.mem_range]
      by_contra hge
      push Not at hge
      have hge_eval : (2 : ℤ) ≤ g.eval (k : ℤ) := by
        unfold QuadPoly.eval
        have ha1 : (1 : ℤ) ≤ (g.a : ℤ) := by exact_mod_cast g.ha
        have hb_le : -(g.b.natAbs : ℤ) ≤ g.b := by
          have := neg_abs_le g.b; rwa [Int.abs_eq_natAbs] at this
        have hc_le : -(g.c.natAbs : ℤ) ≤ g.c := by
          have := neg_abs_le g.c; rwa [Int.abs_eq_natAbs] at this
        have hk_ge : (K_pos : ℤ) ≤ (k : ℤ) := by exact_mod_cast hge
        have hk_pos : (0 : ℤ) ≤ (k : ℤ) := by positivity
        have hK_eq : (K_pos : ℤ) = (g.b.natAbs : ℤ) + (g.c.natAbs : ℤ) + 3 := by dsimp only [K_pos]; push_cast; rfl
        nlinarith
      linarith
    exact_mod_cast (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
  -- Pointwise Richert weight bound for every k ∈ S_sift
  have hW_pt : ∀ k ∈ S_sift,
      W k ≤ (if k ∈ S_P2 then (1 : ℝ) else 0) + (if k ∈ S_bad_sq then (1 : ℝ) else 0) +
        (if k ∈ S_small then (1 : ℝ) else 0) := by
    intro k hk
    have hk_I := (Finset.mem_filter.mp hk).1
    have hk_sift := (Finset.mem_filter.mp hk).2
    have hW_le1 : W k ≤ 1 := by
      have hsum_nn : 0 ≤ ∑ q ∈ P_mid, if (q : ℤ) ∣ g.eval (k : ℤ) then 1 - Real.log (q : ℝ) / Real.log y else 0 := by
        refine Finset.sum_nonneg fun q hq => ?_
        split_ifs
        · have hqI := Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1
          have hq_lo : z ≤ (q : ℝ) := (Nat.le_ceil z).trans (by exact_mod_cast hqI.1)
          have hq_hi : (q : ℝ) < y := Nat.lt_ceil.mp hqI.2
          have h1 : Real.log (q : ℝ) / Real.log y ≤ 1 := (div_le_one hlogy_pos).mpr (Real.log_le_log (by linarith) hq_hi.le)
          linarith
        · exact le_rfl
      dsimp only [W]; nlinarith [div_nonneg zero_le_one hlam_pos.le]
    by_cases hP2 : k ∈ S_P2
    · rw [if_pos hP2]; split_ifs <;> linarith
    by_cases hsq_k : k ∈ S_bad_sq
    · rw [if_neg hP2, if_pos hsq_k]; split_ifs <;> linarith
    by_cases hsm_k : k ∈ S_small
    · rw [if_neg hP2, if_neg hsq_k, if_pos hsm_k]; linarith
    rw [if_neg hP2, if_neg hsq_k, if_neg hsm_k, add_zero, add_zero]
    -- Show k satisfies hypotheses of richert_weight_le_zero_of_not_P2!
    have hge2_eval : (2 : ℤ) ≤ g.eval (k : ℤ) := by
      by_contra hlt; push Not at hlt; exact hsm_k (Finset.mem_filter.mpr ⟨hk_I, hlt⟩)
    let n : ℕ := (g.eval (k : ℤ)).natAbs
    have hn_ge2 : 2 ≤ n := by dsimp only [n]; omega
    have hnotP2 : ¬(n.Prime ∨ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ * p₂ = n) := fun h =>
      hP2 (Finset.mem_filter.mpr ⟨hk_I, hge2_eval, h⟩)
    have hsf_n : Squarefree n := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hp2
      have hpr : p.Prime := Nat.prime_iff.mpr (Nat.irreducible_iff_prime.mp hp)
      have hp_dvd_eval : (p : ℤ) ∣ g.eval (k : ℤ) := Int.natCast_dvd.mpr (dvd_of_mul_left_dvd hp2)
      have hp_ge_z : z ≤ (p : ℝ) := by
        by_contra hlt; push Not at hlt; exact hk_sift p hpr hlt hp_dvd_eval
      have hp2_eval : ((p ^ 2 : ℕ) : ℤ) ∣ g.eval (k : ℤ) := by
        rw [sq]; exact Int.natCast_dvd.mpr hp2
      exact hsq_k (Finset.mem_filter.mpr ⟨hk_I, p, hpr, hp_ge_z, hp2_eval⟩)
    have hn_le : (n : ℝ) ≤ C_poly * (X : ℝ) ^ 2 := by
      have hk_leX : (k : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk_I).2
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk_I).1
      have hn_eq : (n : ℝ) = (g.a : ℝ) * (k : ℝ) ^ 2 + (g.b : ℝ) * (k : ℝ) + (g.c : ℝ) := by
        have h1 : (n : ℤ) = g.eval (k : ℤ) := Int.natAbs_of_nonneg (by omega)
        have h2 : ((n : ℤ) : ℝ) = (g.eval (k : ℤ) : ℝ) := by exact_mod_cast h1
        rw [Int.cast_natCast] at h2; rw [h2]; unfold QuadPoly.eval; push_cast; rfl
      rw [hn_eq]
      have hb_le : (g.b : ℝ) ≤ (g.b.natAbs : ℝ) := by
        have h : g.b ≤ (g.b.natAbs : ℤ) := by have := le_abs_self g.b; rwa [Int.abs_eq_natAbs] at this
        simpa [Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr h
      have hc_le : (g.c : ℝ) ≤ (g.c.natAbs : ℝ) := by
        have h : g.c ≤ (g.c.natAbs : ℤ) := by have := le_abs_self g.c; rwa [Int.abs_eq_natAbs] at this
        simpa [Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr h
      have hk2 : (k : ℝ) ^ 2 ≤ (X : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hk_leX 2
      have hk_X2 : (k : ℝ) ≤ (X : ℝ) ^ 2 := hk_leX.trans (by nlinarith)
      have h1_X2 : (1 : ℝ) ≤ (X : ℝ) ^ 2 := by nlinarith
      dsimp only [C_poly]
      nlinarith [Nat.cast_nonneg (α := ℝ) g.a, Nat.cast_nonneg (α := ℝ) g.b.natAbs, Nat.cast_nonneg (α := ℝ) g.c.natAbs]
    have hlog_n_le : Real.log (n : ℝ) / Real.log y ≤ 3 - lamR := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have h1 : Real.log (n : ℝ) ≤ Real.log C_poly + 2 * Real.log (X : ℝ) := by
        calc Real.log (n : ℝ) ≤ Real.log (C_poly * (X : ℝ) ^ 2) := Real.log_le_log hn_pos hn_le
          _ = Real.log C_poly + Real.log ((X : ℝ) ^ 2) := Real.log_mul (by linarith) (by positivity)
          _ = Real.log C_poly + 2 * Real.log (X : ℝ) := by rw [Real.log_pow]; push_cast; ring
      have hB1 : 200000 * Real.log C_poly + 100 ≤ Real.log (X : ℝ) :=
        le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogX_big
      rw [div_le_iff₀ hlogy_pos, hlogy]
      have h3lam : 3 - lamR = g_exp * v + 1 / 100000 := by dsimp only [lamR]; ring
      rw [h3lam]; dsimp only [g_exp, v]; linarith
    have hsum_eq : (∑ q ∈ P_mid, if (q : ℤ) ∣ g.eval (k : ℤ) then 1 - Real.log (q : ℝ) / Real.log y else 0) =
        ∑ p ∈ n.primeFactors.filter (fun (p : ℕ) => (p : ℝ) < y), (1 - Real.log (p : ℝ) / Real.log y) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p; simp only [P_mid, Finset.mem_filter, Finset.mem_Ico, Nat.mem_primeFactors, ne_eq]
      constructor
      · rintro ⟨⟨⟨_, hpy⟩, hpr⟩, hdvd⟩
        exact ⟨⟨hpr, Int.natCast_dvd.mp hdvd, by omega⟩, Nat.lt_ceil.mp hpy⟩
      · rintro ⟨⟨hpr, hdvd, _⟩, hpy⟩
        have hdvdZ : (p : ℤ) ∣ g.eval (k : ℤ) := Int.natCast_dvd.mpr hdvd
        have hp_ge_z : z ≤ (p : ℝ) := by
          by_contra hlt; push Not at hlt; exact hk_sift p hpr hlt hdvdZ
        have hp_ge_cz : ⌈z⌉₊ ≤ p := Nat.ceil_le.mpr hp_ge_z
        exact ⟨⟨⟨hp_ge_cz, Nat.lt_ceil.mpr hpy⟩, hpr⟩, hdvdZ⟩
    dsimp only [W]; rw [hsum_eq]
    exact richert_weight_le_zero_of_not_P2 hn_ge2 hsf_n hy_gt1 hlam_pos hlog_n_le hnotP2
  -- Sum hW_pt over k ∈ S_sift and swap the prime sum!
  have hsum_W_le : ∑ k ∈ S_sift, W k ≤ (S_P2.card : ℝ) + (S_bad_sq.card : ℝ) + (S_small.card : ℝ) := by
    have h1 := Finset.sum_le_sum hW_pt
    simp only [Finset.sum_add_distrib, Finset.sum_boole] at h1
    have hc1 : ((S_sift.filter (fun k => k ∈ S_P2)).card : ℝ) ≤ (S_P2.card : ℝ) := by
      exact_mod_cast Finset.card_le_card fun k hk => (Finset.mem_filter.mp hk).2
    have hc2 : ((S_sift.filter (fun k => k ∈ S_bad_sq)).card : ℝ) ≤ (S_bad_sq.card : ℝ) := by
      exact_mod_cast Finset.card_le_card fun k hk => (Finset.mem_filter.mp hk).2
    have hc3 : ((S_sift.filter (fun k => k ∈ S_small)).card : ℝ) ≤ (S_small.card : ℝ) := by
      exact_mod_cast Finset.card_le_card fun k hk => (Finset.mem_filter.mp hk).2
    linarith
  have hsum_W_eq : ∑ k ∈ S_sift, W k = (S_sift.card : ℝ) -
      (1 / lamR) * ∑ q ∈ P_mid, (1 - Real.log (q : ℝ) / Real.log y) *
        (((Finset.Icc 1 X).filter (fun (k : ℕ) =>
          ((q : ℤ) ∣ g.eval (k : ℤ)) ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬((p : ℤ) ∣ g.eval (k : ℤ)))).card : ℝ) := by
    dsimp only [W]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_comm]
    congr 2
    refine Finset.sum_congr rfl fun q _ => ?_
    have hfilt : ∑ k ∈ S_sift, (if (q : ℤ) ∣ g.eval (k : ℤ) then 1 - Real.log (q : ℝ) / Real.log y else 0) =
        ((S_sift.filter (fun (k : ℕ) => (q : ℤ) ∣ g.eval (k : ℤ))).card : ℝ) * (1 - Real.log (q : ℝ) / Real.log y) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hset : S_sift.filter (fun (k : ℕ) => (q : ℤ) ∣ g.eval (k : ℤ)) =
        (Finset.Icc 1 X).filter (fun (k : ℕ) =>
          ((q : ℤ) ∣ g.eval (k : ℤ)) ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬((p : ℤ) ∣ g.eval (k : ℤ))) := by
      ext k; simp only [S_sift, Finset.mem_filter]; tauto
    rw [hfilt, hset, mul_comm]
  -- Combine lower sieve, upper Richert sieve, Riemann integral, Richert margin, and error bounds!
  have hloX := hlo X hX_lo
  have hhiX := hhi X hX_hi
  have hintX := hint X hX_int
  have hsqX := hsq X (by omega)
  have hmarg := richert_integral_margin_pos
  have hsum_ω_le3 : ∑ q ∈ P_mid, (1 - Real.log (q : ℝ) / Real.log y) * omegaQuad g q ≤ 3 := by
    have hpt : ∀ q ∈ P_mid, (1 - Real.log (q : ℝ) / Real.log y) * omegaQuad g q ≤ omegaQuad g q := by
      intro q hq
      have hqI := Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1
      have hq_lo : z ≤ (q : ℝ) := (Nat.le_ceil z).trans (by exact_mod_cast hqI.1)
      have h1 : 1 - Real.log (q : ℝ) / Real.log y ≤ 1 := by
        have hnn : 0 ≤ Real.log (q : ℝ) / Real.log y := div_nonneg (Real.log_nonneg (by linarith)) hlogy_pos.le
        linarith
      exact mul_le_of_le_one_left (omegaQuad_nonneg g q) h1
    have hm := (abs_le.mp (hmert_sum z y hz_ge2 hz_le_y)).2
    have hrat : Real.log (Real.log y / Real.log z) ≤ 2 := by
      have h1 : Real.log y / Real.log z = 450 / 109 := by
        rw [hlogy, hlogz]; field_simp [show Real.log (X : ℝ) ≠ 0 by linarith]; ring
      rw [h1]
      have h2 : (450 / 109 : ℝ) ≤ Real.exp 2 := by
        have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hsq2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [hsq2]; nlinarith
      have h3 := Real.log_le_log (by norm_num) h2; rwa [Real.log_exp] at h3
    have hcm : Cm / Real.log z ≤ 1 := by
      rw [div_le_one hlogz_pos, hlogz]
      have h1 : 10 * Cm + 100 ≤ Real.log (X : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlogX_big
      linarith
    exact (Finset.sum_le_sum hpt).trans (by linarith)
  -- Bound the prime sum RHS by X * VQuad g z * (sieveConst * (∫ + 1/20000) + 4/50000)
  set I_R : ℝ := ∫ α in (1 / u)..(1 / v), (1 - v * α) * richertFUb ((1 - α) * u) / α
  have hhi_comb :
      ∑ q ∈ P_mid, (1 - Real.log (q : ℝ) / Real.log y) *
        (((Finset.Icc 1 X).filter (fun (k : ℕ) =>
          ((q : ℤ) ∣ g.eval (k : ℤ)) ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬((p : ℤ) ∣ g.eval (k : ℤ)))).card : ℝ) ≤
      (X : ℝ) * VQuad g z * (GaussianChen.sieveConst * (I_R + 1 / 20000) + 4 / 50000) := by
    have hsplit : ∑ q ∈ P_mid, (1 - Real.log (q : ℝ) / Real.log y) * omegaQuad g q *
          (GaussianChen.sieveConst * richertFUb (Real.log (D₁ / (q : ℝ)) / Real.log z) + 1 / 50000) =
        GaussianChen.sieveConst * (∑ q ∈ P_mid, (1 - Real.log (q : ℝ) / Real.log y) * omegaQuad g q *
          richertFUb (Real.log (D₁ / (q : ℝ)) / Real.log z)) +
        (1 / 50000 : ℝ) * (∑ q ∈ P_mid, (1 - Real.log (q : ℝ) / Real.log y) * omegaQuad g q) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => by ring
    have h1 : ∑ q ∈ P_mid, (1 - Real.log (q : ℝ) / Real.log y) * omegaQuad g q *
          (GaussianChen.sieveConst * richertFUb (Real.log (D₁ / (q : ℝ)) / Real.log z) + 1 / 50000) ≤
        GaussianChen.sieveConst * (I_R + 1 / 20000) + 3 / 50000 := by
      rw [hsplit]
      have hintX' : ∑ q ∈ P_mid, (1 - Real.log (q : ℝ) / Real.log y) * omegaQuad g q *
          richertFUb (Real.log (D₁ / (q : ℝ)) / Real.log z) ≤ I_R + 1 / 20000 := hintX
      have ha := mul_le_mul_of_nonneg_left hintX' GaussianChen.sieveConst_pos.le
      have hb : (1 / 50000 : ℝ) * (∑ q ∈ P_mid, (1 - Real.log (q : ℝ) / Real.log y) * omegaQuad g q) ≤ 3 / 50000 := by
        linarith only [hsum_ω_le3]
      linarith only [ha, hb]
    have hVz_nn : 0 ≤ (X : ℝ) * VQuad g z := mul_nonneg hX_pos.le (VQuad_pos g z).le
    have h2 := mul_le_mul_of_nonneg_left h1 hVz_nn
    have hhiX' : ∑ q ∈ P_mid, (1 - Real.log (q : ℝ) / Real.log y) *
          (((Finset.Icc 1 X).filter (fun (k : ℕ) =>
            ((q : ℤ) ∣ g.eval (k : ℤ)) ∧
            ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬((p : ℤ) ∣ g.eval (k : ℤ)))).card : ℝ) ≤
        (X : ℝ) * VQuad g z *
          (∑ q ∈ P_mid, (1 - Real.log (q : ℝ) / Real.log y) * omegaQuad g q *
            (GaussianChen.sieveConst * richertFUb (Real.log (D₁ / (q : ℝ)) / Real.log z) + 1 / 50000)) +
        (X : ℝ) * VQuad g z * (1 / 50000) := hhiX
    linarith only [hhiX', h2]
  -- Algebraic Richert margin: net coefficient of X * VQuad g z is ≥ 1 / 1000!
  have hnet_margin : (1 / 1000 : ℝ) ≤
      (GaussianChen.sieveConst * Real.log (7 / 2 : ℝ) / (9 / 2 : ℝ) - 1 / 50000) -
      (1 / lamR) * (GaussianChen.sieveConst * (I_R + 1 / 20000) + 4 / 50000) := by
    have hsc := GaussianChen.sieveConst_bounds
    have hlog72_le : Real.log (7 / 2 : ℝ) ≤ 2 := by
      have h1 : (7 / 2 : ℝ) ≤ Real.exp 2 := by
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hsq2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [hsq2]; nlinarith
      have h2 := Real.log_le_log (by norm_num) h1; rwa [Real.log_exp] at h2
    have hlog72_nn : 0 ≤ Real.log (7 / 2 : ℝ) := Real.log_nonneg (by norm_num)
    have hM0_div : (3 - g_exp * v) / lamR ≤ 1 + 2 / 100000 := by
      rw [div_le_iff₀ hlam_pos]; dsimp only [lamR, g_exp, v]; norm_num
    have hIR_div : I_R / lamR ≤ Real.log (7 / 2 : ℝ) / (9 / 2 : ℝ) - 48 / 100000 := by
      have h1 : I_R / lamR ≤ ((3 - g_exp * v) / lamR) * (Real.log (7 / 2 : ℝ) / (9 / 2 : ℝ) - 1 / 2000) := by
        rw [div_le_iff₀ hlam_pos]
        have hrew : (3 - g_exp * v) / lamR * (Real.log (7 / 2 : ℝ) / (9 / 2 : ℝ) - 1 / 2000) * lamR =
            (3 - g_exp * v) * (Real.log (7 / 2 : ℝ) / (9 / 2 : ℝ) - 1 / 2000) := by field_simp [hlam_pos.ne']
        rw [hrew]; simpa only [I_R, u, v, g_exp, show (9 / 2 : ℝ) - 1 = 7 / 2 by norm_num] using hmarg
      have h2 : 0 ≤ Real.log (7 / 2 : ℝ) / (9 / 2 : ℝ) - 1 / 2000 := by
        have hlog72_ge1 : (1 : ℝ) ≤ Real.log (7 / 2 : ℝ) := by
          have : Real.exp 1 ≤ (7 / 2 : ℝ) := by linarith [Real.exp_one_lt_d9]
          have h := Real.log_le_log (Real.exp_pos 1) this; rwa [Real.log_exp] at h
        linarith
      have h3 : ((3 - g_exp * v) / lamR) * (Real.log (7 / 2 : ℝ) / (9 / 2 : ℝ) - 1 / 2000) ≤
          (1 + 2 / 100000) * (Real.log (7 / 2 : ℝ) / (9 / 2 : ℝ) - 1 / 2000) :=
        mul_le_mul_of_nonneg_right hM0_div h2
      nlinarith only [h1, h3, hlog72_le, hlog72_nn]
    have hinv_lam : 1 / lamR ≤ 103 / 100 := by rw [div_le_iff₀ hlam_pos]; linarith only [hlam_ge]
    have hterm1 : (1 / lamR) * (GaussianChen.sieveConst * I_R) = GaussianChen.sieveConst * (I_R / lamR) := by ring
    have hmul_sc : GaussianChen.sieveConst * (I_R / lamR) ≤
        GaussianChen.sieveConst * (Real.log (7 / 2 : ℝ) / (9 / 2 : ℝ) - 48 / 100000) :=
      mul_le_mul_of_nonneg_left hIR_div (by linarith only [hsc.1])
    nlinarith only [hterm1, hmul_sc, hinv_lam, hsc.1, hsc.2]
  -- Bound S_bad_sq.card + S_small.card ≤ (1 / 2000) * X * VQuad g z
  have herr_sq_sm : (S_bad_sq.card : ℝ) + (S_small.card : ℝ) ≤ (X : ℝ) * VQuad g z * (1 / 2000) := by
    have hX91_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ (91 / 100 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have htot1 : (S_bad_sq.card : ℝ) + (S_small.card : ℝ) ≤ (C_sq + (K_pos : ℝ)) * (X : ℝ) ^ (91 / 100 : ℝ) := by
      have h1 : (K_pos : ℝ) ≤ (K_pos : ℝ) * (X : ℝ) ^ (91 / 100 : ℝ) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hX91_ge1
      nlinarith [hsqX, hSsmall_card]
    have hVz_low := hV_low z hz_ge2
    have hlogz_le : Real.log z ≤ Real.log (X : ℝ) := by rw [hlogz]; linarith
    have hlogX_rpow : Real.log (X : ℝ) ≤ 25 * (X : ℝ) ^ (1 / 25 : ℝ) := by
      have h1 : Real.log ((X : ℝ) ^ (1 / 25 : ℝ)) ≤ (X : ℝ) ^ (1 / 25 : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos (1 / 25 : ℝ))]
      rw [Real.log_rpow hX_pos] at h1; linarith
    have hVz_ge : c_V / (25 * (X : ℝ) ^ (1 / 25 : ℝ)) ≤ VQuad g z :=
      (div_le_div_of_nonneg_left hcV_pos.le hlogz_pos (hlogz_le.trans hlogX_rpow)).trans hVz_low
    have hX25 : 2000 * 25 * (C_sq + (K_pos : ℝ)) / c_V ≤ (X : ℝ) ^ (1 / 25 : ℝ) := by
      have h1 : 25 * Real.log (max 2 (2000 * 25 * (C_sq + (K_pos : ℝ)) / c_V)) ≤ Real.log (X : ℝ) :=
        le_trans (le_max_right _ _) hlogX_big
      have h2 : Real.log (max 2 (2000 * 25 * (C_sq + (K_pos : ℝ)) / c_V)) ≤ Real.log ((X : ℝ) ^ (1 / 25 : ℝ)) := by
        rw [Real.log_rpow hX_pos]; linarith
      have h3 := Real.exp_le_exp.mpr h2
      rw [Real.exp_log (by positivity), Real.exp_log (Real.rpow_pos_of_pos hX_pos _)] at h3
      exact (le_max_right _ _).trans h3
    have hX_split : (X : ℝ) ^ (91 / 100 : ℝ) * (X : ℝ) ^ (1 / 25 : ℝ) * (X : ℝ) ^ (1 / 25 : ℝ) ≤ (X : ℝ) := by
      rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
      conv_rhs => rw [← Real.rpow_one (X : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hstep1 : (C_sq + (K_pos : ℝ)) * (X : ℝ) ^ (91 / 100 : ℝ) ≤
        (X : ℝ) * (c_V / (25 * (X : ℝ) ^ (1 / 25 : ℝ))) * (1 / 2000) := by
      have hpos25 : 0 < (X : ℝ) ^ (1 / 25 : ℝ) := Real.rpow_pos_of_pos hX_pos _
      rw [div_le_iff₀ hcV_pos] at hX25
      have h1 : (C_sq + (K_pos : ℝ)) * (X : ℝ) ^ (91 / 100 : ℝ) ≤
          ((X : ℝ) ^ (91 / 100 : ℝ) * (X : ℝ) ^ (1 / 25 : ℝ) * (X : ℝ) ^ (1 / 25 : ℝ)) *
            (c_V / (25 * (X : ℝ) ^ (1 / 25 : ℝ))) * (1 / 2000) := by
        have hrew : ((X : ℝ) ^ (91 / 100 : ℝ) * (X : ℝ) ^ (1 / 25 : ℝ) * (X : ℝ) ^ (1 / 25 : ℝ)) *
            (c_V / (25 * (X : ℝ) ^ (1 / 25 : ℝ))) * (1 / 2000) =
            (((X : ℝ) ^ (1 / 25 : ℝ) * c_V) / (2000 * 25)) * (X : ℝ) ^ (91 / 100 : ℝ) := by
          field_simp [hpos25.ne']
        rw [hrew]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hX_pos.le _)
        rw [le_div_iff₀ (by norm_num)]; linarith
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hX_split (by positivity)) (by norm_num))
    exact htot1.trans (hstep1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVz_ge hX_pos.le) (by norm_num)))
  -- Final assembly: S_P2.card ≥ (1 / 2000) * X * VQuad g z ≥ (c_V / 2000) * X / log X!
  have hW_low : (X : ℝ) * VQuad g z * (1 / 1000) ≤ ∑ k ∈ S_sift, W k := by
    rw [hsum_W_eq]
    have hloX' : (X : ℝ) * VQuad g z * (GaussianChen.sieveConst * Real.log (7 / 2 : ℝ) / (9 / 2 : ℝ) - 1 / 50000) ≤
        (S_sift.card : ℝ) := hloX
    have hhi_lam := mul_le_mul_of_nonneg_left hhi_comb (div_nonneg zero_le_one hlam_pos.le)
    have hnet_X := mul_le_mul_of_nonneg_left hnet_margin (mul_pos hX_pos (VQuad_pos g z)).le
    linarith only [hloX', hhi_lam, hnet_X]
  have hP2_V : (X : ℝ) * VQuad g z * (1 / 2000) ≤ (S_P2.card : ℝ) := by
    linarith only [hsum_W_le, hW_low, herr_sq_sm]
  have hVz_final : c_V / Real.log (X : ℝ) ≤ VQuad g z :=
    (div_le_div_of_nonneg_left hcV_pos.le hlogz_pos (by rw [hlogz]; linarith only [hlogX_100])).trans (hV_low z hz_ge2)
  have hfinal : c_V / 2000 * (X : ℝ) / Real.log (X : ℝ) ≤ (X : ℝ) * VQuad g z * (1 / 2000) := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVz_final hX_pos.le) (by norm_num : (0 : ℝ) ≤ 1 / 2000)
    exact (by ring : c_V / 2000 * (X : ℝ) / Real.log (X : ℝ) = (X : ℝ) * (c_V / Real.log (X : ℝ)) * (1 / 2000)).trans_le h1
  exact hfinal.trans hP2_V

end Iwaniec1978
