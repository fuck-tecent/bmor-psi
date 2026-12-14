import Mathlib
import Main
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.GRHPrimeAP
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.AsymptoticSieveCore
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.ComparisonSequenceWeighted

/-!
# Quantitative Fundamental Lemma for Friedlander-Iwaniec (1998)

Establishes the quantitative Brun-Hooley Fundamental Lemma comparing `fiOddRep` against
`fiCompWeight` on sifted congruence sums `siftedCongSum _ ⌊x⌋₊ q z₀` for every odd
squarefree `q ≤ x^(1/4)` with `isRough z₀ q`, and in particular for `q = 1` on
`siftedSum _ ⌊x⌋₊ z₀`.

Main results:
1. `sum_fiLocalDensity_oddPrimesLt_le`: elementary Mertens bound
   `∑_{3 ≤ p < z, p prime} fiLocalDensity p ≤ C_M * (log (log z) + 1)`.
2. `brun_gap_le_exp_neg`: exponential decay of the Brun-Hooley sieve weight gap.
3. `fi_siftedCongSum_comparison_bound`: congruence-level sieve comparison coupling
   `fiOddRep` and `fiCompWeight` via `AsymptoticSieveCore.siftedSum_comparison_bounds`.
4. `fundamental_lemma_fi_cong`: uniform bound for all odd squarefree `q ≤ x^(1/4)`
   with `isRough z₀ q`, and corollary `fundamental_lemma_fi` at `q = 1`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

/-! ### Section 1: Elementary Mertens Upper Bound for `fiLocalDensity` -/

/-- Set of odd primes strictly less than `z`. -/
def oddPrimesLt (z : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (z - 1)).filter Nat.Prime

/-- Elementary Stirling-type lower bound: `r^r / r! ≤ exp r` for all `r : ℕ`. -/
lemma pow_div_factorial_le_exp (r : ℕ) :
    ((r : ℝ) ^ r) / (r.factorial : ℝ) ≤ Real.exp (r : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg r) (r + 1)
  have hmem : r ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.lt_succ_self r)
  have hterm : ((r : ℝ) ^ r) / (r.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (r + 1), (r : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i => (r : ℝ) ^ i / (i.factorial : ℝ))
      (fun _ _ => by positivity) hmem
  exact hterm.trans hsum

/-- Linear Chebyshev-type upper bound on `ψ(N)` from the precompiled GRH bound at `q = 1`. -/
private lemma psi_linear_upper_bound :
    ∃ C_psi : ℝ, 1 ≤ C_psi ∧ ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n ≤ C_psi * (N : ℝ) := by
  obtain ⟨C_ap, hCap_pos, hbound⟩ :=
    Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.psiAP_grh_bound
      LFunction_eq_zero_re
  refine ⟨1 + C_ap, by linarith, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h := hbound 1 1 le_rfl (Nat.coprime_one_left 1) (N : ℝ) hN1
  have hpsi_eq :
      Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.psiAP 1 1 (N : ℝ) =
        ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n := by
    unfold Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.psiAP
    rw [Nat.floor_natCast]
    congr 1
    ext n
    simp [Nat.mod_one]
  rw [hpsi_eq] at h
  have htot1 : (Nat.totient 1 : ℝ) = 1 := by norm_num
  rw [htot1, div_one, Nat.cast_one, Real.log_one, zero_add, mul_one] at h
  have hub := (abs_le.mp h).2
  have hpow_le : (N : ℝ) ^ ((25 : ℝ) / 32) ≤ (N : ℝ) := by
    calc (N : ℝ) ^ ((25 : ℝ) / 32)
        ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hmul : C_ap * (N : ℝ) ^ ((25 : ℝ) / 32) ≤ C_ap * (N : ℝ) :=
    mul_le_mul_of_nonneg_left hpow_le hCap_pos.le
  linarith

/-- For any odd prime `p`, `fiLocalDensity p ≤ 2 / p`. -/
lemma fiLocalDensity_odd_prime_le {p : ℕ} (hp : Nat.Prime p) (hodd : Odd p) :
    fiLocalDensity p ≤ 2 / (p : ℝ) := by
  rw [fiLocalDensity_prime_odd hp hodd]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hrho : (rho p : ℝ) ≤ 2 := by exact_mod_cast rho_prime_le_two hp
  calc (rho p : ℝ) / ((p : ℝ) + 1)
      ≤ 2 / ((p : ℝ) + 1) := div_le_div_of_nonneg_right hrho (by positivity)
    _ ≤ 2 / (p : ℝ) := div_le_div_of_nonneg_left (by norm_num) hp_pos (by linarith)

/-- Mertens-type upper bound on `∑_{3 ≤ p < z, p prime} fiLocalDensity p`. -/
theorem sum_fiLocalDensity_oddPrimesLt_le :
    ∃ C_M : ℝ, 1 ≤ C_M ∧ ∀ z : ℕ, 16 ≤ z →
      ∑ p ∈ oddPrimesLt z, fiLocalDensity p ≤ C_M * (Real.log (Real.log (z : ℝ)) + 1) := by
  obtain ⟨C_psi, hCpsi1, hpsi⟩ := psi_linear_upper_bound
  refine ⟨max 1 (40 * C_psi), le_max_left _ _, fun z hz => ?_⟩
  set J : ℕ := Nat.log 2 z
  have hJ_ge4 : 4 ≤ J := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 4 ≤ z)
  have hcover : oddPrimesLt z ⊆
      (Finset.Icc 1 J).biUnion (fun j => (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro p hp
    simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc] at hp
    set j := Nat.log 2 p
    have hj1 : 1 ≤ j := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 1 ≤ p)
    have hjJ : j ≤ J := Nat.log_mono_right (by omega : p ≤ z)
    have hp_ge : 2 ^ j + 1 ≤ p := by
      have hle : 2 ^ j ≤ p := Nat.pow_log_le_self 2 (by omega : p ≠ 0)
      have hne : p ≠ 2 ^ j := by
        intro heq
        have h2dvd : 2 ∣ p := by rw [heq]; exact dvd_pow_self 2 (by omega : j ≠ 0)
        have hp2 := (hp.2.eq_one_or_self_of_dvd 2 h2dvd).resolve_left (by norm_num)
        omega
      omega
    have hp_lt : p < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
    exact ⟨j, ⟨hj1, hjJ⟩, ⟨hp_ge, hp_lt.le⟩, hp.2⟩
  have hblock : ∀ j ∈ Finset.Icc 1 J,
      ∑ p ∈ (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter Nat.Prime, fiLocalDensity p ≤
        (8 * C_psi) / (j : ℝ) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    set B := (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter Nat.Prime
    have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hcard_log : (B.card : ℝ) * ((j : ℝ) * Real.log 2) ≤ C_psi * ((2 ^ (j + 1) : ℕ) : ℝ) := by
      have h1 : (B.card : ℝ) * ((j : ℝ) * Real.log 2) ≤
          ∑ p ∈ B, ArithmeticFunction.vonMangoldt p := by
        calc (B.card : ℝ) * ((j : ℝ) * Real.log 2)
            = ∑ _p ∈ B, ((j : ℝ) * Real.log 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ p ∈ B, ArithmeticFunction.vonMangoldt p := by
              apply Finset.sum_le_sum; intro p hp
              simp only [B, Finset.mem_filter, Finset.mem_Icc] at hp
              rw [ArithmeticFunction.vonMangoldt_apply_prime hp.2]
              have hle : ((2 ^ j : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 ^ j ≤ p)
              have hlog := Real.log_le_log h2j_pos hle
              rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
      have hsub : B ⊆ Finset.Icc 1 (2 ^ (j + 1)) := fun p hp => by
        simp only [B, Finset.mem_filter, Finset.mem_Icc] at hp ⊢; omega
      have h2 : ∑ p ∈ B, ArithmeticFunction.vonMangoldt p ≤
          ∑ n ∈ Finset.Icc 1 (2 ^ (j + 1)), ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      exact h1.trans (h2.trans (hpsi (2 ^ (j + 1)) (Nat.one_le_pow _ _ (by norm_num))))
    have hcard_le : (B.card : ℝ) ≤ C_psi * ((2 ^ (j + 1) : ℕ) : ℝ) / ((j : ℝ) / 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul : (B.card : ℝ) * ((j : ℝ) / 2) ≤ (B.card : ℝ) * ((j : ℝ) * Real.log 2) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        nlinarith
      exact hmul.trans hcard_log
    have hterm_le : ∀ p ∈ B, fiLocalDensity p ≤ 2 / ((2 ^ j : ℕ) : ℝ) := by
      intro p hp
      simp only [B, Finset.mem_filter, Finset.mem_Icc] at hp
      have hp_ge3 : 3 ≤ p := by
        have : 2 ≤ 2 ^ j := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj.1
        omega
      have hp_odd : Odd p := hp.2.odd_of_ne_two (by omega)
      exact (fiLocalDensity_odd_prime_le hp.2 hp_odd).trans
        (div_le_div_of_nonneg_left (by norm_num) h2j_pos (by exact_mod_cast (by omega : 2 ^ j ≤ p)))
    have h2j1_eq : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * ((2 ^ j : ℕ) : ℝ) := by
      rw [pow_succ']; push_cast; ring
    calc ∑ p ∈ B, fiLocalDensity p
        ≤ ∑ _p ∈ B, (2 / ((2 ^ j : ℕ) : ℝ)) := Finset.sum_le_sum hterm_le
      _ = (B.card : ℝ) * (2 / ((2 ^ j : ℕ) : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_psi * ((2 ^ (j + 1) : ℕ) : ℝ) / ((j : ℝ) / 2)) * (2 / ((2 ^ j : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (8 * C_psi) / (j : ℝ) := by rw [h2j1_eq]; field_simp; ring
  have hharm : ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ) ≤ Real.log (J : ℝ) + 1 :=
    sum_Icc_one_div_le_log_add_one J (by omega)
  have hlogJ_le : Real.log (J : ℝ) + 1 ≤ 5 * (Real.log (Real.log (z : ℝ)) + 1) := by
    have h2J_le : ((2 ^ J : ℕ) : ℝ) ≤ (z : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : z ≠ 0)
    have hJ_le : (J : ℝ) * Real.log 2 ≤ Real.log (z : ℝ) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ J : ℕ) : ℝ)) h2J_le
      rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
    have hJ_le2 : (J : ℝ) ≤ 2 * Real.log (z : ℝ) := by
      have := Real.log_two_gt_d9; nlinarith
    have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
    have hlogJ_bound : Real.log (J : ℝ) ≤ Real.log (Real.log (z : ℝ)) + 1 := by
      have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < J)) hJ_le2
      rw [Real.log_mul (by norm_num) hlogz_pos.ne'] at h1
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      linarith
    have hloglogz_nn : 0 ≤ Real.log (Real.log (z : ℝ)) := by
      apply Real.log_nonneg
      have h16 : (16 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
      have hlog16 : Real.log 16 ≤ Real.log (z : ℝ) := Real.log_le_log (by norm_num) h16
      have h16_eq : (16 : ℝ) = 2 ^ (4 : ℕ) := by norm_num
      rw [h16_eq, Real.log_pow] at hlog16
      have := Real.log_two_gt_d9
      push_cast at hlog16; linarith
    linarith
  have hsum_biUnion : ∑ p ∈ oddPrimesLt z, fiLocalDensity p ≤
      ∑ j ∈ Finset.Icc 1 J,
        ∑ p ∈ (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter Nat.Prime, fiLocalDensity p := by
    calc ∑ p ∈ oddPrimesLt z, fiLocalDensity p
        ≤ ∑ p ∈ (Finset.Icc 1 J).biUnion
            (fun j => (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter Nat.Prime),
            fiLocalDensity p :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun p _ _ => fiLocalDensity_nonneg p)
      _ = ∑ j ∈ Finset.Icc 1 J,
            ∑ p ∈ (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter Nat.Prime, fiLocalDensity p := by
          apply Finset.sum_biUnion
          intro i _ j _ hij
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have hle : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          · have hle : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
  calc ∑ p ∈ oddPrimesLt z, fiLocalDensity p
      ≤ ∑ j ∈ Finset.Icc 1 J, (8 * C_psi) / (j : ℝ) :=
        hsum_biUnion.trans (Finset.sum_le_sum hblock)
    _ = (8 * C_psi) * ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    _ ≤ (8 * C_psi) * (Real.log (J : ℝ) + 1) := mul_le_mul_of_nonneg_left hharm (by positivity)
    _ ≤ (8 * C_psi) * (5 * (Real.log (Real.log (z : ℝ)) + 1)) :=
        mul_le_mul_of_nonneg_left hlogJ_le (by positivity)
    _ = (40 * C_psi) * (Real.log (Real.log (z : ℝ)) + 1) := by ring
    _ ≤ max 1 (40 * C_psi) * (Real.log (Real.log (z : ℝ)) + 1) := by
        have hnn : 0 ≤ Real.log (Real.log (z : ℝ)) + 1 := by
          have : 0 ≤ Real.log (J : ℝ) + 1 := by
            have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ J) : (1 : ℝ) ≤ (J : ℝ))
            linarith
          linarith
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hnn

/-! ### Section 2: Brun-Hooley Sieve Gap Bound -/

/-- Elementary multinomial bound: `r! * ∑_{T ∈ s.powersetCard r} ∏_{p ∈ T} f p ≤ (∑_{p ∈ s} f p)^r`. -/
lemma factorial_mul_sum_powersetCard_prod_le (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ s, 0 ≤ f p) (r : ℕ) :
    (r.factorial : ℝ) * ∑ T ∈ s.powersetCard r, ∏ p ∈ T, f p ≤ (∑ p ∈ s, f p) ^ r := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    have hstep : ((r + 1 : ℕ) : ℝ) * ∑ T ∈ s.powersetCard (r + 1), ∏ p ∈ T, f p ≤
        (∑ p ∈ s, f p) * ∑ U ∈ s.powersetCard r, ∏ q ∈ U, f q := by
      have hcard_mul : ((r + 1 : ℕ) : ℝ) * ∑ T ∈ s.powersetCard (r + 1), ∏ p ∈ T, f p =
          ∑ T ∈ s.powersetCard (r + 1), ∑ p ∈ T, f p * ∏ q ∈ T.erase p, f q := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro T hT
        have hTcard : T.card = r + 1 := (Finset.mem_powersetCard.mp hT).2
        have hinner : ∑ p ∈ T, f p * ∏ q ∈ T.erase p, f q =
            ∑ _p ∈ T, ∏ q ∈ T, f q := by
          apply Finset.sum_congr rfl
          intro p hp
          exact Finset.mul_prod_erase T f hp
        rw [hinner, Finset.sum_const, hTcard, nsmul_eq_mul]
      rw [hcard_mul]
      -- Swap sum over T and p ∈ T into sum over p ∈ s and U = T.erase p ∈ s.powersetCard r
      have hswap : ∑ T ∈ s.powersetCard (r + 1), ∑ p ∈ T, f p * ∏ q ∈ T.erase p, f q =
          ∑ p ∈ s, f p * ∑ T ∈ (s.powersetCard (r + 1)).filter (fun T => p ∈ T),
            ∏ q ∈ T.erase p, f q := by
        have h1 : ∀ T ∈ s.powersetCard (r + 1),
            ∑ p ∈ T, f p * ∏ q ∈ T.erase p, f q =
            ∑ p ∈ s, if p ∈ T then f p * ∏ q ∈ T.erase p, f q else 0 := by
          intro T hT
          rw [← Finset.sum_filter]
          congr 1
          ext p
          simp only [Finset.mem_filter]
          exact ⟨fun hp => ⟨(Finset.mem_powersetCard.mp hT).1 hp, hp⟩, fun h => h.2⟩
        calc ∑ T ∈ s.powersetCard (r + 1), ∑ p ∈ T, f p * ∏ q ∈ T.erase p, f q
            = ∑ T ∈ s.powersetCard (r + 1),
                ∑ p ∈ s, if p ∈ T then f p * ∏ q ∈ T.erase p, f q else 0 :=
              Finset.sum_congr rfl h1
          _ = ∑ p ∈ s, ∑ T ∈ s.powersetCard (r + 1),
                if p ∈ T then f p * ∏ q ∈ T.erase p, f q else 0 := Finset.sum_comm
          _ = ∑ p ∈ s, f p * ∑ T ∈ (s.powersetCard (r + 1)).filter (fun T => p ∈ T),
                ∏ q ∈ T.erase p, f q := by
              apply Finset.sum_congr rfl; intro p _
              rw [← Finset.sum_filter, Finset.mul_sum]
      rw [hswap, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro p hp
      apply mul_le_mul_of_nonneg_left _ (hf p hp)
      set F := (s.powersetCard (r + 1)).filter (fun T => p ∈ T)
      have hinj : Set.InjOn (fun T : Finset ℕ => T.erase p) (F : Set (Finset ℕ)) := by
        intro T₁ hT₁ T₂ hT₂ heq
        simp only [F, Finset.mem_coe, Finset.mem_filter] at hT₁ hT₂
        dsimp only at heq
        rw [← Finset.insert_erase hT₁.2, ← Finset.insert_erase hT₂.2, heq]
      have hsub : F.image (fun T : Finset ℕ => T.erase p) ⊆ s.powersetCard r := by
        intro U hU
        rcases Finset.mem_image.mp hU with ⟨T, hT, rfl⟩
        simp only [F, Finset.mem_filter, Finset.mem_powersetCard] at hT
        rw [Finset.mem_powersetCard]
        exact ⟨(Finset.erase_subset p T).trans hT.1.1, by rw [Finset.card_erase_of_mem hT.2, hT.1.2]; omega⟩
      calc ∑ T ∈ F, ∏ q ∈ T.erase p, f q
          = ∑ U ∈ F.image (fun T : Finset ℕ => T.erase p), ∏ q ∈ U, f q :=
            (Finset.sum_image (f := fun U : Finset ℕ => ∏ q ∈ U, f q)
              (fun T₁ hT₁ T₂ hT₂ heq => hinj hT₁ hT₂ heq)).symm
        _ ≤ ∑ U ∈ s.powersetCard r, ∏ q ∈ U, f q :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun U hU _ =>
              Finset.prod_nonneg (fun q hq => hf q ((Finset.mem_powersetCard.mp hU).1 hq)))
    have hfac : ((r + 1).factorial : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hsum_nn : 0 ≤ ∑ p ∈ s, f p := Finset.sum_nonneg hf
    calc ((r + 1).factorial : ℝ) * ∑ T ∈ s.powersetCard (r + 1), ∏ p ∈ T, f p
        = (r.factorial : ℝ) * (((r + 1 : ℕ) : ℝ) * ∑ T ∈ s.powersetCard (r + 1), ∏ p ∈ T, f p) := by
          rw [hfac]; ring
      _ ≤ (r.factorial : ℝ) * ((∑ p ∈ s, f p) * ∑ U ∈ s.powersetCard r, ∏ q ∈ U, f q) :=
          mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = (∑ p ∈ s, f p) * ((r.factorial : ℝ) * ∑ U ∈ s.powersetCard r, ∏ q ∈ U, f q) := by ring
      _ ≤ (∑ p ∈ s, f p) * (∑ p ∈ s, f p) ^ r := mul_le_mul_of_nonneg_left ih hsum_nn
      _ = (∑ p ∈ s, f p) ^ (r + 1) := by rw [pow_succ']

/-- Helper: a product of odd naturals is odd. -/
private lemma odd_prod_of_odd (T : Finset ℕ) (hT : ∀ p ∈ T, Odd p) : Odd (∏ p ∈ T, p) := by
  classical
  induction T using Finset.induction with
  | empty => exact odd_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hT a (Finset.mem_insert_self a s)).mul (ih (fun p hp => hT p (Finset.mem_insert_of_mem hp)))

/-- Helper: if a prime divides a finite product of naturals, it divides one of the factors. -/
private lemma prime_dvd_finset_prod {q : ℕ} (hq : Nat.Prime q) (T : Finset ℕ)
    (hdvd : q ∣ ∏ p ∈ T, p) : ∃ p ∈ T, q ∣ p := by
  classical
  induction T using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact (hq.not_dvd_one hdvd).elim
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hq.dvd_mul.mp hdvd with hqa | hqs
    · exact ⟨a, Finset.mem_insert_self a s, hqa⟩
    · rcases ih hqs with ⟨p, hps, hqp⟩
      exact ⟨p, Finset.mem_insert_of_mem hps, hqp⟩

/-- Helper: `fiLocalDensity (∏ p ∈ T, p) = ∏ p ∈ T, fiLocalDensity p` for any finset `T`
of odd primes. -/
private lemma fiLocalDensity_prod_odd_primes (T : Finset ℕ)
    (hT : ∀ p ∈ T, Nat.Prime p ∧ Odd p) :
    fiLocalDensity (∏ p ∈ T, p) = ∏ p ∈ T, fiLocalDensity p := by
  classical
  induction T using Finset.induction with
  | empty => simp [fiLocalDensity_one]
  | @insert a s ha ih =>
    have ha_pr : Nat.Prime a := (hT a (Finset.mem_insert_self a s)).1
    have ha_odd : Odd a := (hT a (Finset.mem_insert_self a s)).2
    have hs_T : ∀ p ∈ s, Nat.Prime p ∧ Odd p := fun p hp =>
      hT p (Finset.mem_insert_of_mem hp)
    have hprod_odd : Odd (∏ p ∈ s, p) := odd_prod_of_odd s (fun p hp => (hs_T p hp).2)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      rw [Nat.coprime_prod_right_iff]
      intro p hp
      have hp_pr := (hs_T p hp).1
      exact (Nat.coprime_primes ha_pr hp_pr).mpr (fun heq => ha (heq ▸ hp))
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      fiLocalDensity_mul_of_coprime hcop ha_odd hprod_odd, ih hs_T]

/-- Exact evaluation of the Brun-Hooley sieve weight gap on `fiLocalDensity`:
it equals the `(2*k+1)`-th elementary symmetric polynomial in `{fiLocalDensity p : 3 ≤ p < z}`. -/
lemma brun_gap_sum_eq (z k D : ℕ)
    (hD : ∀ d : ℕ, IsOddSmoothSqf z d → d.primeFactors.card ≤ 2 * k + 1 → d ≤ D) :
    letI := Classical.propDecidable
    ∑ d ∈ (Finset.Icc 1 D).filter (fun d => IsOddSmoothSqf z d),
      (brunWeight z (2 * k) d - brunWeight z (2 * k + 1) d) * fiLocalDensity d =
    ∑ T ∈ (oddPrimesLt z).powersetCard (2 * k + 1), ∏ p ∈ T, fiLocalDensity p := by
  classical
  set S := (Finset.Icc 1 D).filter (fun d => IsOddSmoothSqf z d)
  set S_eq := S.filter (fun d => d.primeFactors.card = 2 * k + 1)
  have hfilter : ∑ d ∈ S, (brunWeight z (2 * k) d - brunWeight z (2 * k + 1) d) * fiLocalDensity d =
      ∑ d ∈ S_eq, fiLocalDensity d := by
    conv_rhs => dsimp only [S_eq]; rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    have hdsmooth : IsOddSmoothSqf z d := (Finset.mem_filter.mp hd).2
    unfold brunWeight
    by_cases hle : d.primeFactors.card ≤ 2 * k
    · have hle1 : d.primeFactors.card ≤ 2 * k + 1 := by omega
      have hne : d.primeFactors.card ≠ 2 * k + 1 := by omega
      simp [hdsmooth, hle, hle1, hne]
    · by_cases heq : d.primeFactors.card = 2 * k + 1
      · have hle1 : d.primeFactors.card ≤ 2 * k + 1 := by omega
        have hsqf : Squarefree d := hdsmooth.2.1
        have hcf_prod : ∀ (T : Finset ℕ), (∀ p ∈ T, Nat.Prime p) →
            ArithmeticFunction.cardFactors (∏ p ∈ T, p) = T.card := by
          intro T hT
          induction T using Finset.induction with
          | empty => simp
          | @insert a s ha ih =>
            have ha_pr : Nat.Prime a := hT a (Finset.mem_insert_self a s)
            have hs_pr : ∀ p ∈ s, Nat.Prime p := fun p hp => hT p (Finset.mem_insert_of_mem hp)
            have hprod_ne : (∏ p ∈ s, p) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr (fun p hp => (hs_pr p hp).ne_zero)
            rw [Finset.prod_insert ha, ArithmeticFunction.cardFactors_mul ha_pr.ne_zero hprod_ne,
              ArithmeticFunction.cardFactors_apply_prime ha_pr, ih hs_pr, Finset.card_insert_of_notMem ha]
            omega
        have hmoeb : (ArithmeticFunction.moebius d : ℝ) = (-1 : ℝ) ^ (2 * k + 1) := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree hsqf]
          have hcf : ArithmeticFunction.cardFactors d = d.primeFactors.card := by
            conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsqf]
            exact hcf_prod d.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1)
          rw [hcf, heq]
          push_cast; rfl
        have hpow_neg : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
          rw [pow_succ, pow_mul]; norm_num
        simp only [hdsmooth, heq, true_and, hmoeb, hpow_neg]
        split_ifs <;> first | omega | ring
      · have hnot1 : ¬ d.primeFactors.card ≤ 2 * k + 1 := by omega
        simp [hdsmooth, hle, hnot1, heq]
  rw [hfilter]
  -- Bijection between S_eq and (oddPrimesLt z).powersetCard (2 * k + 1) via d |-> d.primeFactors
  refine Finset.sum_bij (fun d _ => d.primeFactors) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [S_eq, S, Finset.mem_filter, Finset.mem_Icc] at hd
    rw [Finset.mem_powersetCard]
    refine ⟨?_, hd.2⟩
    intro p hp
    rcases Nat.mem_primeFactors.mp hp with ⟨hp_pr, hpd, _⟩
    have hp_lt : p < z := hd.1.2.2.2 p hp
    have hp_ge3 : 3 ≤ p := by
      have hp2 : p ≠ 2 := by
        intro h2; subst h2
        have hodd := Nat.odd_iff.mp hd.1.2.1
        have : d % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hpd
        omega
      have := hp_pr.two_le; omega
    simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp_ge3, Nat.le_sub_one_of_lt hp_lt⟩, hp_pr⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    simp only [S_eq, S, Finset.mem_filter] at hd₁ hd₂
    rw [← Nat.prod_primeFactors_of_squarefree hd₁.1.2.2.1,
        ← Nat.prod_primeFactors_of_squarefree hd₂.1.2.2.1, heq]
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    set d := ∏ p ∈ T, p
    have hT_info : ∀ p ∈ T, Nat.Prime p ∧ Odd p ∧ p < z := by
      intro p hp
      have hp' := hT.1 hp
      simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc] at hp'
      have hz3 : 3 ≤ z - 1 := le_trans hp'.1.1 hp'.1.2
      exact ⟨hp'.2, hp'.2.odd_of_ne_two (by omega), by omega⟩
    have hd_odd : Odd d := odd_prod_of_odd T (fun p hp => (hT_info p hp).2.1)
    have hd_sqf : Squarefree d := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro q hq hq2
      have hq1 : q ∣ ∏ p ∈ T, p := dvd_trans (dvd_mul_left q q) hq2
      obtain ⟨p, hpT, hqp⟩ := prime_dvd_finset_prod hq T hq1
      have hp_eq : q = p := ((hT_info p hpT).1.eq_one_or_self_of_dvd q hqp).resolve_left hq.ne_one
      subst hp_eq
      have hsplit : ∏ p ∈ T, p = q * ∏ p ∈ T.erase q, p := (Finset.mul_prod_erase T id hpT).symm
      dsimp only [d] at hq2
      rw [hsplit] at hq2
      have hq_rest : q ∣ ∏ p ∈ T.erase q, p := (mul_dvd_mul_iff_left hq.ne_zero).mp hq2
      obtain ⟨p', hp'E, hqp'⟩ := prime_dvd_finset_prod hq (T.erase q) hq_rest
      have hp'T : p' ∈ T := Finset.mem_of_mem_erase hp'E
      have hp'_eq : q = p' := ((hT_info p' hp'T).1.eq_one_or_self_of_dvd q hqp').resolve_left hq.ne_one
      exact (Finset.ne_of_mem_erase hp'E) hp'_eq.symm
    have hd_pf : d.primeFactors = T := by
      ext q
      rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hq_pr, hqd, _⟩
        obtain ⟨p, hpT, hqp⟩ := prime_dvd_finset_prod hq_pr T hqd
        have hp_eq : q = p := ((hT_info p hpT).1.eq_one_or_self_of_dvd q hqp).resolve_left hq_pr.ne_one
        exact hp_eq ▸ hpT
      · intro hqT
        exact ⟨(hT_info q hqT).1, Finset.dvd_prod_of_mem _ hqT, hd_sqf.ne_zero⟩
    have hd_smooth : IsOddSmoothSqf z d := by
      refine ⟨hd_odd, hd_sqf, fun p hp => ?_⟩
      rw [hd_pf] at hp
      exact (hT_info p hp).2.2
    have hd_leD : d ≤ D := hD d hd_smooth (by rw [hd_pf, hT.2])
    refine ⟨d, ?_, hd_pf⟩
    simp only [S_eq, S, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨⟨Nat.pos_of_ne_zero hd_sqf.ne_zero, hd_leD⟩, hd_smooth⟩, by rw [hd_pf, hT.2]⟩
  · intro d hd
    simp only [S_eq, S, Finset.mem_filter] at hd
    have hT : ∀ p ∈ d.primeFactors, Nat.Prime p ∧ Odd p := by
      intro p hp
      rcases Nat.mem_primeFactors.mp hp with ⟨hp_pr, hpd, _⟩
      have hp2 : p ≠ 2 := by
        intro h2; subst h2
        have hodd := Nat.odd_iff.mp hd.1.2.1
        have : d % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hpd
        omega
      exact ⟨hp_pr, hp_pr.odd_of_ne_two hp2⟩
    have hprod := fiLocalDensity_prod_odd_primes d.primeFactors hT
    rwa [Nat.prod_primeFactors_of_squarefree hd.1.2.2.1] at hprod

/-- Exponential decay of the Brun-Hooley sieve weight gap when `8 * S_M ≤ 2 * k + 1`. -/
theorem brun_gap_le_exp_neg (z k D : ℕ)
    (hD : ∀ d : ℕ, IsOddSmoothSqf z d → d.primeFactors.card ≤ 2 * k + 1 → d ≤ D)
    (hSM : 8 * (∑ p ∈ oddPrimesLt z, fiLocalDensity p) ≤ ((2 * k + 1 : ℕ) : ℝ)) :
    letI := Classical.propDecidable
    |∑ d ∈ (Finset.Icc 1 D).filter (fun d => IsOddSmoothSqf z d),
      (brunWeight z (2 * k) d - brunWeight z (2 * k + 1) d) * fiLocalDensity d| ≤
      Real.exp (-((2 * k + 1 : ℕ) : ℝ)) := by
  classical
  rw [brun_gap_sum_eq z k D hD]
  set r : ℕ := 2 * k + 1
  set S_M : ℝ := ∑ p ∈ oddPrimesLt z, fiLocalDensity p
  have hsum_nn : 0 ≤ ∑ T ∈ (oddPrimesLt z).powersetCard r, ∏ p ∈ T, fiLocalDensity p :=
    Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun p _ => fiLocalDensity_nonneg p))
  rw [abs_of_nonneg hsum_nn]
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hmult := factorial_mul_sum_powersetCard_prod_le (oddPrimesLt z) fiLocalDensity
    (fun p _ => fiLocalDensity_nonneg p) r
  have h1 : ∑ T ∈ (oddPrimesLt z).powersetCard r, ∏ p ∈ T, fiLocalDensity p ≤
      S_M ^ r / (r.factorial : ℝ) := (le_div_iff₀ hfac_pos).mpr (by linarith)
  have hSM_le : S_M ≤ (r : ℝ) / 8 := by linarith
  have hSM_nn : 0 ≤ S_M := Finset.sum_nonneg (fun p _ => fiLocalDensity_nonneg p)
  have h2 : S_M ^ r / (r.factorial : ℝ) ≤ ((r : ℝ) ^ r / (r.factorial : ℝ)) * (1 / 8 : ℝ) ^ r := by
    have hpow : S_M ^ r ≤ ((r : ℝ) / 8) ^ r := pow_le_pow_left₀ hSM_nn hSM_le r
    have hdiv := div_le_div_of_nonneg_right hpow hfac_pos.le
    calc S_M ^ r / (r.factorial : ℝ)
        ≤ ((r : ℝ) / 8) ^ r / (r.factorial : ℝ) := hdiv
      _ = ((r : ℝ) ^ r / (r.factorial : ℝ)) * (1 / 8 : ℝ) ^ r := by
          rw [div_pow, one_div, inv_pow]; ring
  have h3 := pow_div_factorial_le_exp r
  have he_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hratio : Real.exp 1 * (1 / 8 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos 1)]
    have hsq : Real.exp 1 * Real.exp 1 < 8 := by nlinarith [Real.exp_pos 1]
    linarith
  have hpow_ratio : Real.exp (r : ℝ) * (1 / 8 : ℝ) ^ r ≤ Real.exp (-(r : ℝ)) := by
    have h1r : Real.exp (r : ℝ) = (Real.exp 1) ^ r := by
      rw [← Real.exp_nat_mul]; simp
    have h2r : Real.exp (-(r : ℝ)) = (Real.exp (-1)) ^ r := by
      rw [← Real.exp_nat_mul]; simp
    rw [h1r, h2r, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hratio r
  calc ∑ T ∈ (oddPrimesLt z).powersetCard r, ∏ p ∈ T, fiLocalDensity p
      ≤ S_M ^ r / (r.factorial : ℝ) := h1
    _ ≤ ((r : ℝ) ^ r / (r.factorial : ℝ)) * (1 / 8 : ℝ) ^ r := h2
    _ ≤ Real.exp (r : ℝ) * (1 / 8 : ℝ) ^ r := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ ≤ Real.exp (-(r : ℝ)) := hpow_ratio

/-! ### Section 3: Congruence-Level Sieve Comparison for `fiOddRep` vs `fiCompWeight` -/

/-- Combined per-divisor Type I error envelope for `fiOddRep` plus `fiCompWeight`. -/
noncomputable def fiCompCombinedTypeIError (x : ℝ) (d : ℕ) : ℝ :=
  (2 * (rho d : ℝ) * Real.sqrt (Real.sqrt x) +
    3 * ((rho d : ℝ) * (d.divisors.card : ℝ) / (d : ℝ)) * Real.sqrt x) * (Real.log x + 1) +
  (36 * ((rho d : ℝ) * (d.divisors.card : ℝ) / Real.sqrt (d : ℝ)) *
    x ^ ((1 : ℝ) / 4) * (Real.log x + 1) +
    10 * (rho d : ℝ) * (d.divisors.card : ℝ) + 4)

lemma fiCompWeight_eq_zero_of_even {n : ℕ} (hev : Even n) : fiCompWeight n = 0 := by
  unfold fiCompWeight
  split_ifs with h0
  · rfl
  · have h2 : 2 ∣ n := even_iff_two_dvd.mp hev
    rw [fiModelWeight_eq_zero_of_even h2, Nat.cast_zero, mul_zero, zero_mul]

/-- Helper: `congSum (fun m => w (q * m)) (N / q) d = congSum w N (q * d)`. -/
private lemma congSum_mul_eq_congSum (w : ℕ → ℝ) (N q d : ℕ) (hq : 1 ≤ q) :
    congSum (fun m => w (q * m)) (N / q) d = congSum w N (q * d) := by
  unfold congSum
  refine Finset.sum_bij (fun m _ => q * m) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    have hqm : q * m ≤ N := by
      have := (Nat.le_div_iff_mul_le hq).mp hm.1.2
      rwa [mul_comm] at this
    exact ⟨⟨Nat.mul_pos hq hm.1.1, hqm⟩, mul_dvd_mul_left q hm.2⟩
  · intro m₁ _ m₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left hq heq
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    have hqn : q ∣ n := dvd_trans (dvd_mul_right q d) hn.2
    refine ⟨n / q, ?_, Nat.mul_div_cancel' hqn⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hdiv_dvd : d ∣ n / q := by
      rcases hn.2 with ⟨k, rfl⟩
      rw [mul_assoc, Nat.mul_div_right _ hq]
      exact dvd_mul_right d k
    exact ⟨⟨Nat.div_pos (Nat.le_of_dvd (by omega) hqn) hq, Nat.div_le_div_right hn.1.2⟩, hdiv_dvd⟩
  · intro _ _; rfl

/-- Helper: `congSum fiCompWeight ⌊x⌋₊ d = ∑ m ∈ Icc 1 (⌊x⌋₊ / d), fiCompWeight (d * m)`. -/
private lemma congSum_fiCompWeight_eq (x : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    congSum fiCompWeight ⌊x⌋₊ d = ∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / d), fiCompWeight (d * m) := by
  unfold congSum
  refine (Finset.sum_bij (fun m _ => d * m) ?_ ?_ ?_ ?_).symm
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hdm : d * m ≤ ⌊x⌋₊ := by
      have := (Nat.le_div_iff_mul_le hd).mp hm.2; rwa [mul_comm] at this
    exact ⟨⟨Nat.mul_pos hd hm.1, hdm⟩, dvd_mul_right d m⟩
  · intro m₁ _ m₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left hd heq
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    refine ⟨n / d, Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hn.2) hd,
      Nat.div_le_div_right hn.1.2⟩, Nat.mul_div_cancel' hn.2⟩
  · intro _ _; rfl

/-- Congruence-level sieve comparison bound for `fiOddRep` vs `fiCompWeight` on multiples of any
odd squarefree `q ≥ 1` with `isRough z q`. -/
theorem fi_siftedCongSum_comparison_bound {x : ℝ} (hx : 4 ≤ x) {q z D : ℕ}
    (hq_odd : Odd q) (hq_sqf : Squarefree q) (hq_rough : isRough z q)
    {lamU lamL : ℕ → ℝ}
    (hU : IsUpperSieveWeight z D lamU) (hL : IsLowerSieveWeight z D lamL) :
    letI := Classical.propDecidable
    let S := (Finset.Icc 1 D).filter (fun d => IsOddSmoothSqf z d)
    |siftedCongSum (fun n => (fiOddRep n : ℝ)) ⌊x⌋₊ q z -
     siftedCongSum fiCompWeight ⌊x⌋₊ q z| ≤
      fiLocalDensity q * fiMainScale x * |∑ d ∈ S, (lamU d - lamL d) * fiLocalDensity d| +
      ∑ d ∈ S, max |lamU d| |lamL d| * fiCompCombinedTypeIError x (q * d) := by
  classical
  have hx1 : 1 ≤ x := by linarith
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq_sqf.ne_zero
  set S := (Finset.Icc 1 D).filter (fun d => IsOddSmoothSqf z d)
  have hcmp := siftedSum_comparison_bounds
    (a := fun m => (fiOddRep (q * m) : ℝ))
    (b := fun m => fiCompWeight (q * m))
    (g := fiLocalDensity) (lamU := lamU) (lamL := lamL)
    (N := ⌊x⌋₊ / q) (z := z) (D := D)
    (X := fiLocalDensity q * fiMainScale x)
    (fun m => Nat.cast_nonneg _)
    (fun m hev => by
      have hev' : Even (q * m) := Even.mul_left hev q
      rw [fiOddRep_eq_zero_of_even hev', Nat.cast_zero])
    (fun m => fiCompWeight_nonneg (q * m))
    (fun m hev => fiCompWeight_eq_zero_of_even (Even.mul_left hev q))
    hU hL
  have hX_nn : 0 ≤ fiLocalDensity q * fiMainScale x :=
    mul_nonneg (fiLocalDensity_nonneg q) (fiMainScale_pos hx1).le
  rw [abs_of_nonneg hX_nn] at hcmp
  have hs1 : siftedSum (fun m => (fiOddRep (q * m) : ℝ)) (⌊x⌋₊ / q) z =
      siftedCongSum (fun n => (fiOddRep n : ℝ)) ⌊x⌋₊ q z := rfl
  have hs2 : siftedSum (fun m => fiCompWeight (q * m)) (⌊x⌋₊ / q) z =
      siftedCongSum fiCompWeight ⌊x⌋₊ q z := rfl
  rw [hs1, hs2] at hcmp
  refine hcmp.trans ?_
  gcongr with d hd
  simp only [Finset.mem_filter, Finset.mem_Icc] at hd
  rcases hd.2 with ⟨hd_odd, hd_sqf, hd_smooth⟩
  have hd1 : 1 ≤ d := hd.1.1
  have hcop : Nat.Coprime q d := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set p := (Nat.gcd q d).minFac
    have hp_pr : p.Prime := Nat.minFac_prime hne
    have hp_dvd : p ∣ Nat.gcd q d := Nat.minFac_dvd _
    have hpq : p ∣ q := dvd_trans hp_dvd (Nat.gcd_dvd_left q d)
    have hpd : p ∣ d := dvd_trans hp_dvd (Nat.gcd_dvd_right q d)
    have hp_lt : p < z := hd_smooth p (Nat.mem_primeFactors.mpr ⟨hp_pr, hpd, hd_sqf.ne_zero⟩)
    exact hq_rough p hp_lt hp_pr hpq
  have hqd_odd : Odd (q * d) := hq_odd.mul hd_odd
  have hqd_sqf : Squarefree (q * d) := (Nat.squarefree_mul hcop).mpr ⟨hq_sqf, hd_sqf⟩
  have hqd1 : 1 ≤ q * d := Nat.mul_pos hq1 hd1
  have hdens : fiLocalDensity d * (fiLocalDensity q * fiMainScale x) =
      fiLocalDensity (q * d) * fiMainScale x := by
    rw [fiLocalDensity_mul_of_coprime hcop hq_odd hd_odd]; ring
  rw [congSum_mul_eq_congSum (fun n => (fiOddRep n : ℝ)) ⌊x⌋₊ q d hq1,
    congSum_mul_eq_congSum fiCompWeight ⌊x⌋₊ q d hq1,
    congSum_fiOddRep_eq_fiCongCount, congSum_fiCompWeight_eq x hqd1, hdens]
  have h1 := abs_fiCongCount_sub_main_le hx hqd_sqf hqd_odd
  have h2 := abs_sum_fiCompWeight_dvd_sub_main_le hx1 hqd1 hqd_odd hqd_sqf
  unfold fiCompCombinedTypeIError
  exact add_le_add h1 h2

/-! ### Section 4: Quantitative Fundamental Lemma -/

/-- Helper: `rho d ≤ d.divisors.card` for every odd squarefree `d ≥ 1`. -/
private lemma rho_le_divisors_card_of_odd_sqf {d : ℕ} (hd_sqf : Squarefree d) (_hd_odd : Odd d) :
    rho d ≤ d.divisors.card := by
  rw [rho_squarefree_eq_prod hd_sqf]
  have hcard : d.divisors.card = ∏ p ∈ d.primeFactors, 2 := by
    rw [Nat.card_divisors hd_sqf.ne_zero]
    apply Finset.prod_congr rfl
    intro p hp
    have hp_pr : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hpd : p ∣ d := (Nat.mem_primeFactors.mp hp).2.1
    have hfac1 : d.factorization p = 1 := by
      have hpos : 0 < d.factorization p := (hp_pr.dvd_iff_one_le_factorization hd_sqf.ne_zero).mp hpd
      have hle1 : d.factorization p ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hsq : p ^ 2 ∣ d := (hp_pr.pow_dvd_iff_le_factorization hd_sqf.ne_zero).mpr (by omega)
        have := (Nat.squarefree_iff_prime_squarefree.mp hd_sqf) p hp_pr (by simpa [sq] using hsq)
        exact this
      omega
    omega
  rw [hcard]
  exact Finset.prod_le_prod (fun p hp => rho_prime_le_two (Nat.mem_primeFactors.mp hp).1)

/-- Helper: `|brunWeight z r d| ≤ 1` for all `z, r, d : ℕ`. -/
private lemma abs_brunWeight_le_one (z r d : ℕ) : |brunWeight z r d| ≤ 1 := by
  unfold brunWeight
  split_ifs
  · exact abs_moebius_le_one d
  · simp

/-- Helper: if `IsOddSmoothSqf z d`, `1 ≤ z`, and `d.primeFactors.card ≤ r`, then `d ≤ z ^ r`. -/
private lemma le_pow_of_isOddSmoothSqf {z r d : ℕ} (hz : 1 ≤ z)
    (hs : IsOddSmoothSqf z d) (hcard : d.primeFactors.card ≤ r) : d ≤ z ^ r := by
  calc d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hs.2.1).symm
    _ ≤ ∏ _p ∈ d.primeFactors, z :=
      Finset.prod_le_prod (fun p hp => le_of_lt (hs.2.2 p hp))
    _ = z ^ d.primeFactors.card := Finset.prod_const z
    _ ≤ z ^ r := Nat.pow_le_pow_right hz hcard

set_option maxHeartbeats 800000 in
/-- Quantitative Fundamental Lemma for `fiOddRep` vs `fiCompWeight` on all odd squarefree
multipliers `q ≤ x^(1/4)` with `isRough z₀ q`. -/
theorem fundamental_lemma_fi_cong :
    ∃ C_err X₀ : ℝ, 0 < C_err ∧ 16 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        ∃ z₀ : ℕ, 16 ≤ z₀ ∧ (Real.log x) ^ 20 ≤ (z₀ : ℝ) ∧ (z₀ : ℝ) ≤ x ^ ((1 : ℝ) / 100) ∧
          ∀ q : ℕ, Odd q → Squarefree q → (q : ℝ) ≤ x ^ ((1 : ℝ) / 4) → isRough z₀ q →
            |siftedCongSum (fun n => (fiOddRep n : ℝ)) ⌊x⌋₊ q z₀ -
             siftedCongSum fiCompWeight ⌊x⌋₊ q z₀| ≤
              fiLocalDensity q * fiMainScale x / (Real.log x) ^ 6 +
              C_err * (x ^ ((11 : ℝ) / 20) / (q : ℝ) + x ^ ((2 : ℝ) / 5)) := by
  obtain ⟨C_M, hCM1, hMertens⟩ := sum_fiLocalDensity_oddPrimesLt_le
  obtain ⟨C_d, hCd_pos, hdiv_bound⟩ := divisor_card_le_rpow (ε := (1 : ℝ) / 60) (by norm_num)
  set C_err : ℝ := 50000 * C_d ^ 2 + 1000 * C_d + 100
  have hCerr_pos : 0 < C_err := by positivity
  -- Elementary bound: log t ≤ (1/a) * t^a for a > 0, t > 0.
  have hlog_le_rpow : ∀ (a t : ℝ), 0 < a → 0 < t → Real.log t ≤ (1 / a) * t ^ a := by
    intro a t ha ht
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht a)
    rw [Real.log_rpow ht] at h1
    have h2 : a * Real.log t ≤ t ^ a := by linarith
    calc Real.log t = (1 / a) * (a * Real.log t) := by field_simp [ha.ne']
      _ ≤ (1 / a) * t ^ a := mul_le_mul_of_nonneg_left h2 (by positivity)
  set A0 : ℝ := 100 * C_M + 100
  have hA0_pos : 0 < A0 := by positivity
  set L0 : ℝ := max 100 (20000000 * A0 ^ 2)
  set X₀ : ℝ := Real.exp L0
  have hL0_ge100 : 100 ≤ L0 := le_max_left _ _
  have hX0_ge16 : 16 ≤ X₀ := by
    have h1 : (100 : ℝ) + 1 ≤ Real.exp 100 := by
      have := Real.add_one_le_exp (100 : ℝ); linarith
    have h2 : Real.exp 100 ≤ Real.exp L0 := Real.exp_le_exp.mpr hL0_ge100
    linarith
  refine ⟨C_err, X₀, hCerr_pos, hX0_ge16, fun x hx => ?_⟩
  have hx16 : 16 ≤ x := hX0_ge16.trans hx
  have hx4 : 4 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_geL0 : L0 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos L0) hx
    rwa [Real.log_exp] at this
  have hlogx_ge100 : 100 ≤ Real.log x := hL0_ge100.trans hlogx_geL0
  have hlogx_pos : 0 < Real.log x := by linarith
  have hllx_pos : 0 < Real.log (Real.log x) := Real.log_pos (by linarith)
  set k : ℕ := ⌈4 * C_M * (Real.log (Real.log x) + 1) + 4 * Real.log (Real.log x)⌉₊ + 10
  set r : ℕ := 2 * k + 1
  set D : ℕ := ⌊x ^ ((1 : ℝ) / 10)⌋₊
  set z₀ : ℕ := ⌊x ^ ((1 : ℝ) / (10 * (r : ℝ)))⌋₊
  have hr_ge21 : 21 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_ge_ceil : 8 * C_M * (Real.log (Real.log x) + 1) + 8 * Real.log (Real.log x) ≤ (r : ℝ) := by
    have h1 : 4 * C_M * (Real.log (Real.log x) + 1) + 4 * Real.log (Real.log x) ≤
        ((⌈4 * C_M * (Real.log (Real.log x) + 1) + 4 * Real.log (Real.log x)⌉₊ : ℕ) : ℝ) :=
      Nat.le_ceil _
    have hr_cast : (r : ℝ) =
        2 * ((⌈4 * C_M * (Real.log (Real.log x) + 1) + 4 * Real.log (Real.log x)⌉₊ : ℕ) : ℝ) + 21 := by
      dsimp only [r, k]; push_cast; ring
    linarith
  have hr_le : (r : ℝ) ≤ A0 * Real.log (Real.log x) := by
    have h1 : ((⌈4 * C_M * (Real.log (Real.log x) + 1) + 4 * Real.log (Real.log x)⌉₊ : ℕ) : ℝ) ≤
        (4 * C_M * (Real.log (Real.log x) + 1) + 4 * Real.log (Real.log x)) + 1 := by
      have hnn : 0 ≤ 4 * C_M * (Real.log (Real.log x) + 1) + 4 * Real.log (Real.log x) := by positivity
      exact (Nat.ceil_lt_add_one hnn).le
    have hr_cast : (r : ℝ) =
        2 * ((⌈4 * C_M * (Real.log (Real.log x) + 1) + 4 * Real.log (Real.log x)⌉₊ : ℕ) : ℝ) + 21 := by
      dsimp only [r, k]; push_cast; ring
    have hllx_ge2 : 2 ≤ Real.log (Real.log x) := by
      have h1 : Real.exp 2 ≤ 100 := by
        have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      have h2 := Real.log_le_log (Real.exp_pos 2) (h1.trans hlogx_ge100)
      rwa [Real.log_exp] at h2
    dsimp only [A0]
    nlinarith
  -- Show (log x) / (10 * r) ≥ 25 * log (log x)
  have hexp_ge : 25 * Real.log (Real.log x) ≤ Real.log x / (10 * (r : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hll_le : Real.log (Real.log x) ≤ 4 * (Real.log x) ^ ((1 : ℝ) / 4) := by
      have := hlog_le_rpow ((1 : ℝ) / 4) (Real.log x) (by norm_num) hlogx_pos
      linarith
    have hll_sq : (Real.log (Real.log x)) ^ 2 ≤ 16 * (Real.log x) ^ ((1 : ℝ) / 2) := by
      have h1 : (Real.log (Real.log x)) ^ 2 ≤ (4 * (Real.log x) ^ ((1 : ℝ) / 4)) ^ 2 :=
        pow_le_pow_left₀ hllx_pos.le hll_le 2
      have h2 : (4 * (Real.log x) ^ ((1 : ℝ) / 4)) ^ 2 = 16 * (Real.log x) ^ ((1 : ℝ) / 2) := by
        rw [mul_pow]
        have h4 : (4 : ℝ) ^ 2 = 16 := by norm_num
        rw [h4]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlogx_pos.le]; norm_num
      linarith
    have hA0_le : 4000 * A0 ≤ (Real.log x) ^ ((1 : ℝ) / 2) := by
      have h1 : 20000000 * A0 ^ 2 ≤ Real.log x := (le_max_right _ _).trans hlogx_geL0
      have h2 : (4000 * A0) ^ 2 ≤ Real.log x := by nlinarith
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt (by positivity) hlogx_pos.le).mpr h2
    have hprod_sqrt : (Real.log x) ^ ((1 : ℝ) / 2) * (Real.log x) ^ ((1 : ℝ) / 2) = Real.log x := by
      rw [← Real.rpow_add hlogx_pos]; norm_num
    calc 25 * Real.log (Real.log x) * (10 * (r : ℝ))
        = 250 * (r : ℝ) * Real.log (Real.log x) := by ring
      _ ≤ 250 * (A0 * Real.log (Real.log x)) * Real.log (Real.log x) := by
          gcongr
      _ = 250 * A0 * (Real.log (Real.log x)) ^ 2 := by ring
      _ ≤ 250 * A0 * (16 * (Real.log x) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hll_sq (by positivity)
      _ = (4000 * A0) * (Real.log x) ^ ((1 : ℝ) / 2) := by ring
      _ ≤ (Real.log x) ^ ((1 : ℝ) / 2) * (Real.log x) ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hA0_le (Real.rpow_nonneg hlogx_pos.le _)
      _ = Real.log x := hprod_sqrt
  have hz0_real_ge : (Real.log x) ^ 20 + 1 ≤ x ^ ((1 : ℝ) / (10 * (r : ℝ))) := by
    have h1 : Real.exp (25 * Real.log (Real.log x)) ≤ x ^ ((1 : ℝ) / (10 * (r : ℝ))) := by
      rw [Real.rpow_def_of_pos hx_pos]
      exact Real.exp_le_exp.mpr (by rwa [mul_one_div])
    have h2 : Real.exp (25 * Real.log (Real.log x)) = (Real.log x) ^ (25 : ℕ) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hlogx_pos]; push_cast; ring_nf
    rw [h2] at h1
    have h3 : (Real.log x) ^ 20 + 1 ≤ (Real.log x) ^ 25 := by
      have hpow5 : (2 : ℝ) ≤ (Real.log x) ^ 5 := by
        calc (2 : ℝ) ≤ 100 ^ 5 := by norm_num
          _ ≤ (Real.log x) ^ 5 := pow_le_pow_left₀ (by norm_num) hlogx_ge100 5
      have hpow20 : (1 : ℝ) ≤ (Real.log x) ^ 20 := one_le_pow₀ (by linarith)
      have hsplit : (Real.log x) ^ 25 = (Real.log x) ^ 20 * (Real.log x) ^ 5 := by ring
      nlinarith
    linarith
  have hz0_ge_log20 : (Real.log x) ^ 20 ≤ (z₀ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (x ^ ((1 : ℝ) / (10 * (r : ℝ))))
    dsimp only [z₀]; linarith
  have hz0_ge16 : 16 ≤ z₀ := by
    have h1 : (16 : ℝ) ≤ (Real.log x) ^ 20 := by
      calc (16 : ℝ) ≤ 100 ^ 20 := by norm_num
        _ ≤ (Real.log x) ^ 20 := pow_le_pow_left₀ (by norm_num) hlogx_ge100 20
    exact_mod_cast (h1.trans hz0_ge_log20)
  have hz0_le_x100 : (z₀ : ℝ) ≤ x ^ ((1 : ℝ) / 100) := by
    have h1 : (z₀ : ℝ) ≤ x ^ ((1 : ℝ) / (10 * (r : ℝ))) :=
      Nat.floor_le (Real.rpow_nonneg hx_pos.le _)
    have hexp_le : (1 : ℝ) / (10 * (r : ℝ)) ≤ (1 : ℝ) / 100 := by
      apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
      have : (21 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge21
      linarith
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hx1 hexp_le)
  have hz0_le_x : (z₀ : ℝ) ≤ x := by
    exact hz0_le_x100.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 : ℝ) / 100 ≤ 1)).trans
      (by rw [Real.rpow_one]))
  -- Verify z₀ ^ r ≤ D so Brun weights are supported on [1, D]
  have hz0_pow_leD : ∀ d : ℕ, IsOddSmoothSqf z₀ d → d.primeFactors.card ≤ r → d ≤ D := by
    intro d hd hcard
    have hd_le_pow : d ≤ z₀ ^ r := le_pow_of_isOddSmoothSqf (by omega : 1 ≤ z₀) hd hcard
    have hpow_le : ((z₀ ^ r : ℕ) : ℝ) ≤ x ^ ((1 : ℝ) / 10) := by
      rw [Nat.cast_pow]
      have h1 : (z₀ : ℝ) ≤ x ^ ((1 : ℝ) / (10 * (r : ℝ))) :=
        Nat.floor_le (Real.rpow_nonneg hx_pos.le _)
      calc (z₀ : ℝ) ^ r
          ≤ (x ^ ((1 : ℝ) / (10 * (r : ℝ)))) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 r
        _ = x ^ ((1 : ℝ) / (10 * (r : ℝ)) * (r : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
        _ = x ^ ((1 : ℝ) / 10) := by
            congr 1; field_simp [hr_pos.ne']
    exact hd_le_pow.trans (Nat.le_floor hpow_le)
  have hU : IsUpperSieveWeight z₀ D (brunWeight z₀ (2 * k)) :=
    brunWeight_isUpper_even z₀ k D (fun d hd hc => hz0_pow_leD d hd (by omega))
  have hL : IsLowerSieveWeight z₀ D (brunWeight z₀ (2 * k + 1)) :=
    brunWeight_isLower_odd z₀ k D hz0_pow_leD
  -- Brun sieve gap bound: ≤ (log x)^(-6)
  have hSM_bound : 8 * (∑ p ∈ oddPrimesLt z₀, fiLocalDensity p) ≤ (r : ℝ) := by
    have hm := hMertens z₀ hz0_ge16
    have hll_le : Real.log (Real.log (z₀ : ℝ)) ≤ Real.log (Real.log x) := by
      have hz0_gt1 : (1 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 1 < z₀)
      exact Real.log_le_log (Real.log_pos hz0_gt1) (Real.log_le_log (by positivity) hz0_le_x)
    have h1 : ∑ p ∈ oddPrimesLt z₀, fiLocalDensity p ≤ C_M * (Real.log (Real.log x) + 1) :=
      hm.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    linarith
  have hgap_exp :
      letI := Classical.propDecidable
      |∑ d ∈ (Finset.Icc 1 D).filter (fun d => IsOddSmoothSqf z₀ d),
        (brunWeight z₀ (2 * k) d - brunWeight z₀ (2 * k + 1) d) * fiLocalDensity d| ≤
        1 / (Real.log x) ^ 6 := by
    have h1 := brun_gap_le_exp_neg z₀ k D hz0_pow_leD hSM_bound
    have h2 : Real.exp (-(r : ℝ)) ≤ 1 / (Real.log x) ^ 6 := by
      have hr6 : 6 * Real.log (Real.log x) ≤ (r : ℝ) := by
        have hnn : 0 ≤ 8 * C_M * (Real.log (Real.log x) + 1) := by positivity
        linarith
      have hexp6 : Real.exp (-(r : ℝ)) ≤ Real.exp (-(6 * Real.log (Real.log x))) :=
        Real.exp_le_exp.mpr (by linarith)
      have heq6 : Real.exp (-(6 * Real.log (Real.log x))) = 1 / (Real.log x) ^ 6 := by
        rw [Real.exp_neg, one_div]
        congr 1
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hlogx_pos]
        push_cast; ring_nf
      linarith
    exact h1.trans h2
  -- Package the result for every odd squarefree q ≤ x^(1/4) with isRough z₀ q
  refine ⟨z₀, hz0_ge16, hz0_ge_log20, hz0_le_x100, fun q hq_odd hq_sqf hq_le hq_rough => ?_⟩
  classical
  have hcmp := fi_siftedCongSum_comparison_bound hx4 hq_odd hq_sqf hq_rough hU hL
  set S := (Finset.Icc 1 D).filter (fun d => IsOddSmoothSqf z₀ d)
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq_sqf.ne_zero
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hD_le : (D : ℝ) ≤ x ^ ((1 : ℝ) / 10) := Nat.floor_le (Real.rpow_nonneg hx_pos.le _)
  have hlogx1_le : Real.log x + 1 ≤ 121 * x ^ ((1 : ℝ) / 120) := by
    have h1 := hlog_le_rpow ((1 : ℝ) / 120) x (by norm_num) hx_pos
    have h2 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 120) := Real.one_le_rpow hx1 (by norm_num)
    linarith
  -- Bound the main-term gap
  have hmain_gap :
      fiLocalDensity q * fiMainScale x *
        |∑ d ∈ S, (brunWeight z₀ (2 * k) d - brunWeight z₀ (2 * k + 1) d) * fiLocalDensity d| ≤
      fiLocalDensity q * fiMainScale x / (Real.log x) ^ 6 := by
    have hnn : 0 ≤ fiLocalDensity q * fiMainScale x :=
      mul_nonneg (fiLocalDensity_nonneg q) (fiMainScale_pos hx1).le
    calc fiLocalDensity q * fiMainScale x *
          |∑ d ∈ S, (brunWeight z₀ (2 * k) d - brunWeight z₀ (2 * k + 1) d) * fiLocalDensity d|
        ≤ fiLocalDensity q * fiMainScale x * (1 / (Real.log x) ^ 6) :=
          mul_le_mul_of_nonneg_left hgap_exp hnn
      _ = fiLocalDensity q * fiMainScale x / (Real.log x) ^ 6 := by ring
  -- Bound the Type I remainder sum over d ∈ S
  have hrem_sum :
      ∑ d ∈ S, max |brunWeight z₀ (2 * k) d| |brunWeight z₀ (2 * k + 1) d| *
        fiCompCombinedTypeIError x (q * d) ≤
      C_err * (x ^ ((11 : ℝ) / 20) / (q : ℝ) + x ^ ((2 : ℝ) / 5)) := by
    -- Pointwise bound on fiCompCombinedTypeIError x (q * d) for d ∈ S
    have hpt : ∀ d ∈ S,
        max |brunWeight z₀ (2 * k) d| |brunWeight z₀ (2 * k + 1) d| *
          fiCompCombinedTypeIError x (q * d) ≤
        (242 * C_d + 4366 * C_d ^ 2 + 4) * x ^ ((3 : ℝ) / 10) +
        (363 * C_d ^ 2) * x ^ ((65 : ℝ) / 120) / (q : ℝ) * (1 / (d : ℝ)) := by
      intro d hd
      dsimp only [S] at hd
      simp only [Finset.mem_filter, Finset.mem_Icc] at hd
      rcases hd with ⟨⟨hd1, hdD⟩, hd_odd, hd_sqf, hd_smooth⟩
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hcop : Nat.Coprime q d := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        set p := (Nat.gcd q d).minFac
        have hp_pr : p.Prime := Nat.minFac_prime hne
        have hp_dvd : p ∣ Nat.gcd q d := Nat.minFac_dvd _
        have hpq : p ∣ q := dvd_trans hp_dvd (Nat.gcd_dvd_left q d)
        have hpd : p ∣ d := dvd_trans hp_dvd (Nat.gcd_dvd_right q d)
        have hp_lt : p < z₀ := hd_smooth p (Nat.mem_primeFactors.mpr ⟨hp_pr, hpd, hd_sqf.ne_zero⟩)
        exact hq_rough p hp_lt hp_pr hpq
      have hqd_odd : Odd (q * d) := hq_odd.mul hd_odd
      have hqd_sqf : Squarefree (q * d) := (Nat.squarefree_mul hcop).mpr ⟨hq_sqf, hd_sqf⟩
      have hqd1 : 1 ≤ q * d := Nat.mul_pos hq1 hd1
      have hqd_le_x : ((q * d : ℕ) : ℝ) ≤ x := by
        push_cast
        have hd_le_x10 : (d : ℝ) ≤ x ^ ((1 : ℝ) / 10) := (by exact_mod_cast hdD : (d : ℝ) ≤ (D : ℝ)).trans hD_le
        calc (q : ℝ) * (d : ℝ) ≤ x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 10) :=
              mul_le_mul hq_le hd_le_x10 hd_pos.le (Real.rpow_nonneg hx_pos.le _)
          _ = x ^ ((7 : ℝ) / 20) := by rw [← Real.rpow_add hx_pos]; norm_num
          _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
          _ = x := Real.rpow_one x
      have htau : ((q * d).divisors.card : ℝ) ≤ C_d * x ^ ((1 : ℝ) / 60) := by
        have h1 := hdiv_bound (q * d) hqd1
        have h2 : ((q * d : ℕ) : ℝ) ^ ((1 : ℝ) / 60) ≤ x ^ ((1 : ℝ) / 60) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hqd_le_x (by norm_num)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hCd_pos.le)
      have hrho : (rho (q * d) : ℝ) ≤ C_d * x ^ ((1 : ℝ) / 60) :=
        (by exact_mod_cast rho_le_divisors_card_of_odd_sqf hqd_sqf hqd_odd :
          (rho (q * d) : ℝ) ≤ ((q * d).divisors.card : ℝ)).trans htau
      have hrho_tau : (rho (q * d) : ℝ) * ((q * d).divisors.card : ℝ) ≤ C_d ^ 2 * x ^ ((1 : ℝ) / 30) := by
        calc (rho (q * d) : ℝ) * ((q * d).divisors.card : ℝ)
            ≤ (C_d * x ^ ((1 : ℝ) / 60)) * (C_d * x ^ ((1 : ℝ) / 60)) :=
              mul_le_mul hrho htau (Nat.cast_nonneg _) (by positivity)
          _ = C_d ^ 2 * (x ^ ((1 : ℝ) / 60) * x ^ ((1 : ℝ) / 60)) := by ring
          _ = C_d ^ 2 * x ^ ((1 : ℝ) / 30) := by rw [← Real.rpow_add hx_pos]; norm_num
      have hmax_le1 : max |brunWeight z₀ (2 * k) d| |brunWeight z₀ (2 * k + 1) d| ≤ 1 :=
        max_le (abs_brunWeight_le_one z₀ (2 * k) d) (abs_brunWeight_le_one z₀ (2 * k + 1) d)
      have hE_nn : 0 ≤ fiCompCombinedTypeIError x (q * d) := by
        unfold fiCompCombinedTypeIError
        have hlog_nn : 0 ≤ Real.log x + 1 := by linarith
        positivity
      have hstep1 : max |brunWeight z₀ (2 * k) d| |brunWeight z₀ (2 * k + 1) d| *
          fiCompCombinedTypeIError x (q * d) ≤ fiCompCombinedTypeIError x (q * d) := by
        calc _ ≤ 1 * fiCompCombinedTypeIError x (q * d) := mul_le_mul_of_nonneg_right hmax_le1 hE_nn
          _ = fiCompCombinedTypeIError x (q * d) := one_mul _
      -- Bound each of the 4 terms in fiCompCombinedTypeIError x (q * d)
      have hsqrt_x : Real.sqrt x = x ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow x
      have hsqrt_sqrt_x : Real.sqrt (Real.sqrt x) = x ^ ((1 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]; norm_num
      have ht1 : 2 * (rho (q * d) : ℝ) * Real.sqrt (Real.sqrt x) * (Real.log x + 1) ≤
          242 * C_d * x ^ ((3 : ℝ) / 10) := by
        rw [hsqrt_sqrt_x]
        calc 2 * (rho (q * d) : ℝ) * x ^ ((1 : ℝ) / 4) * (Real.log x + 1)
            ≤ 2 * (C_d * x ^ ((1 : ℝ) / 60)) * x ^ ((1 : ℝ) / 4) * (121 * x ^ ((1 : ℝ) / 120)) := by
              have hlog_nn : 0 ≤ Real.log x + 1 := by linarith
              gcongr
          _ = 242 * C_d * (x ^ ((1 : ℝ) / 60) * x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 120)) := by ring
          _ = 242 * C_d * x ^ ((11 : ℝ) / 40) := by
              rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
          _ ≤ 242 * C_d * x ^ ((3 : ℝ) / 10) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by positivity)
      have ht2 : 3 * ((rho (q * d) : ℝ) * ((q * d).divisors.card : ℝ) / ((q * d : ℕ) : ℝ)) *
          Real.sqrt x * (Real.log x + 1) ≤
          (363 * C_d ^ 2) * x ^ ((65 : ℝ) / 120) / (q : ℝ) * (1 / (d : ℝ)) := by
        rw [hsqrt_x, Nat.cast_mul]
        calc 3 * ((rho (q * d) : ℝ) * ((q * d).divisors.card : ℝ) / ((q : ℝ) * (d : ℝ))) *
              x ^ ((1 : ℝ) / 2) * (Real.log x + 1)
            ≤ 3 * (C_d ^ 2 * x ^ ((1 : ℝ) / 30) / ((q : ℝ) * (d : ℝ))) *
              x ^ ((1 : ℝ) / 2) * (121 * x ^ ((1 : ℝ) / 120)) := by
              have hlog_nn : 0 ≤ Real.log x + 1 := by linarith
              gcongr
          _ = (363 * C_d ^ 2) * (x ^ ((1 : ℝ) / 30) * x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 120)) /
              (q : ℝ) * (1 / (d : ℝ)) := by ring
          _ = (363 * C_d ^ 2) * x ^ ((65 : ℝ) / 120) / (q : ℝ) * (1 / (d : ℝ)) := by
              rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
      have ht3 : 36 * ((rho (q * d) : ℝ) * ((q * d).divisors.card : ℝ) / Real.sqrt ((q * d : ℕ) : ℝ)) *
          x ^ ((1 : ℝ) / 4) * (Real.log x + 1) ≤
          4356 * C_d ^ 2 * x ^ ((3 : ℝ) / 10) := by
        have hsqrt_qd_ge1 : 1 ≤ Real.sqrt ((q * d : ℕ) : ℝ) := by
          rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _), one_pow]
          exact_mod_cast hqd1
        have hdiv_le : (rho (q * d) : ℝ) * ((q * d).divisors.card : ℝ) / Real.sqrt ((q * d : ℕ) : ℝ) ≤
            C_d ^ 2 * x ^ ((1 : ℝ) / 30) := by
          calc _ ≤ (rho (q * d) : ℝ) * ((q * d).divisors.card : ℝ) / 1 :=
                div_le_div_of_nonneg_left (by positivity) zero_lt_one hsqrt_qd_ge1
            _ = (rho (q * d) : ℝ) * ((q * d).divisors.card : ℝ) := div_one _
            _ ≤ C_d ^ 2 * x ^ ((1 : ℝ) / 30) := hrho_tau
        calc 36 * ((rho (q * d) : ℝ) * ((q * d).divisors.card : ℝ) / Real.sqrt ((q * d : ℕ) : ℝ)) *
              x ^ ((1 : ℝ) / 4) * (Real.log x + 1)
            ≤ 36 * (C_d ^ 2 * x ^ ((1 : ℝ) / 30)) * x ^ ((1 : ℝ) / 4) * (121 * x ^ ((1 : ℝ) / 120)) := by
              have hlog_nn : 0 ≤ Real.log x + 1 := by linarith
              have h1 : 36 * ((rho (q * d) : ℝ) * ((q * d).divisors.card : ℝ) / Real.sqrt ((q * d : ℕ) : ℝ)) *
                  x ^ ((1 : ℝ) / 4) ≤ 36 * (C_d ^ 2 * x ^ ((1 : ℝ) / 30)) * x ^ ((1 : ℝ) / 4) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_le (by norm_num))
                  (Real.rpow_nonneg hx_pos.le _)
              exact mul_le_mul h1 hlogx1_le hlog_nn (by positivity)
          _ = 4356 * C_d ^ 2 * (x ^ ((1 : ℝ) / 30) * x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 120)) := by ring
          _ = 4356 * C_d ^ 2 * x ^ ((35 : ℝ) / 120) := by
              rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
          _ ≤ 4356 * C_d ^ 2 * x ^ ((3 : ℝ) / 10) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by positivity)
      have ht4 : 10 * (rho (q * d) : ℝ) * ((q * d).divisors.card : ℝ) + 4 ≤
          (10 * C_d ^ 2 + 4) * x ^ ((3 : ℝ) / 10) := by
        have hx130 : x ^ ((1 : ℝ) / 30) ≤ x ^ ((3 : ℝ) / 10) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        have hx310 : 1 ≤ x ^ ((3 : ℝ) / 10) := Real.one_le_rpow hx1 (by norm_num)
        nlinarith
      refine hstep1.trans ?_
      unfold fiCompCombinedTypeIError
      linarith
    have hsub : S ⊆ Finset.Icc 1 D := Finset.filter_subset _ _
    have hD_pos : 1 ≤ D := Nat.le_floor (Real.one_le_rpow hx1 (by norm_num))
    have hharm : ∑ d ∈ S, (1 : ℝ) / (d : ℝ) ≤ 121 * x ^ ((1 : ℝ) / 120) := by
      have h1 : ∑ d ∈ S, (1 : ℝ) / (d : ℝ) ≤ ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      have h2 := sum_Icc_one_div_le_log_add_one D hD_pos
      have hlogD : Real.log (D : ℝ) ≤ Real.log x :=
        Real.log_le_log (by exact_mod_cast hD_pos)
          (hD_le.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 : ℝ) / 10 ≤ 1)).trans
            (by rw [Real.rpow_one])))
      linarith
    have hScard : (S.card : ℝ) ≤ x ^ ((1 : ℝ) / 10) := by
      have hc : S.card ≤ D := by
        have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; omega
      exact (by exact_mod_cast hc : (S.card : ℝ) ≤ (D : ℝ)).trans hD_le
    calc ∑ d ∈ S, max |brunWeight z₀ (2 * k) d| |brunWeight z₀ (2 * k + 1) d| *
            fiCompCombinedTypeIError x (q * d)
        ≤ ∑ d ∈ S, ((242 * C_d + 4366 * C_d ^ 2 + 4) * x ^ ((3 : ℝ) / 10) +
            (363 * C_d ^ 2) * x ^ ((65 : ℝ) / 120) / (q : ℝ) * (1 / (d : ℝ))) :=
          Finset.sum_le_sum hpt
      _ = (S.card : ℝ) * ((242 * C_d + 4366 * C_d ^ 2 + 4) * x ^ ((3 : ℝ) / 10)) +
          ((363 * C_d ^ 2) * x ^ ((65 : ℝ) / 120) / (q : ℝ)) * (∑ d ∈ S, (1 : ℝ) / (d : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ x ^ ((1 : ℝ) / 10) * ((242 * C_d + 4366 * C_d ^ 2 + 4) * x ^ ((3 : ℝ) / 10)) +
          ((363 * C_d ^ 2) * x ^ ((65 : ℝ) / 120) / (q : ℝ)) * (121 * x ^ ((1 : ℝ) / 120)) := by
          gcongr
      _ = (242 * C_d + 4366 * C_d ^ 2 + 4) * (x ^ ((1 : ℝ) / 10) * x ^ ((3 : ℝ) / 10)) +
          (43923 * C_d ^ 2) * (x ^ ((65 : ℝ) / 120) * x ^ ((1 : ℝ) / 120)) / (q : ℝ) := by ring
      _ = (242 * C_d + 4366 * C_d ^ 2 + 4) * x ^ ((2 : ℝ) / 5) +
          (43923 * C_d ^ 2) * x ^ ((11 : ℝ) / 20) / (q : ℝ) := by
          rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
      _ ≤ C_err * (x ^ ((11 : ℝ) / 20) / (q : ℝ) + x ^ ((2 : ℝ) / 5)) := by
          dsimp only [C_err]
          have h1 : 0 ≤ x ^ ((2 : ℝ) / 5) := Real.rpow_nonneg hx_pos.le _
          have h2 : 0 ≤ x ^ ((11 : ℝ) / 20) / (q : ℝ) := by positivity
          have hCd2 : 0 ≤ C_d ^ 2 := sq_nonneg C_d
          have hrew : (43923 * C_d ^ 2) * x ^ ((11 : ℝ) / 20) / (q : ℝ) =
              (43923 * C_d ^ 2) * (x ^ ((11 : ℝ) / 20) / (q : ℝ)) := by ring
          rw [hrew]
          nlinarith
  exact hcmp.trans (add_le_add hmain_gap hrem_sum)

/-- Corollary at `q = 1`: quantitative Fundamental Lemma for `siftedSum` comparing
`fiOddRep` against `fiCompWeight`. -/
theorem fundamental_lemma_fi :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        ∃ z₀ : ℕ, 16 ≤ z₀ ∧ (Real.log x) ^ 20 ≤ (z₀ : ℝ) ∧ (z₀ : ℝ) ≤ x ^ ((1 : ℝ) / 100) ∧
          |siftedSum (fun n => (fiOddRep n : ℝ)) ⌊x⌋₊ z₀ -
           siftedSum fiCompWeight ⌊x⌋₊ z₀| ≤
            x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 4 := by
  obtain ⟨C_err, X₁, hCerr_pos, hX1, hcong⟩ := fundamental_lemma_fi_cong
  set X₀ : ℝ := max X₁ ((4 * C_err * 40 ^ 4 + 4) ^ 10 + Real.exp 100)
  have hX0_ge16 : 16 ≤ X₀ := hX1.trans (le_max_left _ _)
  refine ⟨X₀, hX0_ge16, fun x hx => ?_⟩
  have hx1 : X₁ ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hx_ge1 : 1 ≤ x := by linarith
  obtain ⟨z₀, hz16, hz_log, hz_ub, hbound⟩ := hcong x hx1
  refine ⟨z₀, hz16, hz_log, hz_ub, ?_⟩
  have h1 := hbound 1 odd_one squarefree_one (by simpa using Real.one_le_rpow hx_ge1 (by norm_num))
    (isRough_one z₀)
  rw [siftedCongSum_one, siftedCongSum_one, fiLocalDensity_one, one_mul, Nat.cast_one, div_one] at h1
  have hms_le : fiMainScale x ≤ x ^ ((3 : ℝ) / 4) := by
    unfold fiMainScale
    have hI : fiIntegral ≤ 1 := fiIntegral_le_one
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hcoeff : 4 / Real.pi ^ 2 * fiIntegral ≤ 1 := by
      have h4 : 4 / Real.pi ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos Real.pi_pos)]; nlinarith
      nlinarith [fiIntegral_pos]
    have hx34 : 0 ≤ x ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hx_pos.le _
    nlinarith
  have hlogx_ge100 : 100 ≤ Real.log x := by
    have hge : Real.exp 100 ≤ x := by
      have h2 := (le_max_right X₁ ((4 * C_err * 40 ^ 4 + 4) ^ 10 + Real.exp 100)).trans hx
      have hnn : 0 ≤ (4 * C_err * 40 ^ 4 + 4) ^ 10 := by positivity
      linarith
    have := Real.log_le_log (Real.exp_pos 100) hge
    rwa [Real.log_exp] at this
  have hlogx_pos : 0 < Real.log x := by linarith
  have hpart1 : fiMainScale x / (Real.log x) ^ 6 ≤ (1 / 2 : ℝ) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 4) := by
    have hden : 2 * (Real.log x) ^ 4 ≤ (Real.log x) ^ 6 := by
      have hsq : 2 ≤ (Real.log x) ^ 2 := by nlinarith
      have h4 : 0 ≤ (Real.log x) ^ 4 := by positivity
      have hsplit : (Real.log x) ^ 6 = (Real.log x) ^ 4 * (Real.log x) ^ 2 := by ring
      nlinarith
    calc fiMainScale x / (Real.log x) ^ 6
        ≤ x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 6 :=
          div_le_div_of_nonneg_right hms_le (by positivity)
      _ ≤ x ^ ((3 : ℝ) / 4) / (2 * (Real.log x) ^ 4) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hx_pos.le _) (by positivity) hden
      _ = (1 / 2 : ℝ) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 4) := by ring
  have hpart2 : C_err * (x ^ ((11 : ℝ) / 20) + x ^ ((2 : ℝ) / 5)) ≤
      (1 / 2 : ℝ) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 4) := by
    have hx25_le : x ^ ((2 : ℝ) / 5) ≤ x ^ ((11 : ℝ) / 20) :=
      Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)
    have hlog4 : (Real.log x) ^ 4 ≤ 40 ^ 4 * x ^ ((1 : ℝ) / 10) := by
      have hl1 : Real.log x ≤ 40 * x ^ ((1 : ℝ) / 40) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 40))
        rw [Real.log_rpow hx_pos] at h
        linarith
      calc (Real.log x) ^ 4 ≤ (40 * x ^ ((1 : ℝ) / 40)) ^ 4 :=
            pow_le_pow_left₀ hlogx_pos.le hl1 4
        _ = 40 ^ 4 * (x ^ ((1 : ℝ) / 40)) ^ 4 := by ring
        _ = 40 ^ 4 * x ^ ((1 : ℝ) / 10) := by
            congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hx110_ge : 4 * C_err * 40 ^ 4 ≤ x ^ ((1 : ℝ) / 10) := by
      have hge : (4 * C_err * 40 ^ 4 + 4) ^ 10 ≤ x := by
        have h2 := (le_max_right X₁ ((4 * C_err * 40 ^ 4 + 4) ^ 10 + Real.exp 100)).trans hx
        linarith [Real.exp_pos 100]
      have hpow := Real.rpow_le_rpow (by positivity) hge (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow
      norm_num at hpow
      linarith
    rw [show (1 / 2 : ℝ) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 4) =
        x ^ ((3 : ℝ) / 4) / (2 * (Real.log x) ^ 4) by ring]
    rw [le_div_iff₀ (by positivity)]
    have hprod_x : x ^ ((11 : ℝ) / 20) * (x ^ ((1 : ℝ) / 10) * x ^ ((1 : ℝ) / 10)) =
        x ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
    have hsum2 : x ^ ((11 : ℝ) / 20) + x ^ ((2 : ℝ) / 5) ≤ 2 * x ^ ((11 : ℝ) / 20) := by linarith
    calc C_err * (x ^ ((11 : ℝ) / 20) + x ^ ((2 : ℝ) / 5)) * (2 * (Real.log x) ^ 4)
        ≤ C_err * (2 * x ^ ((11 : ℝ) / 20)) * (2 * (40 ^ 4 * x ^ ((1 : ℝ) / 10))) := by gcongr
      _ = (4 * C_err * 40 ^ 4) * x ^ ((11 : ℝ) / 20) * x ^ ((1 : ℝ) / 10) := by ring
      _ ≤ x ^ ((1 : ℝ) / 10) * x ^ ((11 : ℝ) / 20) * x ^ ((1 : ℝ) / 10) := by gcongr
      _ = x ^ ((11 : ℝ) / 20) * (x ^ ((1 : ℝ) / 10) * x ^ ((1 : ℝ) / 10)) := by ring
      _ = x ^ ((3 : ℝ) / 4) := hprod_x
  linarith

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
