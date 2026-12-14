import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.FundamentalLemmaFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.PsiMod4Asymptotic

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

/-!
# Selberg Quadratic Form and Narrow-Strip Upper Bound for Friedlander-Iwaniec (1998)

Proves the narrow-strip prime reciprocal sum bound (`sum_primes_Icc_inv_le`), the exact
Selberg quadratic form diagonalization for `fiLocalDensity` (`selbergFI_quadratic_form_eq_inv`),
the logarithmic lower bound `selbergSumG_FI_lower` via `fiModelWeight` and Abel summation,
and `fiOddRep_selberg_strip_upper_of_typeI_extended` from `TypeIExtendedBoundFI`.
-/

/-- Exact extended L1 Type I interface exported by `TypeIExtendedAssemblyFI`. -/
def TypeIExtendedBoundFI : Prop :=
  ∃ C_ext X_ext : ℝ, 0 < C_ext ∧ 16 ≤ X_ext ∧
    ∀ x : ℝ, X_ext ≤ x →
      ∀ S : Finset ℕ,
        (∀ d ∈ S, d ∈ Finset.Icc 1 ⌊x ^ ((251 : ℝ) / 500)⌋₊ ∧ Squarefree d ∧ Odd d) →
        (∑ d ∈ S, |fiCongCount x d - fiLocalDensity d * fiMainScale x|) ≤
          C_ext * x ^ ((373 : ℝ) / 500)

/-! ### Section 3: Unconditional Narrow-Strip Upper Bound for `fiCompWeight` -/

/-- General Abel comparison lemma: if `∑_{k=1}^n a k <= C * n` for all `1 <= n <= M`,
`0 <= f M`, and `f` is non-increasing on `[1, M]`, then `∑_{n=1}^M a n * f n <= C * ∑_{n=1}^M f n`. -/
lemma sum_mul_le_of_partial_sum_linear {M : ℕ} (hM : 1 ≤ M) {a f : ℕ → ℝ} {C : ℝ}
    (hpart : ∀ n ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 n, a k ≤ C * (n : ℝ))
    (hfM : 0 ≤ f M)
    (hanti : ∀ n ∈ Finset.Icc 1 (M - 1), f (n + 1) ≤ f n) :
    ∑ n ∈ Finset.Icc 1 M, a n * f n ≤ C * ∑ n ∈ Finset.Icc 1 M, f n := by
  have h1 := sum_Icc_mul_eq_abel hM a f
  have h2 := sum_Icc_mul_eq_abel hM (fun _ => (1 : ℝ)) f
  have hones : ∀ n : ℕ, ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) = (n : ℝ) := by
    intro n; rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  simp only [one_mul, hones] at h2
  rw [h1, h2, mul_add, Finset.mul_sum]
  have hbdM : (∑ k ∈ Finset.Icc 1 M, a k) * f M ≤ C * ((M : ℝ) * f M) := by
    have := mul_le_mul_of_nonneg_right (hpart M (Finset.mem_Icc.mpr ⟨hM, le_rfl⟩)) hfM
    linarith
  have hbdS :
      ∑ n ∈ Finset.Icc 1 (M - 1), (∑ k ∈ Finset.Icc 1 n, a k) * (f n - f (n + 1)) ≤
      ∑ n ∈ Finset.Icc 1 (M - 1), C * ((n : ℝ) * (f n - f (n + 1))) := by
    apply Finset.sum_le_sum; intro n hn
    have hnM : n ∈ Finset.Icc 1 M := by
      rcases Finset.mem_Icc.mp hn with ⟨h1', h2'⟩
      exact Finset.mem_Icc.mpr ⟨h1', by omega⟩
    have hdiff : 0 ≤ f n - f (n + 1) := sub_nonneg.mpr (hanti n hn)
    have hm := mul_le_mul_of_nonneg_right (hpart n hnM) hdiff
    linarith
  exact add_le_add hbdM hbdS

/-- Linear Chebyshev upper bound `ψ(N) <= C_psi * N` extracted from `GRHPrimeAP`. -/
lemma exists_psi_linear_upper :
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
    congr 1; ext n; simp [Nat.mod_one]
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

/-- Harmonic difference upper bound `∑_{n = A + 1}^B 1 / n <= log B - log A` for `1 <= A <= B`. -/
lemma sum_Icc_succ_inv_le_log_sub {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ n ∈ Finset.Icc (A + 1) B, (1 : ℝ) / (n : ℝ) ≤ Real.log (B : ℝ) - Real.log (A : ℝ) := by
  have hstep : ∀ n : ℕ, 2 ≤ n →
      (1 : ℝ) / (n : ℝ) ≤ Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
    rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at hlog
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    rw [hcast] at hlog ⊢
    have hdiv : ((n : ℝ) - 1) / (n : ℝ) - 1 = -(1 / (n : ℝ)) := by
      field_simp [hn_pos.ne']; ring
    linarith
  have htail : ∀ k : ℕ,
      ∑ n ∈ Finset.Icc (A + 1) (A + k), (1 : ℝ) / (n : ℝ) ≤
        Real.log ((A + k : ℕ) : ℝ) - Real.log (A : ℝ) := by
    intro k
    induction k with
    | zero =>
      have hemp : Finset.Icc (A + 1) (A + 0) = ∅ := by
        ext t; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hemp, Finset.sum_empty]; simp
    | succ m ih =>
      have hsp : Finset.Icc (A + 1) (A + (m + 1)) =
          insert (A + m + 1) (Finset.Icc (A + 1) (A + m)) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hs := hstep (A + m + 1) (by omega)
      have hsub : A + m + 1 - 1 = A + m := by omega
      rw [hsub] at hs
      have hadd : A + (m + 1) = A + m + 1 := by omega
      rw [hadd]
      linarith
  have hBeq : B = A + (B - A) := by omega
  have ht := htail (B - A)
  rwa [← hBeq] at ht

/-- Prime reciprocal sum bound on `[A, B]` (`2 <= A <= B`) via `sum_mul_le_of_partial_sum_linear`. -/
lemma sum_primes_Icc_inv_le {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) {C_psi : ℝ}
    (hCpsi : 0 ≤ C_psi)
    (hpsi : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k ≤ C_psi * (n : ℝ)) :
    ∑ p ∈ (Finset.Icc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      C_psi * (1 + Real.log (B : ℝ) - Real.log (A : ℝ)) / Real.log (A : ℝ) := by
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < A))
  let f : ℕ → ℝ := fun n => (1 : ℝ) / ((max n A : ℕ) : ℝ)
  have hB1 : 1 ≤ B := by omega
  have hf_pos : ∀ n : ℕ, 0 ≤ f n := fun n => by dsimp only [f]; positivity
  have hanti : ∀ n ∈ Finset.Icc 1 (B - 1), f (n + 1) ≤ f n := by
    intro n _
    dsimp only [f]
    have hmax_pos : (0 : ℝ) < ((max n A : ℕ) : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by omega : 0 < A) (le_max_right n A))
    have hmax_le : ((max n A : ℕ) : ℝ) ≤ ((max (n + 1) A : ℕ) : ℝ) := by
      exact_mod_cast max_le_max_right A (Nat.le_succ n)
    exact div_le_div_of_nonneg_left zero_le_one hmax_pos hmax_le
  have hstep1 :
      (∑ p ∈ (Finset.Icc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) * Real.log (A : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 B, ArithmeticFunction.vonMangoldt n * f n := by
    rw [Finset.sum_mul]
    have hsub : (Finset.Icc A B).filter Nat.Prime ⊆ Finset.Icc 1 B := by
      intro p hp
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1 with ⟨hpA, hpB⟩
      exact Finset.mem_Icc.mpr ⟨by omega, hpB⟩
    calc ∑ p ∈ (Finset.Icc A B).filter Nat.Prime, ((1 : ℝ) / (p : ℝ)) * Real.log (A : ℝ)
        ≤ ∑ p ∈ (Finset.Icc A B).filter Nat.Prime, ArithmeticFunction.vonMangoldt p * f p := by
          apply Finset.sum_le_sum; intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩
          rcases Finset.mem_Icc.mp hpI with ⟨hpA, _⟩
          have hf_eq : f p = (1 : ℝ) / (p : ℝ) := by
            dsimp only [f]; rw [Nat.max_eq_left hpA]
          rw [hf_eq, ArithmeticFunction.vonMangoldt_apply_prime hpr, mul_comm ((1 : ℝ) / (p : ℝ))]
          exact mul_le_mul_of_nonneg_right
            (Real.log_le_log (by exact_mod_cast (by omega : 0 < A)) (by exact_mod_cast hpA))
            (by positivity)
      _ ≤ ∑ n ∈ Finset.Icc 1 B, ArithmeticFunction.vonMangoldt n * f n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun n _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hf_pos n))
  have hstep2 :
      ∑ n ∈ Finset.Icc 1 B, ArithmeticFunction.vonMangoldt n * f n ≤
      C_psi * ∑ n ∈ Finset.Icc 1 B, f n :=
    sum_mul_le_of_partial_sum_linear hB1
      (fun n hn => hpsi n (Finset.mem_Icc.mp hn).1) (hf_pos B) hanti
  have hsum_f : ∑ n ∈ Finset.Icc 1 B, f n ≤ 1 + Real.log (B : ℝ) - Real.log (A : ℝ) := by
    have hsplit : Finset.Icc 1 B = Finset.Icc 1 A ∪ Finset.Icc (A + 1) B := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 A) (Finset.Icc (A + 1) B) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hleft : ∑ n ∈ Finset.Icc 1 A, f n = 1 := by
      have hcongr : ∀ n ∈ Finset.Icc 1 A, f n = (1 : ℝ) / (A : ℝ) := by
        intro n hn; dsimp only [f]; rw [Nat.max_eq_right (Finset.mem_Icc.mp hn).2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul]
      have hA_ne : (A : ℝ) ≠ 0 := by exact_mod_cast (by omega : A ≠ 0)
      field_simp [hA_ne]
    have hright : ∑ n ∈ Finset.Icc (A + 1) B, f n = ∑ n ∈ Finset.Icc (A + 1) B, (1 : ℝ) / (n : ℝ) := by
      apply Finset.sum_congr rfl; intro n hn
      dsimp only [f]; rw [Nat.max_eq_left (by have := (Finset.mem_Icc.mp hn).1; omega)]
    rw [hleft, hright]
    have hharm := sum_Icc_succ_inv_le_log_sub (by omega : 1 ≤ A) hAB
    linarith
  rw [le_div_iff₀ hlogA_pos]
  calc (∑ p ∈ (Finset.Icc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) * Real.log (A : ℝ)
      ≤ C_psi * ∑ n ∈ Finset.Icc 1 B, f n := hstep1.trans hstep2
    _ ≤ C_psi * (1 + Real.log (B : ℝ) - Real.log (A : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_f hCpsi

/-! ### Section 4: Selberg Quadratic Form for `fiLocalDensity` and Narrow-Strip Bound for `fiOddRep` -/

/-- Support of Selberg sieve moduli `d <= D`: odd, squarefree, with `0 < rho d`
(equivalently, every prime factor of `d` is `1 mod 4`). -/
noncomputable def selbergSupportFI (D : ℕ) : Finset ℕ := by
  letI := Classical.propDecidable
  exact (Finset.Icc 1 D).filter (fun d => Odd d ∧ Squarefree d ∧ 0 < rho d)

/-- Selberg weight `g_FI(d) = ∏_{q | d} 2 / (q - 1)` associated to `fiLocalDensity d = ∏_{q | d} 2 / (q + 1)`. -/
noncomputable def selbergG_FI (d : ℕ) : ℝ :=
  ∏ q ∈ d.primeFactors, (2 : ℝ) / ((q : ℝ) - 1)

/-- Reciprocal Selberg weight `f_FI(d) = ∏_{q | d} (q - 1) / 2`. -/
noncomputable def selbergF_FI (d : ℕ) : ℝ :=
  ∏ q ∈ d.primeFactors, ((q : ℝ) - 1) / 2

/-- Selberg normalization sum `G_FI(D) = ∑_{e ∈ selbergSupportFI D} g_FI(e)`. -/
noncomputable def selbergSumG_FI (D : ℕ) : ℝ :=
  ∑ e ∈ selbergSupportFI D, selbergG_FI e

/-- Optimal Selberg sieve weights `λ_d` for `fiLocalDensity`. -/
noncomputable def selbergLam_FI (D d : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (fiLocalDensity d * selbergSumG_FI D) *
    ∑ e ∈ (selbergSupportFI D).filter (fun e => d ∣ e), selbergG_FI e

lemma mem_selbergSupportFI_iff {D d : ℕ} :
    d ∈ selbergSupportFI D ↔
      1 ≤ d ∧ d ≤ D ∧ Odd d ∧ Squarefree d ∧ ∀ q ∈ d.primeFactors, q % 4 = 1 := by
  classical
  unfold selbergSupportFI
  have hconv : @Finset.filter ℕ (fun d => Odd d ∧ Squarefree d ∧ 0 < rho d)
      (fun _ => Classical.propDecidable _) (Finset.Icc 1 D) =
      (Finset.Icc 1 D).filter (fun d => Odd d ∧ Squarefree d ∧ 0 < rho d) := by
    ext x; simp
  rw [hconv]
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hd1, hdD⟩, hodd, hsqf, hrho⟩
    refine ⟨hd1, hdD, hodd, hsqf, fun q hq => ?_⟩
    have hq_pr : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ d := Nat.dvd_of_mem_primeFactors hq
    have hq_ne2 : q ≠ 2 := by
      intro h2; subst h2
      rcases hodd with ⟨m, hm⟩
      rcases hq_dvd with ⟨k, hk⟩
      omega
    rcases hq_pr.eq_two_or_odd with rfl | hmod2
    · exact absurd rfl hq_ne2
    · have h4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
      rcases h4 with h1 | h3
      · exact h1
      · exfalso
        rw [rho_squarefree_eq_prod hsqf] at hrho
        have h0 : ∏ p ∈ d.primeFactors, rho p = 0 :=
          Finset.prod_eq_zero hq (rho_prime_eq_zero hq_pr h3)
        omega
  · rintro ⟨hd1, hdD, hodd, hsqf, hall⟩
    refine ⟨⟨hd1, hdD⟩, hodd, hsqf, ?_⟩
    rw [rho_squarefree_eq_prod hsqf]
    apply Finset.prod_pos
    intro q hq
    rw [rho_prime_eq_two (Nat.prime_of_mem_primeFactors hq) (hall q hq)]
    norm_num

lemma one_mem_selbergSupportFI {D : ℕ} (hD : 1 ≤ D) : 1 ∈ selbergSupportFI D := by
  rw [mem_selbergSupportFI_iff]
  exact ⟨le_rfl, hD, odd_one, squarefree_one, by simp⟩

lemma dvd_mem_selbergSupportFI {D d e : ℕ} (he : e ∈ selbergSupportFI D) (hde : d ∣ e) :
    d ∈ selbergSupportFI D := by
  rw [mem_selbergSupportFI_iff] at he ⊢
  rcases he with ⟨he1, heD, he_odd, he_sqf, he_mod⟩
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hde (by omega)
  have hd_le : d ≤ e := Nat.le_of_dvd (by omega) hde
  exact ⟨hd_pos, le_trans hd_le heD, he_odd.of_dvd_nat hde,
    he_sqf.squarefree_of_dvd hde,
    fun q hq => he_mod q (Nat.primeFactors_mono hde (by omega) hq)⟩

lemma prime_ge_five_of_mem_selbergSupportFI {D d q : ℕ} (hd : d ∈ selbergSupportFI D)
    (hq : q ∈ d.primeFactors) : 5 ≤ q := by
  have hpr : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hmod : q % 4 = 1 := (mem_selbergSupportFI_iff.mp hd).2.2.2.2 q hq
  have h2 := hpr.two_le
  omega

lemma fiLocalDensity_eq_prod_of_mem_selbergSupportFI {D d : ℕ} (hd : d ∈ selbergSupportFI D) :
    fiLocalDensity d = ∏ q ∈ d.primeFactors, (2 : ℝ) / ((q : ℝ) + 1) := by
  rcases mem_selbergSupportFI_iff.mp hd with ⟨hd1, _, hodd, _, hall⟩
  unfold fiLocalDensity
  have hmod2 : d % 2 = 1 := Nat.odd_iff.mp hodd
  have hcond : ¬ (d = 0 ∨ d % 2 = 0) := by omega
  simp only [hcond, ↓reduceIte]
  apply Finset.prod_congr rfl
  intro q hq
  rw [rho_prime_eq_two (Nat.prime_of_mem_primeFactors hq) (hall q hq)]
  norm_num

lemma selbergG_FI_pos {D d : ℕ} (hd : d ∈ selbergSupportFI D) : 0 < selbergG_FI d := by
  unfold selbergG_FI
  apply Finset.prod_pos
  intro q hq
  have h5 : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast prime_ge_five_of_mem_selbergSupportFI hd hq
  have hsub : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  positivity

lemma selbergF_FI_pos {D d : ℕ} (hd : d ∈ selbergSupportFI D) : 0 < selbergF_FI d := by
  unfold selbergF_FI
  apply Finset.prod_pos
  intro q hq
  have h5 : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast prime_ge_five_of_mem_selbergSupportFI hd hq
  have hsub : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  positivity

lemma fiLocalDensity_pos_of_mem_selbergSupportFI {D d : ℕ} (hd : d ∈ selbergSupportFI D) :
    0 < fiLocalDensity d := by
  rw [fiLocalDensity_eq_prod_of_mem_selbergSupportFI hd]
  apply Finset.prod_pos
  intro q _
  positivity

lemma selbergSumG_FI_pos {D : ℕ} (hD : 1 ≤ D) : 0 < selbergSumG_FI D := by
  unfold selbergSumG_FI
  have h1 := one_mem_selbergSupportFI hD
  have hpos := selbergG_FI_pos h1
  have hle : selbergG_FI 1 ≤ ∑ e ∈ selbergSupportFI D, selbergG_FI e :=
    Finset.single_le_sum (fun e he => (selbergG_FI_pos he).le) h1
  linarith

lemma selbergF_FI_mul_selbergG_FI {D d : ℕ} (hd : d ∈ selbergSupportFI D) :
    selbergF_FI d * selbergG_FI d = 1 := by
  unfold selbergF_FI selbergG_FI
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro q hq
  have h5 : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast prime_ge_five_of_mem_selbergSupportFI hd hq
  have hne : (q : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hne]

lemma selbergG_FI_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    selbergG_FI (a * b) = selbergG_FI a * selbergG_FI b := by
  unfold selbergG_FI
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hcop.disjoint_primeFactors]

private lemma coprime_of_mul_sqf_FI {a b : ℕ} (h : Squarefree (a * b)) : Nat.Coprime a b :=
  Nat.coprime_of_squarefree_mul h

private lemma primeFactors_prod_primes_FI {T : Finset ℕ} (hT : ∀ q ∈ T, Nat.Prime q) :
    (∏ q ∈ T, q).primeFactors = T := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have ha_pr : Nat.Prime a := hT a (Finset.mem_insert_self a S)
    have hS_pr : ∀ q ∈ S, Nat.Prime q := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hprod_ne : (∏ q ∈ S, q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun q hq => (hS_pr q hq).ne_zero)
    rw [Finset.prod_insert ha, Nat.primeFactors_mul ha_pr.ne_zero hprod_ne,
      ha_pr.primeFactors, ih hS_pr, Finset.singleton_union]

/-- For `d₁, d₂ ∈ selbergSupportFI D`, `Nat.lcm d₁ d₂ ∈ selbergSupportFI (D * D)` and
`fiLocalDensity (Nat.lcm d₁ d₂) = fiLocalDensity d₁ * fiLocalDensity d₂ / fiLocalDensity (Nat.gcd d₁ d₂)`. -/
lemma lcm_mem_and_fiLocalDensity_eq {D d₁ d₂ : ℕ}
    (h1 : d₁ ∈ selbergSupportFI D) (h2 : d₂ ∈ selbergSupportFI D) :
    Nat.lcm d₁ d₂ ∈ selbergSupportFI (D * D) ∧
      fiLocalDensity (Nat.lcm d₁ d₂) =
        fiLocalDensity d₁ * fiLocalDensity d₂ / fiLocalDensity (Nat.gcd d₁ d₂) := by
  set g := Nat.gcd d₁ d₂
  have hg1 : g ∣ d₁ := Nat.gcd_dvd_left d₁ d₂
  have hg2 : g ∣ d₂ := Nat.gcd_dvd_right d₁ d₂
  have hgS : g ∈ selbergSupportFI D := dvd_mem_selbergSupportFI h1 hg1
  rcases mem_selbergSupportFI_iff.mp h1 with ⟨hd1_pos, hd1_le, hd1_odd, hd1_sqf, hd1_mod⟩
  rcases mem_selbergSupportFI_iff.mp h2 with ⟨hd2_pos, hd2_le, hd2_odd, hd2_sqf, hd2_mod⟩
  rcases mem_selbergSupportFI_iff.mp hgS with ⟨hg_pos, _, hg_odd, hg_sqf, hg_mod⟩
  have h1eq : g * (d₁ / g) = d₁ := Nat.mul_div_cancel' hg1
  have h2eq : g * (d₂ / g) = d₂ := Nat.mul_div_cancel' hg2
  have hcop_g1 : Nat.Coprime g (d₁ / g) := coprime_of_mul_sqf_FI (h1eq.symm ▸ hd1_sqf)
  have hcop_g2 : Nat.Coprime g (d₂ / g) := coprime_of_mul_sqf_FI (h2eq.symm ▸ hd2_sqf)
  have hcop_quot : Nat.Coprime (d₁ / g) (d₂ / g) :=
    Nat.coprime_div_gcd_div_gcd (by omega : 0 < g)
  have hlcm_eq : Nat.lcm d₁ d₂ = g * ((d₁ / g) * (d₂ / g)) := by
    have hgl : g * Nat.lcm d₁ d₂ = d₁ * d₂ := Nat.gcd_mul_lcm d₁ d₂
    have hprod : g * Nat.lcm d₁ d₂ = g * (g * ((d₁ / g) * (d₂ / g))) := by
      calc g * Nat.lcm d₁ d₂ = d₁ * d₂ := hgl
        _ = (g * (d₁ / g)) * (g * (d₂ / g)) := by rw [h1eq, h2eq]
        _ = g * (g * ((d₁ / g) * (d₂ / g))) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos hprod
  have hcop_g_prod : Nat.Coprime g ((d₁ / g) * (d₂ / g)) := hcop_g1.mul_right hcop_g2
  have hq1_S : d₁ / g ∈ selbergSupportFI D := dvd_mem_selbergSupportFI h1 (Nat.div_dvd_of_dvd hg1)
  have hq2_S : d₂ / g ∈ selbergSupportFI D := dvd_mem_selbergSupportFI h2 (Nat.div_dvd_of_dvd hg2)
  rcases mem_selbergSupportFI_iff.mp hq1_S with ⟨hq1_pos, _, hq1_odd, hq1_sqf, hq1_mod⟩
  rcases mem_selbergSupportFI_iff.mp hq2_S with ⟨hq2_pos, _, hq2_odd, hq2_sqf, hq2_mod⟩
  have hlcm_mem : Nat.lcm d₁ d₂ ∈ selbergSupportFI (D * D) := by
    rw [mem_selbergSupportFI_iff]
    have hlcm_dvd : Nat.lcm d₁ d₂ ∣ d₁ * d₂ := Nat.lcm_dvd_mul d₁ d₂
    have hlcm_pos : 1 ≤ Nat.lcm d₁ d₂ := by
      rw [hlcm_eq]; exact Nat.mul_pos hg_pos (Nat.mul_pos hq1_pos hq2_pos)
    have hlcm_le : Nat.lcm d₁ d₂ ≤ D * D :=
      (Nat.le_of_dvd (Nat.mul_pos hd1_pos hd2_pos) hlcm_dvd).trans (Nat.mul_le_mul hd1_le hd2_le)
    have hlcm_odd : Odd (Nat.lcm d₁ d₂) := (hd1_odd.mul hd2_odd).of_dvd_nat hlcm_dvd
    have hlcm_sqf : Squarefree (Nat.lcm d₁ d₂) := by
      rw [hlcm_eq]
      exact (Nat.squarefree_mul hcop_g_prod).mpr
        ⟨hg_sqf, (Nat.squarefree_mul hcop_quot).mpr ⟨hq1_sqf, hq2_sqf⟩⟩
    refine ⟨hlcm_pos, hlcm_le, hlcm_odd, hlcm_sqf, fun q hq => ?_⟩
    have hq_dvd_prod : q ∣ d₁ * d₂ := dvd_trans (Nat.dvd_of_mem_primeFactors hq) hlcm_dvd
    have hq_pr : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
    rcases hq_pr.dvd_mul.mp hq_dvd_prod with hqd1 | hqd2
    · exact hd1_mod q (Nat.mem_primeFactors.mpr ⟨hq_pr, hqd1, by omega⟩)
    · exact hd2_mod q (Nat.mem_primeFactors.mpr ⟨hq_pr, hqd2, by omega⟩)
  refine ⟨hlcm_mem, ?_⟩
  have hg_dens_ne : fiLocalDensity g ≠ 0 := (fiLocalDensity_pos_of_mem_selbergSupportFI hgS).ne'
  rw [hlcm_eq,
    fiLocalDensity_mul_of_coprime hcop_g_prod hg_odd (hq1_odd.mul hq2_odd),
    fiLocalDensity_mul_of_coprime hcop_quot hq1_odd hq2_odd]
  have hd1_dens : fiLocalDensity d₁ = fiLocalDensity g * fiLocalDensity (d₁ / g) := by
    conv_lhs => rw [← h1eq]
    exact fiLocalDensity_mul_of_coprime hcop_g1 hg_odd hq1_odd
  have hd2_dens : fiLocalDensity d₂ = fiLocalDensity g * fiLocalDensity (d₂ / g) := by
    conv_lhs => rw [← h2eq]
    exact fiLocalDensity_mul_of_coprime hcop_g2 hg_odd hq2_odd
  rw [hd1_dens, hd2_dens]
  field_simp [hg_dens_ne]

private lemma prod_one_add_eq_sum_divisors_sqf_FI {d : ℕ} (hd : Squarefree d) (w : ℕ → ℝ) :
    (∏ q ∈ d.primeFactors, (1 + w q)) = ∑ e ∈ d.divisors, ∏ q ∈ e.primeFactors, w q := by
  rw [Finset.prod_one_add]
  refine Finset.sum_bij (fun (T : Finset ℕ) _ => ∏ q ∈ T, q) ?_ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_powerset] at hT
    rw [Nat.mem_divisors]
    refine ⟨?_, hd.ne_zero⟩
    have hprod_d : ∏ q ∈ d.primeFactors, q = d := Nat.prod_primeFactors_of_squarefree hd
    rw [← hprod_d]
    exact Finset.prod_dvd_prod_of_subset T d.primeFactors id hT
  · intro T₁ hT₁ T₂ hT₂ heq
    rw [Finset.mem_powerset] at hT₁ hT₂
    have h1 : (∏ q ∈ T₁, q).primeFactors = T₁ :=
      primeFactors_prod_primes_FI (fun q hq => Nat.prime_of_mem_primeFactors (hT₁ hq))
    have h2 : (∏ q ∈ T₂, q).primeFactors = T₂ :=
      primeFactors_prod_primes_FI (fun q hq => Nat.prime_of_mem_primeFactors (hT₂ hq))
    rw [← h1, ← h2, heq]
  · intro e he
    rw [Nat.mem_divisors] at he
    have he_sqf : Squarefree e := hd.squarefree_of_dvd he.1
    exact ⟨e.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono he.1 he.2),
      Nat.prod_primeFactors_of_squarefree he_sqf⟩
  · intro T hT
    rw [Finset.mem_powerset] at hT
    rw [primeFactors_prod_primes_FI (fun q hq => Nat.prime_of_mem_primeFactors (hT hq))]

lemma inv_fiLocalDensity_eq_sum_selbergF_FI {D d : ℕ} (hd : d ∈ selbergSupportFI D) :
    1 / fiLocalDensity d = ∑ e ∈ d.divisors, selbergF_FI e := by
  have hsqf : Squarefree d := (mem_selbergSupportFI_iff.mp hd).2.2.2.1
  rw [fiLocalDensity_eq_prod_of_mem_selbergSupportFI hd, one_div, ← Finset.prod_inv_distrib]
  have hpt : ∀ q ∈ d.primeFactors, ((2 : ℝ) / ((q : ℝ) + 1))⁻¹ = 1 + ((q : ℝ) - 1) / 2 := by
    intro q _
    rw [inv_div]; ring
  rw [Finset.prod_congr rfl hpt]
  exact prod_one_add_eq_sum_divisors_sqf_FI hsqf (fun q => ((q : ℝ) - 1) / 2)

lemma selbergG_FI_div_fiLocalDensity_eq_sum {D d : ℕ} (hd : d ∈ selbergSupportFI D) :
    selbergG_FI d / fiLocalDensity d = ∑ t ∈ d.divisors, selbergG_FI t := by
  have hsqf : Squarefree d := (mem_selbergSupportFI_iff.mp hd).2.2.2.1
  rw [selbergG_FI, fiLocalDensity_eq_prod_of_mem_selbergSupportFI hd, ← Finset.prod_div_distrib]
  have hpt : ∀ q ∈ d.primeFactors,
      ((2 : ℝ) / ((q : ℝ) - 1)) / ((2 : ℝ) / ((q : ℝ) + 1)) = 1 + (2 : ℝ) / ((q : ℝ) - 1) := by
    intro q hq
    have h5 : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast prime_ge_five_of_mem_selbergSupportFI hd hq
    have hne1 : (q : ℝ) - 1 ≠ 0 := by linarith
    have hne2 : (q : ℝ) + 1 ≠ 0 := by linarith
    field_simp [hne1, hne2]; ring
  rw [Finset.prod_congr rfl hpt]
  exact prod_one_add_eq_sum_divisors_sqf_FI hsqf (fun q => (2 : ℝ) / ((q : ℝ) - 1))

lemma selbergLam_FI_one {D : ℕ} (hD : 1 ≤ D) : selbergLam_FI D 1 = 1 := by
  unfold selbergLam_FI
  rw [ArithmeticFunction.moebius_apply_one, fiLocalDensity_one]
  have hfilt : (selbergSupportFI D).filter (fun e => 1 ∣ e) = selbergSupportFI D := by
    ext e; simp
  rw [hfilt]
  have hG_ne : selbergSumG_FI D ≠ 0 := (selbergSumG_FI_pos hD).ne'
  unfold selbergSumG_FI at hG_ne ⊢
  push_cast
  field_simp [hG_ne]

lemma abs_selbergLam_FI_le_one {D d : ℕ} (hD : 1 ≤ D) (hd : d ∈ selbergSupportFI D) :
    |selbergLam_FI D d| ≤ 1 := by
  have hG_pos : 0 < selbergSumG_FI D := selbergSumG_FI_pos hD
  have hH_pos : 0 < fiLocalDensity d := fiLocalDensity_pos_of_mem_selbergSupportFI hd
  have hsqf : Squarefree d := (mem_selbergSupportFI_iff.mp hd).2.2.2.1
  have hd_ne : d ≠ 0 := hsqf.ne_zero
  have hmu_abs : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| = 1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsqf]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  have hsum_nn : 0 ≤ ∑ e ∈ (selbergSupportFI D).filter (fun e => d ∣ e), selbergG_FI e :=
    Finset.sum_nonneg (fun e he => (selbergG_FI_pos (Finset.mem_filter.mp he).1).le)
  have habs_eq : |selbergLam_FI D d| =
      (1 / (fiLocalDensity d * selbergSumG_FI D)) *
        ∑ e ∈ (selbergSupportFI D).filter (fun e => d ∣ e), selbergG_FI e := by
    unfold selbergLam_FI
    rw [abs_mul, abs_div, hmu_abs, abs_of_pos (mul_pos hH_pos hG_pos), abs_of_nonneg hsum_nn]
  rw [habs_eq]
  set Rset := (selbergSupportFI (D / d)).filter (fun r => Nat.Coprime r d)
  have hsum_e : (∑ e ∈ (selbergSupportFI D).filter (fun e => d ∣ e), selbergG_FI e) =
      selbergG_FI d * ∑ r ∈ Rset, selbergG_FI r := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun e _ => e / d) ?_ ?_ ?_ ?_
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heS, hde⟩
      have he_m := mem_selbergSupportFI_iff.mp heS
      have hr_dvd : e / d ∣ e := Nat.div_dvd_of_dvd hde
      have hrS : e / d ∈ selbergSupportFI (D / d) := by
        have h1 := mem_selbergSupportFI_iff.mp (dvd_mem_selbergSupportFI heS hr_dvd)
        rw [mem_selbergSupportFI_iff]
        exact ⟨h1.1, Nat.div_le_div_right he_m.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
      have hcop : Nat.Coprime (e / d) d := by
        have hmul : (e / d) * d = e := Nat.div_mul_cancel hde
        exact coprime_of_mul_sqf_FI (hmul.symm ▸ he_m.2.2.2.1)
      exact Finset.mem_filter.mpr ⟨hrS, hcop⟩
    · intro e₁ he₁ e₂ he₂ heq
      have h1 := (Finset.mem_filter.mp he₁).2
      have h2 := (Finset.mem_filter.mp he₂).2
      rw [← Nat.div_mul_cancel h1, ← Nat.div_mul_cancel h2, heq]
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrS, hcop⟩
      have hr_m := mem_selbergSupportFI_iff.mp hrS
      have hd_m := mem_selbergSupportFI_iff.mp hd
      refine ⟨d * r, ?_, Nat.mul_div_cancel_left r (by omega)⟩
      refine Finset.mem_filter.mpr ⟨?_, dvd_mul_right d r⟩
      rw [mem_selbergSupportFI_iff]
      refine ⟨by nlinarith [hd_m.1, hr_m.1], ?_, hd_m.2.2.1.mul hr_m.2.2.1,
        (Nat.squarefree_mul hcop.symm).mpr ⟨hd_m.2.2.2.1, hr_m.2.2.2.1⟩, ?_⟩
      · calc d * r ≤ d * (D / d) := Nat.mul_le_mul_left d hr_m.2.1
          _ ≤ D := Nat.mul_div_le D d
      · intro q hq
        rw [Nat.primeFactors_mul hd_ne (by omega)] at hq
        rcases Finset.mem_union.mp hq with hqd | hqr
        · exact hd_m.2.2.2.2 q hqd
        · exact hr_m.2.2.2.2 q hqr
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heS, hde⟩
      have he_m := mem_selbergSupportFI_iff.mp heS
      have hcop : Nat.Coprime d (e / d) := by
        have hmul : d * (e / d) = e := Nat.mul_div_cancel' hde
        exact coprime_of_mul_sqf_FI (hmul.symm ▸ he_m.2.2.2.1)
      have hr_ne : e / d ≠ 0 := by
        have := Nat.div_pos (Nat.le_of_dvd (by omega) hde) (by omega); omega
      conv_lhs => rw [← Nat.mul_div_cancel' hde]
      exact selbergG_FI_mul_of_coprime hd_ne hr_ne hcop
  have hprod_le : (∑ t ∈ d.divisors, selbergG_FI t) * (∑ r ∈ Rset, selbergG_FI r) ≤ selbergSumG_FI D := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hmap : (∑ x ∈ d.divisors ×ˢ Rset, selbergG_FI x.1 * selbergG_FI x.2) =
        ∑ x ∈ d.divisors ×ˢ Rset, selbergG_FI (x.1 * x.2) := by
      apply Finset.sum_congr rfl; intro x hx
      rcases Finset.mem_product.mp hx with ⟨ht, hr⟩
      have ht_dvd : x.1 ∣ d := (Nat.mem_divisors.mp ht).1
      have ht_ne : x.1 ≠ 0 := (Nat.pos_of_dvd_of_pos ht_dvd (by omega)).ne'
      rcases Finset.mem_filter.mp hr with ⟨hrS, hcop⟩
      have hr_ne : x.2 ≠ 0 := by have := (mem_selbergSupportFI_iff.mp hrS).1; omega
      exact (selbergG_FI_mul_of_coprime ht_ne hr_ne (hcop.coprime_dvd_right ht_dvd).symm).symm
    rw [hmap]
    set img := (d.divisors ×ˢ Rset).image (fun x => x.1 * x.2)
    have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) (↑(d.divisors ×ˢ Rset) : Set (ℕ × ℕ)) := by
      intro x₁ hx₁ x₂ hx₂ heq
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hx₁) with ⟨ht₁, hr₁⟩
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hx₂) with ⟨ht₂, hr₂⟩
      have hd₁ : x₁.1 ∣ d := (Nat.mem_divisors.mp ht₁).1
      have hd₂ : x₂.1 ∣ d := (Nat.mem_divisors.mp ht₂).1
      have hc₁ : Nat.Coprime x₁.2 d := (Finset.mem_filter.mp hr₁).2
      have hc₂ : Nat.Coprime x₂.2 d := (Finset.mem_filter.mp hr₂).2
      dsimp only at heq
      have hgcd1 : Nat.gcd (x₁.1 * x₁.2) d = x₁.1 := by
        rw [hc₁.gcd_mul_right_cancel x₁.1, Nat.gcd_eq_left hd₁]
      have hgcd2 : Nat.gcd (x₂.1 * x₂.2) d = x₂.1 := by
        rw [hc₂.gcd_mul_right_cancel x₂.1, Nat.gcd_eq_left hd₂]
      have hx1_eq : x₁.1 = x₂.1 := by rw [← hgcd1, ← hgcd2, heq]
      have hx1_pos : 0 < x₁.1 := Nat.pos_of_dvd_of_pos hd₁ (by omega)
      have hx2_eq : x₁.2 = x₂.2 := Nat.eq_of_mul_eq_mul_left hx1_pos (hx1_eq ▸ heq)
      exact Prod.ext hx1_eq hx2_eq
    have hsub : img ⊆ selbergSupportFI D := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨⟨t, r⟩, htr, rfl⟩
      rcases Finset.mem_product.mp htr with ⟨ht, hr⟩
      have ht_dvd : t ∣ d := (Nat.mem_divisors.mp ht).1
      have htS := mem_selbergSupportFI_iff.mp (dvd_mem_selbergSupportFI hd ht_dvd)
      rcases Finset.mem_filter.mp hr with ⟨hrS, hcop_rd⟩
      have hr_m := mem_selbergSupportFI_iff.mp hrS
      have hcop_tr : Nat.Coprime t r := (hcop_rd.coprime_dvd_right ht_dvd).symm
      rw [mem_selbergSupportFI_iff]
      refine ⟨by nlinarith [htS.1, hr_m.1], ?_, htS.2.2.1.mul hr_m.2.2.1,
        (Nat.squarefree_mul hcop_tr).mpr ⟨htS.2.2.2.1, hr_m.2.2.2.1⟩, ?_⟩
      · have ht_le_d : t ≤ d := Nat.le_of_dvd (by omega) ht_dvd
        calc t * r ≤ d * (D / d) := Nat.mul_le_mul ht_le_d hr_m.2.1
          _ ≤ D := Nat.mul_div_le D d
      · intro q hq
        rw [Nat.primeFactors_mul (by omega) (by omega)] at hq
        rcases Finset.mem_union.mp hq with hqt | hqr
        · exact htS.2.2.2.2 q hqt
        · exact hr_m.2.2.2.2 q hqr
    calc (∑ x ∈ d.divisors ×ˢ Rset, selbergG_FI (x.1 * x.2))
        = ∑ m ∈ img, selbergG_FI m := (Finset.sum_image (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ ∑ m ∈ selbergSupportFI D, selbergG_FI m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ => (selbergG_FI_pos hm).le)
  calc (1 / (fiLocalDensity d * selbergSumG_FI D)) *
        ∑ e ∈ (selbergSupportFI D).filter (fun e => d ∣ e), selbergG_FI e
      = (selbergG_FI d / fiLocalDensity d) * (∑ r ∈ Rset, selbergG_FI r) / selbergSumG_FI D := by
        rw [hsum_e]; ring
    _ = ((∑ t ∈ d.divisors, selbergG_FI t) * (∑ r ∈ Rset, selbergG_FI r)) / selbergSumG_FI D := by
        rw [selbergG_FI_div_fiLocalDensity_eq_sum hd]
    _ ≤ selbergSumG_FI D / selbergSumG_FI D := div_le_div_of_nonneg_right hprod_le hG_pos.le
    _ = 1 := div_self hG_pos.ne'

/-- Exact Selberg quadratic form diagonalization for `fiLocalDensity`:
`∑_{d₁, d₂ ∈ selbergSupportFI D} λ_{d₁} * λ_{d₂} * fiLocalDensity (lcm(d₁, d₂)) = 1 / G_FI(D)`. -/
theorem selbergFI_quadratic_form_eq_inv {D : ℕ} (hD : 1 ≤ D) :
    (∑ d₁ ∈ selbergSupportFI D, ∑ d₂ ∈ selbergSupportFI D,
      selbergLam_FI D d₁ * selbergLam_FI D d₂ * fiLocalDensity (Nat.lcm d₁ d₂)) =
    1 / selbergSumG_FI D := by
  have hG_pos : 0 < selbergSumG_FI D := selbergSumG_FI_pos hD
  have hdiag : (∑ d₁ ∈ selbergSupportFI D, ∑ d₂ ∈ selbergSupportFI D,
        selbergLam_FI D d₁ * selbergLam_FI D d₂ * fiLocalDensity (Nat.lcm d₁ d₂)) =
      ∑ e ∈ selbergSupportFI D, selbergF_FI e *
        (∑ d ∈ (selbergSupportFI D).filter (fun d => e ∣ d), selbergLam_FI D d * fiLocalDensity d) ^ 2 := by
    have hpt : ∀ d₁ ∈ selbergSupportFI D, ∀ d₂ ∈ selbergSupportFI D,
        selbergLam_FI D d₁ * selbergLam_FI D d₂ * fiLocalDensity (Nat.lcm d₁ d₂) =
        ∑ e ∈ selbergSupportFI D,
          if e ∣ d₁ ∧ e ∣ d₂ then
            selbergF_FI e * ((selbergLam_FI D d₁ * fiLocalDensity d₁) *
              (selbergLam_FI D d₂ * fiLocalDensity d₂))
          else 0 := by
      intro d₁ h1 d₂ h2
      rw [(lcm_mem_and_fiLocalDensity_eq h1 h2).2]
      have hg : Nat.gcd d₁ d₂ ∈ selbergSupportFI D := dvd_mem_selbergSupportFI h1 (Nat.gcd_dvd_left d₁ d₂)
      have hg_pos_n : 0 < Nat.gcd d₁ d₂ := (mem_selbergSupportFI_iff.mp hg).1
      have hinv := inv_fiLocalDensity_eq_sum_selbergF_FI hg
      have heq : selbergLam_FI D d₁ * selbergLam_FI D d₂ *
            (fiLocalDensity d₁ * fiLocalDensity d₂ / fiLocalDensity (Nat.gcd d₁ d₂)) =
          (1 / fiLocalDensity (Nat.gcd d₁ d₂)) *
            ((selbergLam_FI D d₁ * fiLocalDensity d₁) * (selbergLam_FI D d₂ * fiLocalDensity d₂)) := by
        ring
      rw [heq, hinv, Finset.sum_mul]
      have hfilt_eq : (selbergSupportFI D).filter (fun e => e ∣ d₁ ∧ e ∣ d₂) = (Nat.gcd d₁ d₂).divisors := by
        ext e
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨_, h⟩; exact ⟨h, hg_pos_n.ne'⟩
        · rintro ⟨h, _⟩; exact ⟨dvd_mem_selbergSupportFI hg (Nat.dvd_gcd_iff.mpr h), h⟩
      rw [← Finset.sum_filter, hfilt_eq]
    calc (∑ d₁ ∈ selbergSupportFI D, ∑ d₂ ∈ selbergSupportFI D,
            selbergLam_FI D d₁ * selbergLam_FI D d₂ * fiLocalDensity (Nat.lcm d₁ d₂))
        = ∑ d₁ ∈ selbergSupportFI D, ∑ d₂ ∈ selbergSupportFI D, ∑ e ∈ selbergSupportFI D,
            if e ∣ d₁ ∧ e ∣ d₂ then
              selbergF_FI e * ((selbergLam_FI D d₁ * fiLocalDensity d₁) *
                (selbergLam_FI D d₂ * fiLocalDensity d₂))
            else 0 :=
          Finset.sum_congr rfl (fun d₁ h1 => Finset.sum_congr rfl (fun d₂ h2 => hpt d₁ h1 d₂ h2))
      _ = ∑ e ∈ selbergSupportFI D, ∑ d₁ ∈ selbergSupportFI D, ∑ d₂ ∈ selbergSupportFI D,
            if e ∣ d₁ ∧ e ∣ d₂ then
              selbergF_FI e * ((selbergLam_FI D d₁ * fiLocalDensity d₁) *
                (selbergLam_FI D d₂ * fiLocalDensity d₂))
            else 0 := by
          trans (∑ d₁ ∈ selbergSupportFI D, ∑ e ∈ selbergSupportFI D, ∑ d₂ ∈ selbergSupportFI D,
            if e ∣ d₁ ∧ e ∣ d₂ then
              selbergF_FI e * ((selbergLam_FI D d₁ * fiLocalDensity d₁) *
                (selbergLam_FI D d₂ * fiLocalDensity d₂))
            else 0)
          · exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          · exact Finset.sum_comm
      _ = ∑ e ∈ selbergSupportFI D, selbergF_FI e *
            (∑ d ∈ (selbergSupportFI D).filter (fun d => e ∣ d), selbergLam_FI D d * fiLocalDensity d) ^ 2 := by
          apply Finset.sum_congr rfl; intro e _
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          simp_rw [Finset.mul_sum, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro d₁ _
          by_cases h1 : e ∣ d₁
          · simp only [h1, true_and, ↓reduceIte]
          · simp [h1]
  have hinner : ∀ e ∈ selbergSupportFI D,
      (∑ d ∈ (selbergSupportFI D).filter (fun d => e ∣ d), selbergLam_FI D d * fiLocalDensity d) =
      ((ArithmeticFunction.moebius e : ℤ) : ℝ) * selbergG_FI e / selbergSumG_FI D := by
    intro e he
    have hstep1 : (∑ d ∈ (selbergSupportFI D).filter (fun d => e ∣ d), selbergLam_FI D d * fiLocalDensity d) =
        (1 / selbergSumG_FI D) * ∑ d ∈ (selbergSupportFI D).filter (fun d => e ∣ d),
          ∑ m ∈ (selbergSupportFI D).filter (fun m => d ∣ m),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) * selbergG_FI m := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro d hd
      have hdS : d ∈ selbergSupportFI D := (Finset.mem_filter.mp hd).1
      have hH_ne : fiLocalDensity d ≠ 0 := (fiLocalDensity_pos_of_mem_selbergSupportFI hdS).ne'
      unfold selbergLam_FI
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m _
      field_simp [hH_ne, hG_pos.ne']
    rw [hstep1]
    have hswap : (∑ d ∈ (selbergSupportFI D).filter (fun d => e ∣ d),
          ∑ m ∈ (selbergSupportFI D).filter (fun m => d ∣ m),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) * selbergG_FI m) =
        ∑ m ∈ (selbergSupportFI D).filter (fun m => e ∣ m),
          selbergG_FI m * ∑ d ∈ (selbergSupportFI D).filter (fun d => e ∣ d ∧ d ∣ m),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) := by
      trans (∑ d ∈ selbergSupportFI D, ∑ m ∈ selbergSupportFI D,
        if e ∣ d ∧ d ∣ m then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * selbergG_FI m else 0)
      · rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro d _
        by_cases hed : e ∣ d
        · simp [hed, Finset.sum_filter]
        · simp [hed]
      · rw [Finset.sum_comm, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro m _
        by_cases hem : e ∣ m
        · simp only [hem, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro d _
          by_cases hdm : e ∣ d ∧ d ∣ m
          · simp [hdm, mul_comm]
          · simp [hdm]
        · simp only [hem, ↓reduceIte]
          apply Finset.sum_eq_zero; intro d _
          simp only [ite_eq_right_iff]
          rintro ⟨h1, h2⟩; exact absurd (dvd_trans h1 h2) hem
    rw [hswap]
    have hmob : ∀ m ∈ (selbergSupportFI D).filter (fun m => e ∣ m),
        (∑ d ∈ (selbergSupportFI D).filter (fun d => e ∣ d ∧ d ∣ m),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ)) =
        if m = e then ((ArithmeticFunction.moebius e : ℤ) : ℝ) else 0 := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmS, hem⟩
      have hm_m := mem_selbergSupportFI_iff.mp hmS
      have he_m := mem_selbergSupportFI_iff.mp he
      have hq_pos : 0 < m / e := Nat.div_pos (Nat.le_of_dvd (by omega) hem) (by omega)
      have hcop_eq : Nat.Coprime e (m / e) := by
        have hmul : e * (m / e) = m := Nat.mul_div_cancel' hem
        exact coprime_of_mul_sqf_FI (hmul.symm ▸ hm_m.2.2.2.1)
      have hbij : (∑ d ∈ (selbergSupportFI D).filter (fun d => e ∣ d ∧ d ∣ m),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ)) =
          ∑ t ∈ (m / e).divisors, ((ArithmeticFunction.moebius e : ℤ) : ℝ) *
            ((ArithmeticFunction.moebius t : ℤ) : ℝ) := by
        refine Finset.sum_bij (fun d _ => d / e) ?_ ?_ ?_ ?_
        · intro d hd
          rcases Finset.mem_filter.mp hd with ⟨_, hed, hdm⟩
          rw [Nat.mem_divisors]
          refine ⟨?_, hq_pos.ne'⟩
          rcases hdm with ⟨k, rfl⟩
          exact ⟨k, (Nat.div_mul_right_comm hed k).symm⟩
        · intro d₁ hd₁ d₂ hd₂ heq
          have h1 := (Finset.mem_filter.mp hd₁).2.1
          have h2 := (Finset.mem_filter.mp hd₂).2.1
          rw [← Nat.div_mul_cancel h1, ← Nat.div_mul_cancel h2, heq]
        · intro t ht
          rw [Nat.mem_divisors] at ht
          refine ⟨e * t, ?_, Nat.mul_div_cancel_left t (by omega)⟩
          have hmul_dvd : e * t ∣ m := by
            rcases ht.1 with ⟨k, hk⟩
            refine ⟨k, ?_⟩
            calc m = e * (m / e) := (Nat.mul_div_cancel' hem).symm
              _ = e * (t * k) := by rw [hk]
              _ = e * t * k := by ring
          exact Finset.mem_filter.mpr ⟨dvd_mem_selbergSupportFI hmS hmul_dvd, dvd_mul_right e t, hmul_dvd⟩
        · intro d hd
          rcases Finset.mem_filter.mp hd with ⟨_, hed, hdm⟩
          have htdvd : d / e ∣ m / e := by
            rcases hdm with ⟨k, rfl⟩
            exact ⟨k, (Nat.div_mul_right_comm hed k).symm⟩
          have hcop_et : Nat.Coprime e (d / e) := hcop_eq.coprime_dvd_right htdvd
          have hmul_d : e * (d / e) = d := Nat.mul_div_cancel' hed
          conv_lhs => rw [← hmul_d]
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_et]
          push_cast; rfl
      rw [hbij, ← Finset.mul_sum]
      have hsum_int : (∑ t ∈ (m / e).divisors, (ArithmeticFunction.moebius t : ℤ)) =
          if m / e = 1 then 1 else 0 := by
        have h := ArithmeticFunction.moebius_mul_coe_zeta
        have hval := ArithmeticFunction.ext_iff.mp h (m / e)
        simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
          ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply, Nat.cast_ite,
          Nat.cast_one, Nat.cast_zero] at hval
        have hdiv : (∑ x ∈ Nat.divisorsAntidiagonal (m / e),
            ArithmeticFunction.moebius x.1 * if x.2 = 0 then (0 : ℤ) else 1) =
            ∑ t ∈ (m / e).divisors, ArithmeticFunction.moebius t := by
          rw [Nat.sum_divisorsAntidiagonal
            (f := fun a b => ArithmeticFunction.moebius a * if b = 0 then (0 : ℤ) else 1)]
          apply Finset.sum_congr rfl; intro t ht
          have hne : m / e / t ≠ 0 := by
            have hd := (Nat.mem_divisors.mp ht).1
            have := Nat.div_pos (Nat.le_of_dvd hq_pos hd) (Nat.pos_of_dvd_of_pos hd hq_pos); omega
          simp [hne]
        rw [← hdiv, hval]
      have hsum_r : (∑ t ∈ (m / e).divisors, ((ArithmeticFunction.moebius t : ℤ) : ℝ)) =
          if m / e = 1 then 1 else 0 := by
        rw [← Int.cast_sum, hsum_int]
        split_ifs <;> simp
      rw [hsum_r]
      have hiff : m / e = 1 ↔ m = e := by
        constructor
        · intro h1; rw [← Nat.mul_div_cancel' hem, h1, mul_one]
        · rintro rfl; exact Nat.div_self (by omega)
      by_cases hme : m = e
      · subst hme; simp [Nat.div_self (by omega : 0 < m)]
      · have hne : m / e ≠ 1 := mt hiff.mp hme
        simp [hme, hne]
    have hsum_eval : (∑ m ∈ (selbergSupportFI D).filter (fun m => e ∣ m),
          selbergG_FI m * ∑ d ∈ (selbergSupportFI D).filter (fun d => e ∣ d ∧ d ∣ m),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ)) =
        selbergG_FI e * ((ArithmeticFunction.moebius e : ℤ) : ℝ) := by
      have h1 : ∀ m ∈ (selbergSupportFI D).filter (fun m => e ∣ m),
          selbergG_FI m * ∑ d ∈ (selbergSupportFI D).filter (fun d => e ∣ d ∧ d ∣ m),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) =
          if m = e then selbergG_FI e * ((ArithmeticFunction.moebius e : ℤ) : ℝ) else 0 := by
        intro m hm
        rw [hmob m hm]
        split_ifs with hme
        · subst hme; rfl
        · ring
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
      simp [he]
    rw [hsum_eval]; ring
  rw [hdiag]
  have hterm : ∀ e ∈ selbergSupportFI D,
      selbergF_FI e * (∑ d ∈ (selbergSupportFI D).filter (fun d => e ∣ d),
        selbergLam_FI D d * fiLocalDensity d) ^ 2 =
      selbergG_FI e / (selbergSumG_FI D) ^ 2 := by
    intro e he
    rw [hinner e he]
    have hsqf : Squarefree e := (mem_selbergSupportFI_iff.mp he).2.2.2.1
    have hmu_sq : (((ArithmeticFunction.moebius e : ℤ) : ℝ)) ^ 2 = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsqf]
      push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hfg := selbergF_FI_mul_selbergG_FI he
    calc selbergF_FI e * (((ArithmeticFunction.moebius e : ℤ) : ℝ) * selbergG_FI e / selbergSumG_FI D) ^ 2
        = (selbergF_FI e * selbergG_FI e) * (((ArithmeticFunction.moebius e : ℤ) : ℝ) ^ 2) *
            (selbergG_FI e / (selbergSumG_FI D) ^ 2) := by ring
      _ = 1 * 1 * (selbergG_FI e / (selbergSumG_FI D) ^ 2) := by rw [hfg, hmu_sq]
      _ = selbergG_FI e / (selbergSumG_FI D) ^ 2 := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  change selbergSumG_FI D / (selbergSumG_FI D) ^ 2 = 1 / selbergSumG_FI D
  field_simp [hG_pos.ne']

/-- Smooth reciprocal sum bound: `∑_{1 <= m <= D, m.primeFactors ⊆ S} 1/m <= ∏_{q ∈ S} q / (q - 1)`. -/
private lemma sum_smooth_inv_le_prod_FI (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q) (D : ℕ) :
    (∑ m ∈ (Finset.Icc 1 D).filter (fun m => m.primeFactors ⊆ S), (1 : ℝ) / (m : ℝ)) ≤
    ∏ q ∈ S, ((q : ℝ) / ((q : ℝ) - 1)) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : (Finset.Icc 1 D).filter (fun m => m.primeFactors ⊆ ∅) ⊆ {1} := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, hpf⟩
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
      rw [Finset.mem_singleton]
      by_contra hne
      have hmin : m.minFac ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne, Nat.minFac_dvd m, by omega⟩
      exact Finset.notMem_empty _ (hpf hmin)
    calc (∑ m ∈ (Finset.Icc 1 D).filter (fun m => m.primeFactors ⊆ ∅), (1 : ℝ) / (m : ℝ))
        ≤ ∑ m ∈ ({1} : Finset ℕ), (1 : ℝ) / (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | @insert q S hq_notin ih =>
    have hq_pr : Nat.Prime q := hS q (Finset.mem_insert_self q S)
    have hS' : ∀ p ∈ S, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hq_notin]
    set A := (Finset.Icc 1 D).filter (fun m => m.primeFactors ⊆ insert q S)
    set B := (Finset.Icc 1 D).filter (fun m => m.primeFactors ⊆ S)
    have hsub_img : A ⊆ ((Finset.range (D + 1)) ×ˢ B).image (fun km => q ^ km.1 * km.2) := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, hpf⟩
      rcases Finset.mem_Icc.mp hmI with ⟨hm1, hmD⟩
      set k := m.factorization q
      set m' := m / q ^ k
      have hqk_dvd : q ^ k ∣ m := Nat.ordProj_dvd m q
      have hmul : q ^ k * m' = m := Nat.mul_div_cancel' hqk_dvd
      have hm'_pos : 1 ≤ m' :=
        Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hmul; omega)
      have hm'_le : m' ≤ D := by
        have : m' ≤ q ^ k * m' := Nat.le_mul_of_pos_left m' (pow_pos hq_pr.pos k)
        omega
      have hk_le : k ≤ D := by
        have h2k : k < 2 ^ k := Nat.lt_two_pow_self
        have hqk_ge : 2 ^ k ≤ q ^ k := Nat.pow_le_pow_left hq_pr.two_le k
        have hqk_le : q ^ k ≤ m := Nat.le_of_dvd (by omega) hqk_dvd
        omega
      have hm'_pf : m'.primeFactors ⊆ S := by
        intro p hp
        have hp_m : p ∈ m.primeFactors := by
          rw [← hmul, Nat.primeFactors_mul (pow_pos hq_pr.pos k).ne' (by omega)]
          exact Finset.mem_union_right _ hp
        rcases Finset.mem_insert.mp (hpf hp_m) with rfl | hpS
        · exfalso
          have hcop : Nat.Coprime (p ^ k) m' := (Nat.coprime_ordCompl hq_pr (by omega)).pow_left k
          have hp_dvd_m' : p ∣ m' := Nat.dvd_of_mem_primeFactors hp
          by_cases hk0 : k = 0
          · have hpf_pos : 0 < m.factorization p :=
              Nat.Prime.factorization_pos_of_dvd hq_pr (by omega) (Nat.dvd_of_mem_primeFactors hp_m)
            omega
          · have hq_dvd_qk : p ∣ p ^ k := dvd_pow_self p hk0
            have h1 := Nat.dvd_gcd hq_dvd_qk hp_dvd_m'
            rw [hcop.gcd_eq_one] at h1
            exact hq_pr.not_dvd_one h1
        · exact hpS
      rw [Finset.mem_image]
      exact ⟨(k, m'), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm'_pos, hm'_le⟩, hm'_pf⟩⟩, hmul⟩
    have hsum_le : (∑ m ∈ A, (1 : ℝ) / (m : ℝ)) ≤
        (∑ k ∈ Finset.range (D + 1), (1 / (q : ℝ)) ^ k) * (∑ m' ∈ B, (1 : ℝ) / (m' : ℝ)) := by
      set img : Finset ℕ := ((Finset.range (D + 1)) ×ˢ B).image (fun km : ℕ × ℕ => q ^ km.1 * km.2)
      have h1 : (∑ m ∈ A, (1 : ℝ) / (m : ℝ)) ≤ ∑ m ∈ img, (1 : ℝ) / (m : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => by positivity)
      have h2 : (∑ m ∈ img, (1 : ℝ) / (m : ℝ)) ≤
          ∑ km ∈ (Finset.range (D + 1)) ×ˢ B, (1 : ℝ) / ((q ^ km.1 * km.2 : ℕ) : ℝ) :=
        Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
      have h3 : (∑ km ∈ (Finset.range (D + 1)) ×ˢ B, (1 : ℝ) / ((q ^ km.1 * km.2 : ℕ) : ℝ)) =
          (∑ k ∈ Finset.range (D + 1), (1 / (q : ℝ)) ^ k) * (∑ m' ∈ B, (1 : ℝ) / (m' : ℝ)) := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl; intro k _
        apply Finset.sum_congr rfl; intro m' _
        simp only [Nat.cast_mul, Nat.cast_pow, one_div_pow]; ring
      exact h1.trans (h2.trans h3.le)
    have hgeom : (∑ k ∈ Finset.range (D + 1), (1 / (q : ℝ)) ^ k) ≤ (q : ℝ) / ((q : ℝ) - 1) := by
      have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pr.one_lt
      have hr_lt1 : 1 / (q : ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact hq_gt1
      rw [geom_sum_eq (ne_of_lt hr_lt1)]
      have hrewrite : ((1 / (q : ℝ)) ^ (D + 1) - 1) / (1 / (q : ℝ) - 1) =
          (1 - (1 / (q : ℝ)) ^ (D + 1)) / (1 - 1 / (q : ℝ)) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [hrewrite]
      have hden_pos : 0 < 1 - 1 / (q : ℝ) := by linarith
      have hnum_le : 1 - (1 / (q : ℝ)) ^ (D + 1) ≤ 1 := by
        have : (0 : ℝ) ≤ (1 / (q : ℝ)) ^ (D + 1) := by positivity
        linarith
      have hle : (1 - (1 / (q : ℝ)) ^ (D + 1)) / (1 - 1 / (q : ℝ)) ≤ 1 / (1 - 1 / (q : ℝ)) :=
        div_le_div_of_nonneg_right hnum_le hden_pos.le
      have heq : 1 / (1 - 1 / (q : ℝ)) = (q : ℝ) / ((q : ℝ) - 1) := by
        have hq0 : (q : ℝ) ≠ 0 := by linarith
        have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hq0, hq1]
      linarith
    have hB_nn : 0 ≤ ∑ m' ∈ B, (1 : ℝ) / (m' : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
    have hq_nn : 0 ≤ (q : ℝ) / ((q : ℝ) - 1) := by
      have : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pr.one_lt
      positivity
    exact hsum_le.trans (mul_le_mul hgeom (ih hS') hB_nn hq_nn)

/-- Grouping `fiModelWeight n / n` over `1 <= n <= D` by radical `e ∈ selbergSupportFI D`
shows `∑_{n=1}^D fiModelWeight n / n <= selbergSumG_FI D`. -/
lemma sum_fiModelWeight_div_le_selbergSumG_FI (D : ℕ) :
    ∑ n ∈ Finset.Icc 1 D, (fiModelWeight n : ℝ) / (n : ℝ) ≤ selbergSumG_FI D := by
  classical
  -- Filter to `0 < fiModelWeight n`
  set S_pos := (Finset.Icc 1 D).filter (fun n => 0 < fiModelWeight n)
  have hfilt : ∑ n ∈ Finset.Icc 1 D, (fiModelWeight n : ℝ) / (n : ℝ) =
      ∑ n ∈ S_pos, (fiModelWeight n : ℝ) / (n : ℝ) := by
    symm
    apply Finset.sum_subset_zero_on_sdiff
    · exact Finset.filter_subset _ _
    · intro n hn
      simp only [Finset.mem_sdiff, S_pos, Finset.mem_filter] at hn
      have h0 : fiModelWeight n = 0 := by
        by_contra hne
        exact hn.2 ⟨hn.1, Nat.pos_of_ne_zero hne⟩
      rw [h0, Nat.cast_zero, zero_div]
    · intro _ _; rfl
  rw [hfilt]
  -- Map `n ∈ S_pos` to its radical `rad(n) = ∏ q ∈ n.primeFactors, q ∈ selbergSupportFI D`
  have hcover : S_pos ⊆ (selbergSupportFI D).biUnion
      (fun e => (Finset.Icc 1 D).filter (fun n => n.primeFactors = e.primeFactors)) := by
    intro n hn
    simp only [S_pos, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnD⟩, hpos⟩
    have hall : ∀ q ∈ n.primeFactors, q % 4 = 1 := by
      unfold fiModelWeight at hpos
      have hn0 : n ≠ 0 := by omega
      split_ifs at hpos with h0 hcond
      · exact (hn0 h0).elim
      · exact hcond
      · omega
    set e := ∏ q ∈ n.primeFactors, q
    have he_dvd : e ∣ n := Nat.prod_primeFactors_dvd n
    have he_pos : 1 ≤ e := Nat.pos_of_dvd_of_pos he_dvd (by omega)
    have he_le : e ≤ D := (Nat.le_of_dvd (by omega) he_dvd).trans hnD
    have he_pf : e.primeFactors = n.primeFactors :=
      primeFactors_prod_primes_FI (fun q hq => Nat.prime_of_mem_primeFactors hq)
    have he_sqf : Squarefree e := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hp2
      have hp_mem : p ∈ n.primeFactors := by
        rw [← he_pf]
        exact Nat.mem_primeFactors.mpr ⟨hp, dvd_trans (dvd_mul_left p p) hp2, by omega⟩
      have hsplit : e = p * ∏ q ∈ n.primeFactors.erase p, q :=
        (Finset.mul_prod_erase n.primeFactors id hp_mem).symm
      rw [hsplit] at hp2
      have hp_rest : p ∣ ∏ q ∈ n.primeFactors.erase p, q :=
        (mul_dvd_mul_iff_left hp.ne_zero).mp hp2
      have hnot_dvd : ¬ (p ∣ ∏ q ∈ n.primeFactors.erase p, q) := by
        intro hdvd
        have hmem_er : p ∈ (∏ q ∈ n.primeFactors.erase p, q).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, hdvd,
            Finset.prod_ne_zero_iff.mpr (fun q hq =>
              (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).ne_zero)⟩
        rw [primeFactors_prod_primes_FI (fun q hq =>
          Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq))] at hmem_er
        exact Finset.notMem_erase p _ hmem_er
      exact hnot_dvd hp_rest
    have he_odd : Odd e := by
      rw [Nat.odd_iff]
      by_contra hev
      have h2_dvd : 2 ∣ e := by omega
      have h2_mem : 2 ∈ e.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2_dvd, by omega⟩
      rw [he_pf] at h2_mem
      have := hall 2 h2_mem
      omega
    have he_mem : e ∈ selbergSupportFI D := by
      rw [mem_selbergSupportFI_iff]
      exact ⟨he_pos, he_le, he_odd, he_sqf, fun q hq => hall q (he_pf ▸ hq)⟩
    rw [Finset.mem_biUnion]
    exact ⟨e, he_mem, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnD⟩, he_pf.symm⟩⟩
  have hfiber : ∀ e ∈ selbergSupportFI D,
      ∑ n ∈ (Finset.Icc 1 D).filter (fun n => n.primeFactors = e.primeFactors),
        (fiModelWeight n : ℝ) / (n : ℝ) ≤ selbergG_FI e := by
    intro e he
    rcases mem_selbergSupportFI_iff.mp he with ⟨he1, _, _, he_sqf, he_mod⟩
    set T := (Finset.Icc 1 D).filter (fun n => n.primeFactors = e.primeFactors)
    set U := (Finset.Icc 1 D).filter (fun m => m.primeFactors ⊆ e.primeFactors)
    have he_prod : ∏ q ∈ e.primeFactors, q = e := Nat.prod_primeFactors_of_squarefree he_sqf
    have he_dvd : ∀ n ∈ T, e ∣ n := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨_, hpf⟩
      rw [← he_prod, ← hpf]
      exact Nat.prod_primeFactors_dvd n
    have hmw_eq : ∀ n ∈ T, (fiModelWeight n : ℝ) = (2 : ℝ) ^ e.primeFactors.card := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hpf⟩
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hnI).1; omega
      have hall : ∀ q ∈ n.primeFactors, q % 4 = 1 := fun q hq => he_mod q (hpf ▸ hq)
      unfold fiModelWeight
      split_ifs <;> try contradiction
      rw [hpf]; push_cast; rfl
    have hinj : Set.InjOn (fun n => n / e) (↑T : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ hq
      have d1 := he_dvd n₁ (Finset.mem_coe.mp hn₁)
      have d2 := he_dvd n₂ (Finset.mem_coe.mp hn₂)
      dsimp only at hq
      rw [← Nat.mul_div_cancel' d1, ← Nat.mul_div_cancel' d2, hq]
    have hsub : T.image (fun n => n / e) ⊆ U := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
      rcases Finset.mem_filter.mp hn with ⟨hnI, hpf⟩
      rcases Finset.mem_Icc.mp hnI with ⟨hn1, hnD⟩
      have hd := he_dvd n hn
      have hq_pos : 1 ≤ n / e := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by omega)
      have hq_le : n / e ≤ D := (Nat.div_le_self n e).trans hnD
      have hq_pf : (n / e).primeFactors ⊆ e.primeFactors := by
        intro q hq
        rw [← hpf]
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
          dvd_trans (Nat.dvd_of_mem_primeFactors hq) (Nat.div_dvd_of_dvd hd), by omega⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩, hq_pf⟩
    have h1 : ∑ n ∈ T, (fiModelWeight n : ℝ) / (n : ℝ) ≤
        ((2 : ℝ) ^ e.primeFactors.card / (e : ℝ)) * ∑ m ∈ U, (1 : ℝ) / (m : ℝ) := by
      rw [Finset.mul_sum]
      have hrew : ∀ n ∈ T, (fiModelWeight n : ℝ) / (n : ℝ) =
          ((2 : ℝ) ^ e.primeFactors.card / (e : ℝ)) * ((1 : ℝ) / ((n / e : ℕ) : ℝ)) := by
        intro n hn
        rw [hmw_eq n hn]
        have hd := he_dvd n hn
        have hnat : n = e * (n / e) := (Nat.mul_div_cancel' hd).symm
        have hmul : (n : ℝ) = (e : ℝ) * ((n / e : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [hmul]; ring
      rw [Finset.sum_congr rfl hrew]
      calc ∑ n ∈ T, ((2 : ℝ) ^ e.primeFactors.card / (e : ℝ)) * ((1 : ℝ) / ((n / e : ℕ) : ℝ))
          = ∑ m ∈ T.image (fun n => n / e),
              ((2 : ℝ) ^ e.primeFactors.card / (e : ℝ)) * ((1 : ℝ) / (m : ℝ)) :=
            (Finset.sum_image
              (f := fun m : ℕ => ((2 : ℝ) ^ e.primeFactors.card / (e : ℝ)) * ((1 : ℝ) / (m : ℝ)))
              (fun x hx y hy h => hinj hx hy h)).symm
        _ ≤ ∑ m ∈ U, ((2 : ℝ) ^ e.primeFactors.card / (e : ℝ)) * ((1 : ℝ) / (m : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h2 := sum_smooth_inv_le_prod_FI e.primeFactors
      (fun q hq => Nat.prime_of_mem_primeFactors hq) D
    have hprod_id :
        ((2 : ℝ) ^ e.primeFactors.card / (e : ℝ)) *
          (∏ q ∈ e.primeFactors, ((q : ℝ) / ((q : ℝ) - 1))) = selbergG_FI e := by
      have heR : (e : ℝ) = ∏ q ∈ e.primeFactors, (q : ℝ) := by
        conv_lhs => rw [← he_prod]
        push_cast; rfl
      have h2card : (2 : ℝ) ^ e.primeFactors.card = ∏ _q ∈ e.primeFactors, (2 : ℝ) := by
        rw [Finset.prod_const]
      rw [heR, h2card, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
      unfold selbergG_FI
      apply Finset.prod_congr rfl; intro q hq
      have h5 : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast prime_ge_five_of_mem_selbergSupportFI he hq
      have hq0 : (q : ℝ) ≠ 0 := by linarith
      have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hq0, hq1]
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans hprod_id.le)
  have hbiU_eq :
      ∑ n ∈ (selbergSupportFI D).biUnion
          (fun e => (Finset.Icc 1 D).filter (fun n => n.primeFactors = e.primeFactors)),
          (fiModelWeight n : ℝ) / (n : ℝ) =
      ∑ e ∈ selbergSupportFI D,
          ∑ n ∈ (Finset.Icc 1 D).filter (fun n => n.primeFactors = e.primeFactors),
            (fiModelWeight n : ℝ) / (n : ℝ) := by
    apply Finset.sum_biUnion
    intro e₁ he₁ e₂ he₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    have hpf₁ := (Finset.mem_filter.mp hn₁).2
    have hpf₂ := (Finset.mem_filter.mp hn₂).2
    have hsqf₁ := (mem_selbergSupportFI_iff.mp (Finset.mem_coe.mp he₁)).2.2.2.1
    have hsqf₂ := (mem_selbergSupportFI_iff.mp (Finset.mem_coe.mp he₂)).2.2.2.1
    have heq_pf : e₁.primeFactors = e₂.primeFactors := hpf₁.symm.trans hpf₂
    have heq_e : e₁ = e₂ := by
      rw [← Nat.prod_primeFactors_of_squarefree hsqf₁,
        ← Nat.prod_primeFactors_of_squarefree hsqf₂, heq_pf]
    exact hne heq_e
  calc ∑ n ∈ S_pos, (fiModelWeight n : ℝ) / (n : ℝ)
      ≤ ∑ n ∈ (selbergSupportFI D).biUnion
          (fun e => (Finset.Icc 1 D).filter (fun n => n.primeFactors = e.primeFactors)),
          (fiModelWeight n : ℝ) / (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
    _ = ∑ e ∈ selbergSupportFI D,
          ∑ n ∈ (Finset.Icc 1 D).filter (fun n => n.primeFactors = e.primeFactors),
            (fiModelWeight n : ℝ) / (n : ℝ) := hbiU_eq
    _ ≤ ∑ e ∈ selbergSupportFI D, selbergG_FI e := Finset.sum_le_sum hfiber

/-- Logarithmic lower bound `selbergSumG_FI D >= (1 / 16) * log D` for sufficiently large `D`,
deduced directly from `abs_sum_fiModelWeight_dvd_sub_main_le` at `d = 1` via Abel summation. -/
theorem exists_selbergSumG_FI_lower :
    ∃ D₀ : ℕ, 16 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
      (1 / 16 : ℝ) * Real.log (D : ℝ) ≤ selbergSumG_FI D := by
  obtain ⟨K₀, hK0_16, hK0_ceil⟩ : ∃ K₀ : ℕ, 16 ≤ K₀ ∧ (1000 : ℝ) ^ (4 : ℕ) ≤ (K₀ : ℝ) := by
    refine ⟨⌈(1000 : ℝ) ^ (4 : ℕ)⌉₊ + 16, Nat.le_add_left 16 _, ?_⟩
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right _ 16))
  obtain ⟨D₀, hD0_16, hD0_sq⟩ : ∃ D₀ : ℕ, 16 ≤ D₀ ∧ (K₀ + 1) * (K₀ + 1) ≤ D₀ :=
    ⟨(K₀ + 1) * (K₀ + 1) + 16, Nat.le_add_left 16 _, Nat.le_add_right _ 16⟩
  refine ⟨D₀, hD0_16, fun D hD => ?_⟩
  have hD_ge_sq : (K₀ + 1) * (K₀ + 1) ≤ D := le_trans hD0_sq hD
  have hK0_lt_D : K₀ < D := by nlinarith [hK0_16, hD_ge_sq]
  have hD1 : 1 ≤ D := by omega
  -- Step 1: For every `k >= K₀`, `M(k) = ∑_{m=1}^k fiModelWeight m >= k / 8`
  let M : ℕ → ℝ := fun k => ∑ m ∈ Finset.Icc 1 k, (fiModelWeight m : ℝ)
  have hM_nn : ∀ k : ℕ, 0 ≤ M k := fun k => Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hM_lb : ∀ k : ℕ, K₀ ≤ k → (k : ℝ) / 8 ≤ M k := by
    intro k hk
    have hk1 : 1 ≤ k := le_trans (by omega : 1 ≤ 16) (le_trans hK0_16 hk)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hmain := abs_sum_fiModelWeight_dvd_sub_main_le hk1 le_rfl odd_one squarefree_one
    have hdiv1 : (1 : ℕ).divisors.card = 1 := by decide
    simp only [Nat.div_one, one_mul, fiLocalDensity_one, rho_one, hdiv1, Nat.cast_one,
      div_one] at hmain
    have hlo := (abs_le.mp hmain).1
    have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
    have hmain_ge : (k : ℝ) / 4 ≤ (k : ℝ) / Real.pi :=
      div_le_div_of_nonneg_left hk_pos.le Real.pi_pos hpi_lt4.le
    have hk14_ge : (1000 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 4) := by
      have hK0_le : (1000 : ℝ) ^ (4 : ℕ) ≤ (k : ℝ) := hK0_ceil.trans (by exact_mod_cast hk)
      have hpow := Real.rpow_le_rpow (by positivity) hK0_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hpow
      norm_num at hpow
      exact hpow
    have hlog_k : Real.log (k : ℝ) ≤ 4 * (k : ℝ) ^ ((1 : ℝ) / 4) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hk_pos ((1 : ℝ) / 4))
      rw [Real.log_rpow hk_pos] at h; linarith
    have hsqrt_k : Real.sqrt (k : ℝ) = (k : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow (k : ℝ)
    have hprod34 : (k : ℝ) ^ ((1 : ℝ) / 2) * (k : ℝ) ^ ((1 : ℝ) / 4) = (k : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    have hprod1 : (k : ℝ) ^ ((3 : ℝ) / 4) * (k : ℝ) ^ ((1 : ℝ) / 4) = (k : ℝ) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    have herr_le : 18 * Real.sqrt (k : ℝ) * (Real.log (k : ℝ) + 1) + 4 ≤ (k : ℝ) / 8 := by
      rw [hsqrt_k]
      have h1_le14 : (1 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 4) := by linarith
      have h1_le34 : (1 : ℝ) ≤ (k : ℝ) ^ ((3 : ℝ) / 4) :=
        Real.one_le_rpow (by exact_mod_cast hk1) (by norm_num)
      have hstepA : 18 * (k : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (k : ℝ) + 1) + 4 ≤
          94 * (k : ℝ) ^ ((3 : ℝ) / 4) := by
        have hm : (k : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (k : ℝ) + 1) ≤
            5 * (k : ℝ) ^ ((3 : ℝ) / 4) := by
          calc (k : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (k : ℝ) + 1)
              ≤ (k : ℝ) ^ ((1 : ℝ) / 2) * (5 * (k : ℝ) ^ ((1 : ℝ) / 4)) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = 5 * ((k : ℝ) ^ ((1 : ℝ) / 2) * (k : ℝ) ^ ((1 : ℝ) / 4)) := by ring
            _ = 5 * (k : ℝ) ^ ((3 : ℝ) / 4) := by rw [hprod34]
        linarith
      have hstepB : 94 * (k : ℝ) ^ ((3 : ℝ) / 4) ≤ (k : ℝ) / 8 := by
        have : 8 * 94 * (k : ℝ) ^ ((3 : ℝ) / 4) ≤ (k : ℝ) ^ ((1 : ℝ) / 4) * (k : ℝ) ^ ((3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        rw [mul_comm ((k : ℝ) ^ ((1 : ℝ) / 4)), hprod1] at this
        linarith
      exact hstepA.trans hstepB
    dsimp only [M]
    linarith
  -- Step 2: Apply Abel summation on `[1, D]` with `f n = 1 / n`
  have habel := sum_Icc_mul_eq_abel hD1 (fun n => (fiModelWeight n : ℝ)) (fun n => (1 : ℝ) / (n : ℝ))
  have hlhs_eq : ∑ n ∈ Finset.Icc 1 D, (fiModelWeight n : ℝ) * ((1 : ℝ) / (n : ℝ)) =
      ∑ n ∈ Finset.Icc 1 D, (fiModelWeight n : ℝ) / (n : ℝ) := by
    apply Finset.sum_congr rfl; intro n _; ring
  rw [hlhs_eq] at habel
  have hdiff_nn : ∀ n : ℕ, 1 ≤ n → 0 ≤ (1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (1 : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one hn_pos (by exact_mod_cast Nat.le_succ n)
    linarith
  have hsub_K0 : Finset.Icc K₀ (D - 1) ⊆ Finset.Icc 1 (D - 1) := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
    exact Finset.mem_Icc.mpr ⟨le_trans (by omega : 1 ≤ 16) (le_trans hK0_16 h1), h2⟩
  have htail_ge :
      (1 / 8 : ℝ) * (∑ n ∈ Finset.Icc K₀ (D - 1), (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
      ∑ n ∈ Finset.Icc 1 D, (fiModelWeight n : ℝ) / (n : ℝ) := by
    rw [habel]
    have hMD_nn : 0 ≤ M D * ((1 : ℝ) / (D : ℝ)) := mul_nonneg (hM_nn D) (by positivity)
    have hs1 : ∑ n ∈ Finset.Icc K₀ (D - 1), M n * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
        ∑ n ∈ Finset.Icc 1 (D - 1), M n * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_K0
        (fun n hn _ => mul_nonneg (hM_nn n) (hdiff_nn n (Finset.mem_Icc.mp hn).1))
    have hs2 : (1 / 8 : ℝ) * (∑ n ∈ Finset.Icc K₀ (D - 1), (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
        ∑ n ∈ Finset.Icc K₀ (D - 1), M n * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨hnK, _⟩
      have hn1 : 1 ≤ n := le_trans (by omega : 1 ≤ 16) (le_trans hK0_16 hnK)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
      have hdiff_id : (1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) =
          1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hn_pos.ne', hn1_pos.ne']; ring
      calc (1 / 8 : ℝ) * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))
          = ((n : ℝ) / 8) * (1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) := by
            field_simp [hn_pos.ne', hn1_pos.ne']
        _ = ((n : ℝ) / 8) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
            rw [← hdiff_id]
        _ ≤ M n * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (hM_lb n hnK) (hdiff_nn n hn1)
    linarith
  -- Step 3: Telescope `∑_{n=K₀}^{D-1} 1/(n+1) >= log (D + 1) - log (K₀ + 1) >= (1 / 2) * log D`
  have hharm_lb : (1 / 2 : ℝ) * Real.log (D : ℝ) ≤
      ∑ n ∈ Finset.Icc K₀ (D - 1), (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    have hstep_lb : ∀ m : ℕ, 1 ≤ m →
        Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ (1 : ℝ) / (m : ℝ) := by
      intro m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 1)
      have h := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
      rw [Real.log_div hm1_pos.ne' hm_pos.ne'] at h
      have hdiv : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = (1 : ℝ) / (m : ℝ) := by
        push_cast; field_simp [hm_pos.ne']; ring
      linarith
    have htele : ∀ t : ℕ,
        Real.log ((K₀ + 1 + t : ℕ) : ℝ) - Real.log ((K₀ + 1 : ℕ) : ℝ) ≤
          ∑ n ∈ Finset.Icc K₀ (K₀ + t - 1), (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      intro t
      induction t with
      | zero =>
        have hemp : Finset.Icc K₀ (K₀ + 0 - 1) = ∅ := by
          ext j; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hemp, Finset.sum_empty]; simp
      | succ s ih =>
        have hsp : Finset.Icc K₀ (K₀ + (s + 1) - 1) =
            insert (K₀ + s) (Finset.Icc K₀ (K₀ + s - 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        have hs := hstep_lb (K₀ + s + 1) (by omega)
        have hadd1 : K₀ + 1 + (s + 1) = K₀ + s + 1 + 1 := by omega
        have hadd2 : K₀ + 1 + s = K₀ + s + 1 := by omega
        rw [hadd1]; rw [hadd2] at ih
        linarith
    have hDeq : D - 1 = K₀ + (D - K₀) - 1 := by omega
    have hD_add : K₀ + 1 + (D - K₀) = D + 1 := by omega
    have ht := htele (D - K₀)
    rw [← hDeq, hD_add] at ht
    have hlogD_le : Real.log (D : ℝ) ≤ Real.log ((D + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hD1) (by exact_mod_cast Nat.le_succ D)
    have hK0_sq : ((K₀ + 1 : ℕ) : ℝ) ^ 2 ≤ (D : ℝ) := by
      have hnat_sq : (K₀ + 1) ^ 2 ≤ D := by rw [sq]; exact hD_ge_sq
      exact_mod_cast hnat_sq
    have hlogK_le : 2 * Real.log ((K₀ + 1 : ℕ) : ℝ) ≤ Real.log (D : ℝ) := by
      have h := Real.log_le_log (by positivity) hK0_sq
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have hK_half : Real.log ((K₀ + 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * Real.log (D : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hlogK_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hid : (1 / 2 : ℝ) * (2 * Real.log ((K₀ + 1 : ℕ) : ℝ)) = Real.log ((K₀ + 1 : ℕ) : ℝ) := by ring
      rwa [hid] at hm
    calc (1 / 2 : ℝ) * Real.log (D : ℝ)
        = Real.log (D : ℝ) - (1 / 2 : ℝ) * Real.log (D : ℝ) := by ring
      _ ≤ Real.log ((D + 1 : ℕ) : ℝ) - Real.log ((K₀ + 1 : ℕ) : ℝ) :=
          sub_le_sub hlogD_le hK_half
      _ ≤ ∑ n ∈ Finset.Icc K₀ (D - 1), (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := ht
  have hrad := sum_fiModelWeight_div_le_selbergSumG_FI D
  linarith

set_option maxHeartbeats 800000 in
/-- Narrow-strip Buchstab upper bound for `fiOddRep` from the explicit extended Type I hypothesis
`TypeIExtendedBoundFI` via Selberg's quadratic form at sieve level `D_s = ⌊x ^ (1 / 2000)⌋₊`. -/
theorem fiOddRep_selberg_strip_upper_of_typeI_extended
    (hTypeIExt : TypeIExtendedBoundFI) :
    ∃ C_odd : ℝ, 0 < C_odd ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 12 →
        ∃ X_o : ℝ, 16 ≤ X_o ∧
          ∀ x : ℝ, X_o ≤ x →
            buchstabTerm (fun n => (fiOddRep n : ℝ)) ⌊x⌋₊
              ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ (Nat.sqrt ⌊x⌋₊ + 1) ≤
              C_odd * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) := by
  obtain ⟨C_ext, X_ext, hCext_pos, hXext16, hExt⟩ := hTypeIExt
  obtain ⟨C_psi, hCpsi1, hpsi⟩ := exists_psi_linear_upper
  obtain ⟨D₀, hD0_16, hG_low⟩ := exists_selbergSumG_FI_lower
  refine ⟨2000000 * C_psi + 10, by positivity, fun δ hδ_pos hδ_le => ?_⟩
  obtain ⟨M_req, hM_pos, hM_ge⟩ : ∃ M_req : ℝ, 0 < M_req ∧ 1000 * C_ext / δ ≤ M_req :=
    ⟨1000 * C_ext / δ + 1, by positivity, le_add_of_nonneg_right zero_le_one⟩
  obtain ⟨X_o, hXo_ext, hXo_4096, hXo_200k, hXo_inv, hXo_D0, hXo_M⟩ :
      ∃ X_o : ℝ, X_ext ≤ X_o ∧ (4096 : ℝ) ≤ X_o ∧
        Real.exp 200000 ≤ X_o ∧
        Real.exp (4 / δ) ≤ X_o ∧
        Real.exp (2000 * Real.log ((D₀ : ℝ) + 4)) ≤ X_o ∧
        Real.exp (1000 * Real.log M_req) ≤ X_o := by
    let L1 := max (200000 : ℝ) (4 / δ)
    let L2 := max (2000 * Real.log ((D₀ : ℝ) + 4)) (1000 * Real.log M_req)
    let L := max L1 L2
    refine ⟨max (max X_ext 4096) (Real.exp L),
      (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _),
      (Real.exp_le_exp.mpr ((le_max_left _ _).trans (le_max_left _ _))).trans (le_max_right _ _),
      (Real.exp_le_exp.mpr ((le_max_right _ _).trans (le_max_left _ _))).trans (le_max_right _ _),
      (Real.exp_le_exp.mpr ((le_max_left _ _).trans (le_max_right _ _))).trans (le_max_right _ _),
      (Real.exp_le_exp.mpr ((le_max_right _ _).trans (le_max_right _ _))).trans (le_max_right _ _)⟩
  refine ⟨X_o, le_trans hXext16 hXo_ext, fun x hx => ?_⟩
  have hx_ext : X_ext ≤ x := hXo_ext.trans hx
  have hx4096 : (4096 : ℝ) ≤ x := hXo_4096.trans hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlog_of_exp : ∀ a : ℝ, Real.exp a ≤ x → a ≤ Real.log x := fun a ha => by
    have h := Real.log_le_log (Real.exp_pos a) ha
    rwa [Real.log_exp] at h
  have hlogx_ge200k : (200000 : ℝ) ≤ Real.log x := hlog_of_exp _ (hXo_200k.trans hx)
  have hlogx_ge_inv : 4 / δ ≤ Real.log x := hlog_of_exp _ (hXo_inv.trans hx)
  have hlogx_ge_D0 : 2000 * Real.log ((D₀ : ℝ) + 4) ≤ Real.log x := hlog_of_exp _ (hXo_D0.trans hx)
  have hlogx_ge_M : 1000 * Real.log M_req ≤ Real.log x := hlog_of_exp _ (hXo_M.trans hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  set N : ℕ := ⌊x⌋₊
  set A : ℕ := ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊
  set B : ℕ := Nat.sqrt N
  set D_s : ℕ := ⌊x ^ ((1 : ℝ) / 2000)⌋₊
  have hN_le_x : (N : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hB_le_sqrt : (B : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    have hsq : ((B : ℝ)) ^ 2 ≤ x :=
      (by exact_mod_cast Nat.sqrt_le' N : ((B : ℝ)) ^ 2 ≤ (N : ℝ)).trans hN_le_x
    exact Real.le_sqrt_of_sq_le hsq
  have hDs_le : (D_s : ℝ) ≤ x ^ ((1 : ℝ) / 2000) := Nat.floor_le (Real.rpow_nonneg hx_pos.le _)
  have hx2000_ge_D0 : (D₀ : ℝ) + 4 ≤ x ^ ((1 : ℝ) / 2000) := by
    have h1 : Real.exp (Real.log ((D₀ : ℝ) + 4)) ≤ x ^ ((1 : ℝ) / 2000) := by
      rw [Real.rpow_def_of_pos hx_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    rwa [Real.exp_log (by positivity)] at h1
  have hDs_big : D₀ ≤ D_s :=
    Nat.le_floor (le_trans (by linarith : (D₀ : ℝ) ≤ (D₀ : ℝ) + 4) hx2000_ge_D0)
  have hDs1 : 1 ≤ D_s := le_trans (by omega : 1 ≤ 16) (le_trans hD0_16 hDs_big)
  have hexp_lb : (5 : ℝ) / 12 ≤ (1 : ℝ) / 2 - δ := by linarith
  have hDs2_lt_A : D_s * D_s < A := by
    have hDs2_le : ((D_s * D_s : ℕ) : ℝ) ≤ x ^ ((1 : ℝ) / 1000) := by
      push_cast
      calc (D_s : ℝ) * (D_s : ℝ) ≤ x ^ ((1 : ℝ) / 2000) * x ^ ((1 : ℝ) / 2000) :=
            mul_le_mul hDs_le hDs_le (Nat.cast_nonneg _) (by positivity)
        _ = x ^ ((1 : ℝ) / 1000) := by rw [← Real.rpow_add hx_pos]; norm_num
    have hgap : x ^ ((1 : ℝ) / 1000) + 2 ≤ x ^ ((5 : ℝ) / 12) := by
      have hfactor : x ^ ((5 : ℝ) / 12) = x ^ ((1 : ℝ) / 1000) * x ^ ((1247 : ℝ) / 3000) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      have hx498 : (4 : ℝ) ≤ x ^ ((1247 : ℝ) / 3000) := by
        have h1 : (4 : ℝ) ≤ x ^ ((1 : ℝ) / 2000) :=
          le_trans (le_add_of_nonneg_left (Nat.cast_nonneg D₀)) hx2000_ge_D0
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
      have hx1000_ge1 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 1000) := Real.one_le_rpow hx1 (by norm_num)
      rw [hfactor]; nlinarith
    have hxA_ge : x ^ ((5 : ℝ) / 12) ≤ x ^ ((1 : ℝ) / 2 - δ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 hexp_lb
    have hltA := Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 2 - δ))
    have hltR : ((D_s * D_s : ℕ) : ℝ) < (A : ℝ) := by linarith
    exact_mod_cast hltR
  have hA_ge16 : 16 ≤ A := by
    have h16_Ds : 16 ≤ D_s * D_s := by nlinarith [hD0_16, hDs_big]
    omega
  have hA_gt_half : x ^ ((1 : ℝ) / 2 - δ) / 2 ≤ (A : ℝ) := by
    have hlt := Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 2 - δ))
    have hge16 : (16 : ℝ) ≤ x ^ ((1 : ℝ) / 2 - δ) := by
      have : (16 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge16
      exact this.trans (Nat.floor_le (by positivity))
    linarith
  by_cases hAB : A ≤ B
  · unfold buchstabTerm
    rw [Nat.add_sub_cancel]
    set P_st := (Finset.Icc A B).filter Nat.Prime
    set S_D := selbergSupportFI D_s
    let lam : ℕ → ℝ := selbergLam_FI D_s
    -- Step 1: Pointwise Selberg upper bound for each `p ∈ P_st`
    have hselberg_p : ∀ p ∈ P_st,
        siftedCongSum (fun n => (fiOddRep n : ℝ)) N p p ≤
        ∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, lam d₁ * lam d₂ * fiCongCount x (p * Nat.lcm d₁ d₂) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩
      rcases Finset.mem_Icc.mp hpI with ⟨hpA, _⟩
      have hp_gt_Ds : D_s < p := by nlinarith [hDs1, hDs2_lt_A]
      -- On `m` with `isRough p m`, only `d = 1` in `S_D` divides `m`
      have hlam_rough : ∀ m : ℕ, isRough p m →
          (1 : ℝ) = (∑ d ∈ S_D.filter (fun d => d ∣ m), lam d) ^ 2 := by
        intro m hrough
        have hsingleton : S_D.filter (fun d => d ∣ m) = {1} := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hdS, hdm⟩
            by_contra hne1
            have hd_le : d ≤ D_s := (mem_selbergSupportFI_iff.mp hdS).2.1
            have hmf_pr : d.minFac.Prime := Nat.minFac_prime hne1
            have hmf_le : d.minFac ≤ d := Nat.minFac_le (Nat.pos_of_ne_zero
              (by have := (mem_selbergSupportFI_iff.mp hdS).1; omega))
            exact hrough d.minFac (by omega) hmf_pr (dvd_trans (Nat.minFac_dvd d) hdm)
          · rintro rfl
            exact ⟨one_mem_selbergSupportFI hDs1, one_dvd m⟩
        rw [hsingleton, Finset.sum_singleton]
        dsimp only [lam]
        rw [selbergLam_FI_one hDs1]; norm_num
      have hstep_sq :
          siftedCongSum (fun n => (fiOddRep n : ℝ)) N p p ≤
          ∑ m ∈ Finset.Icc 1 (N / p), (fiOddRep (p * m) : ℝ) *
            (∑ d ∈ S_D.filter (fun d => d ∣ m), lam d) ^ 2 := by
        unfold siftedCongSum
        rw [Finset.sum_filter]
        apply Finset.sum_le_sum; intro m _
        by_cases hr : isRough p m
        · simp only [hr, ↓reduceIte]
          rw [← hlam_rough m hr, mul_one]
        · simp only [hr, ↓reduceIte]
          exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      -- Swap sum over `m` with `d₁, d₂ ∈ S_D`
      have hswap_m :
          ∑ m ∈ Finset.Icc 1 (N / p), (fiOddRep (p * m) : ℝ) *
            (∑ d ∈ S_D.filter (fun d => d ∣ m), lam d) ^ 2 =
          ∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, lam d₁ * lam d₂ *
            (∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => Nat.lcm d₁ d₂ ∣ m),
              (fiOddRep (p * m) : ℝ)) := by
        have hexp_m : ∀ m ∈ Finset.Icc 1 (N / p),
            (fiOddRep (p * m) : ℝ) * (∑ d ∈ S_D.filter (fun d => d ∣ m), lam d) ^ 2 =
            ∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D,
              if Nat.lcm d₁ d₂ ∣ m then lam d₁ * lam d₂ * (fiOddRep (p * m) : ℝ) else 0 := by
          intro m _
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          simp_rw [Finset.mul_sum, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro d₁ _
          by_cases h1 : d₁ ∣ m
          · simp only [h1, ↓reduceIte]
            apply Finset.sum_congr rfl; intro d₂ _
            by_cases h2 : d₂ ∣ m
            · have hlcm : Nat.lcm d₁ d₂ ∣ m := Nat.lcm_dvd h1 h2
              simp only [h2, hlcm, ↓reduceIte]; ring
            · have hlcm : ¬ Nat.lcm d₁ d₂ ∣ m := fun h => h2 ((Nat.lcm_dvd_iff.mp h).2)
              simp only [h2, hlcm, ↓reduceIte]
          · have hnot : ∀ d₂, ¬ Nat.lcm d₁ d₂ ∣ m := fun d₂ h => h1 ((Nat.lcm_dvd_iff.mp h).1)
            simp only [h1, ↓reduceIte]
            symm; apply Finset.sum_eq_zero; intro d₂ _; simp only [hnot d₂, ↓reduceIte]
        rw [Finset.sum_congr rfl hexp_m]
        trans (∑ d₁ ∈ S_D, ∑ m ∈ Finset.Icc 1 (N / p), ∑ d₂ ∈ S_D,
          if Nat.lcm d₁ d₂ ∣ m then lam d₁ * lam d₂ * (fiOddRep (p * m) : ℝ) else 0)
        · exact Finset.sum_comm
        · apply Finset.sum_congr rfl; intro d₁ _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro d₂ _
          rw [← Finset.sum_filter, Finset.mul_sum]
      -- Identify inner `m`-sum with `fiCongCount x (p * Nat.lcm d₁ d₂)`
      have hcong_eq : ∀ d₁ ∈ S_D, ∀ d₂ ∈ S_D,
          (∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => Nat.lcm d₁ d₂ ∣ m),
            (fiOddRep (p * m) : ℝ)) = fiCongCount x (p * Nat.lcm d₁ d₂) := by
        intro d₁ _ d₂ _
        rw [← congSum_fiOddRep_eq_fiCongCount x (p * Nat.lcm d₁ d₂)]
        unfold congSum
        refine Finset.sum_bij (fun m _ => p * m) ?_ ?_ ?_ ?_
        · intro m hm
          rcases Finset.mem_filter.mp hm with ⟨hmI, hLm⟩
          rcases Finset.mem_Icc.mp hmI with ⟨hm1, hmN⟩
          have hpm : p * m ≤ N := by
            have := (Nat.le_div_iff_mul_le hpr.pos).mp hmN
            rwa [mul_comm] at this
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hpr.pos hm1, hpm⟩,
            mul_dvd_mul_left p hLm⟩
        · intro m₁ _ m₂ _ heq
          exact Nat.eq_of_mul_eq_mul_left hpr.pos heq
        · intro n hn
          rcases Finset.mem_filter.mp hn with ⟨hnI, hpLn⟩
          rcases Finset.mem_Icc.mp hnI with ⟨hn1, hnN⟩
          have hpn : p ∣ n := dvd_trans (dvd_mul_right p _) hpLn
          refine ⟨n / p, ?_, Nat.mul_div_cancel' hpn⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hpr.pos, Nat.div_le_div_right hnN⟩, ?_⟩
          have hmul_eq : p * (n / p) = n := Nat.mul_div_cancel' hpn
          rw [← hmul_eq] at hpLn
          exact (mul_dvd_mul_iff_left hpr.ne_zero).mp hpLn
        · intro _ _; rfl
      refine hstep_sq.trans ?_
      rw [hswap_m]
      apply le_of_eq
      apply Finset.sum_congr rfl; intro d₁ hd₁
      apply Finset.sum_congr rfl; intro d₂ hd₂
      rw [hcong_eq d₁ hd₁ d₂ hd₂]
    -- Step 2: Split `fiCongCount x (p * L)` into `fiLocalDensity p * fiLocalDensity L * fiMainScale x` + error
    have hpL_props : ∀ p ∈ P_st, ∀ d₁ ∈ S_D, ∀ d₂ ∈ S_D,
        let L := Nat.lcm d₁ d₂
        (p * L) ∈ Finset.Icc 1 ⌊x ^ ((251 : ℝ) / 500)⌋₊ ∧
        Squarefree (p * L) ∧ Odd (p * L) ∧
        fiLocalDensity (p * L) = fiLocalDensity p * fiLocalDensity L := by
      intro p hp d₁ hd₁ d₂ hd₂
      dsimp only
      rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩
      rcases Finset.mem_Icc.mp hpI with ⟨hpA, hpB⟩
      have hL_S := (lcm_mem_and_fiLocalDensity_eq hd₁ hd₂).1
      rcases mem_selbergSupportFI_iff.mp hL_S with ⟨hL1, hL_le, hL_odd, hL_sqf, _⟩
      have hp_ge16 : 16 ≤ p := le_trans hA_ge16 hpA
      have hp_odd : Odd p := hpr.odd_of_ne_two (by omega)
      have hL_lt_p : Nat.lcm d₁ d₂ < p := lt_of_le_of_lt hL_le (lt_of_lt_of_le hDs2_lt_A hpA)
      have hcop : Nat.Coprime p (Nat.lcm d₁ d₂) :=
        hpr.coprime_iff_not_dvd.mpr (fun hdvd => by
          have := Nat.le_of_dvd (by omega) hdvd; omega)
      have hpL_pos : 1 ≤ p * Nat.lcm d₁ d₂ := Nat.mul_pos hpr.pos hL1
      have hpL_le : p * Nat.lcm d₁ d₂ ≤ ⌊x ^ ((251 : ℝ) / 500)⌋₊ := by
        apply Nat.le_floor
        push_cast
        have hpR : (p : ℝ) ≤ x ^ ((1 : ℝ) / 2) :=
          (by exact_mod_cast hpB : (p : ℝ) ≤ (B : ℝ)).trans hB_le_sqrt
        have hLR : (Nat.lcm d₁ d₂ : ℝ) ≤ x ^ ((1 : ℝ) / 1000) := by
          calc (Nat.lcm d₁ d₂ : ℝ) ≤ ((D_s * D_s : ℕ) : ℝ) := by exact_mod_cast hL_le
            _ = (D_s : ℝ) * (D_s : ℝ) := by push_cast; ring
            _ ≤ x ^ ((1 : ℝ) / 2000) * x ^ ((1 : ℝ) / 2000) :=
                mul_le_mul hDs_le hDs_le (Nat.cast_nonneg _) (by positivity)
            _ = x ^ ((1 : ℝ) / 1000) := by rw [← Real.rpow_add hx_pos]; norm_num
        calc (p : ℝ) * (Nat.lcm d₁ d₂ : ℝ)
            ≤ x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 1000) :=
              mul_le_mul hpR hLR (Nat.cast_nonneg _) (by positivity)
          _ = x ^ ((501 : ℝ) / 1000) := by rw [← Real.rpow_add hx_pos]; norm_num
          _ ≤ x ^ ((251 : ℝ) / 500) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      exact ⟨Finset.mem_Icc.mpr ⟨hpL_pos, hpL_le⟩,
        (Nat.squarefree_mul hcop).mpr ⟨hpr.squarefree, hL_sqf⟩,
        hp_odd.mul hL_odd,
        fiLocalDensity_mul_of_coprime hcop hp_odd hL_odd⟩
    -- Decompose sum over `p ∈ P_st` into Selberg Main Term + Extended Type I Error Term
    have hsplit_main_err :
        (∑ p ∈ P_st, ∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, lam d₁ * lam d₂ * fiCongCount x (p * Nat.lcm d₁ d₂)) ≤
        (∑ p ∈ P_st, fiLocalDensity p) * fiMainScale x * (1 / selbergSumG_FI D_s) +
        ∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, ∑ p ∈ P_st,
          |fiCongCount x (p * Nat.lcm d₁ d₂) -
            fiLocalDensity (p * Nat.lcm d₁ d₂) * fiMainScale x| := by
      let E_fn : ℕ → ℝ := fun d => fiCongCount x d - fiLocalDensity d * fiMainScale x
      have hdecomp :
          (∑ p ∈ P_st, ∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, lam d₁ * lam d₂ * fiCongCount x (p * Nat.lcm d₁ d₂)) =
          ((∑ p ∈ P_st, fiLocalDensity p) * fiMainScale x *
            (∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, lam d₁ * lam d₂ * fiLocalDensity (Nat.lcm d₁ d₂))) +
          (∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, ∑ p ∈ P_st, lam d₁ * lam d₂ * E_fn (p * Nat.lcm d₁ d₂)) := by
        have h1 : ∀ p ∈ P_st,
            (∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, lam d₁ * lam d₂ * fiCongCount x (p * Nat.lcm d₁ d₂)) =
            fiLocalDensity p * fiMainScale x *
              (∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, lam d₁ * lam d₂ * fiLocalDensity (Nat.lcm d₁ d₂)) +
            (∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, lam d₁ * lam d₂ * E_fn (p * Nat.lcm d₁ d₂)) := by
          intro p hp
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro d₁ hd₁
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro d₂ hd₂
          have hdens := (hpL_props p hp d₁ hd₁ d₂ hd₂).2.2.2
          dsimp only [E_fn]
          rw [hdens]; ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
        congr 1
        · simp_rw [← Finset.sum_mul]
        · trans (∑ d₁ ∈ S_D, ∑ p ∈ P_st, ∑ d₂ ∈ S_D, lam d₁ * lam d₂ * E_fn (p * Nat.lcm d₁ d₂))
          · exact Finset.sum_comm
          · apply Finset.sum_congr rfl; intro _ _; exact Finset.sum_comm
      rw [hdecomp, selbergFI_quadratic_form_eq_inv hDs1]
      refine add_le_add le_rfl ?_
      apply Finset.sum_le_sum; intro d₁ hd₁
      apply Finset.sum_le_sum; intro d₂ hd₂
      calc ∑ p ∈ P_st, lam d₁ * lam d₂ * E_fn (p * Nat.lcm d₁ d₂)
          ≤ ∑ p ∈ P_st, |lam d₁ * lam d₂ * E_fn (p * Nat.lcm d₁ d₂)| :=
            Finset.sum_le_sum (fun _ _ => le_abs_self _)
        _ ≤ ∑ p ∈ P_st, |E_fn (p * Nat.lcm d₁ d₂)| := by
            apply Finset.sum_le_sum; intro p _
            rw [abs_mul, abs_mul]
            have h1 : |lam d₁| ≤ 1 := abs_selbergLam_FI_le_one hDs1 hd₁
            have h2 : |lam d₂| ≤ 1 := abs_selbergLam_FI_le_one hDs1 hd₂
            have h12 : |lam d₁| * |lam d₂| ≤ 1 := by
              calc |lam d₁| * |lam d₂| ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            simpa using mul_le_mul_of_nonneg_right h12 (abs_nonneg (E_fn (p * Nat.lcm d₁ d₂)))
    -- Step 3: Bound the Selberg Main Term
    have hmain_term_le :
        (∑ p ∈ P_st, fiLocalDensity p) * fiMainScale x * (1 / selbergSumG_FI D_s) ≤
        (2000000 * C_psi) * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) := by
      -- `∑_{p ∈ P_st} fiLocalDensity p <= 24 * C_psi * δ`
      have hinv_sum : ∑ p ∈ P_st, (1 : ℝ) / (p : ℝ) ≤ 12 * C_psi * δ := by
        have h1 := sum_primes_Icc_inv_le (by omega : 2 ≤ A) hAB (by linarith) hpsi
        have hlogB : Real.log (B : ℝ) ≤ (1 / 2 : ℝ) * Real.log x := by
          have h := Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < A) hAB)) hB_le_sqrt
          rwa [Real.log_rpow hx_pos] at h
        have hlogA : ((1 : ℝ) / 2 - δ) * Real.log x - Real.log 2 ≤ Real.log (A : ℝ) := by
          have h := Real.log_le_log (by positivity) hA_gt_half
          rw [Real.log_div (Real.rpow_pos_of_pos hx_pos _).ne' (by norm_num),
            Real.log_rpow hx_pos] at h
          exact h
        have hlog2_le1 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
        have hlogA_lb : (1 / 4 : ℝ) * Real.log x ≤ Real.log (A : ℝ) := by
          nlinarith [hexp_lb, hlogx_ge200k]
        have hlogA_pos : 0 < Real.log (A : ℝ) := by linarith
        have hnum_ub : 1 + Real.log (B : ℝ) - Real.log (A : ℝ) ≤ 3 * δ * Real.log x := by
          have h2_le : (2 : ℝ) ≤ 2 * δ * Real.log x := by
            have := (div_le_iff₀ hδ_pos).mp hlogx_ge_inv; linarith
          linarith
        calc ∑ p ∈ P_st, (1 : ℝ) / (p : ℝ)
            ≤ C_psi * (1 + Real.log (B : ℝ) - Real.log (A : ℝ)) / Real.log (A : ℝ) := h1
          _ ≤ C_psi * (3 * δ * Real.log x) / ((1 / 4 : ℝ) * Real.log x) := by
              have hmul_num : C_psi * (1 + Real.log (B : ℝ) - Real.log (A : ℝ)) ≤
                  C_psi * (3 * δ * Real.log x) :=
                mul_le_mul_of_nonneg_left hnum_ub (by linarith)
              exact (div_le_div_of_nonneg_right hmul_num hlogA_pos.le).trans
                (div_le_div_of_nonneg_left (by positivity) (by positivity) hlogA_lb)
          _ = 12 * C_psi * δ := by field_simp [hlogx_pos.ne']; ring
      have hdens_sum : ∑ p ∈ P_st, fiLocalDensity p ≤ 24 * C_psi * δ := by
        calc ∑ p ∈ P_st, fiLocalDensity p
            ≤ ∑ p ∈ P_st, 2 * ((1 : ℝ) / (p : ℝ)) := by
              apply Finset.sum_le_sum; intro p hp
              rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩
              have hp_ge16 : 16 ≤ p := le_trans hA_ge16 (Finset.mem_Icc.mp hpI).1
              have hle := fiLocalDensity_odd_prime_le hpr (hpr.odd_of_ne_two (by omega))
              exact hle.trans (le_of_eq (by ring))
          _ = 2 * ∑ p ∈ P_st, (1 : ℝ) / (p : ℝ) := by rw [← Finset.mul_sum]
          _ ≤ 2 * (12 * C_psi * δ) := mul_le_mul_of_nonneg_left hinv_sum (by norm_num)
          _ = 24 * C_psi * δ := by ring
      -- `selbergSumG_FI D_s >= (1 / 64000) * log x`
      have hG_lb : (1 / 64000 : ℝ) * Real.log x ≤ selbergSumG_FI D_s := by
        have hG1 := hG_low D_s hDs_big
        have hDs_gt_half : x ^ ((1 : ℝ) / 2000) / 2 ≤ (D_s : ℝ) := by
          have hlt := Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 2000))
          have h2 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 2000) :=
            le_trans (by have : (0 : ℝ) ≤ (D₀ : ℝ) := Nat.cast_nonneg D₀; linarith) hx2000_ge_D0
          linarith
        have hlogDs : (1 / 4000 : ℝ) * Real.log x ≤ Real.log (D_s : ℝ) := by
          have hl := Real.log_le_log (by positivity) hDs_gt_half
          rw [Real.log_div (Real.rpow_pos_of_pos hx_pos _).ne' (by norm_num),
            Real.log_rpow hx_pos] at hl
          have hlog2_le1 : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
          linarith
        linarith
      have hinvG : 1 / selbergSumG_FI D_s ≤ 64000 / Real.log x :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) hG_lb |> fun h => by
          have heq : (1 : ℝ) / ((1 / 64000 : ℝ) * Real.log x) = 64000 / Real.log x := by
            field_simp [hlogx_pos.ne']
          rwa [heq] at h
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
      have hms_nn : 0 ≤ fiMainScale x := (fiMainScale_pos hx1).le
      have hdens_nn : 0 ≤ ∑ p ∈ P_st, fiLocalDensity p :=
        Finset.sum_nonneg (fun p _ => fiLocalDensity_nonneg p)
      calc (∑ p ∈ P_st, fiLocalDensity p) * fiMainScale x * (1 / selbergSumG_FI D_s)
          ≤ (24 * C_psi * δ) * x ^ ((3 : ℝ) / 4) * (64000 / Real.log x) := by
            have hm1 := mul_le_mul hdens_sum hms_le hms_nn (by positivity)
            exact mul_le_mul hm1 hinvG (div_nonneg zero_le_one (selbergSumG_FI_pos hDs1).le) (by positivity)
        _ = (1536000 * C_psi) * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) := by ring
        _ ≤ (2000000 * C_psi) * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) := by
            have : 0 ≤ C_psi * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) := by positivity
            linarith
    -- Step 4: Bound the Extended Type I Error Term using `hExt`
    have herr_term_le :
        (∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, ∑ p ∈ P_st,
          |fiCongCount x (p * Nat.lcm d₁ d₂) -
            fiLocalDensity (p * Nat.lcm d₁ d₂) * fiMainScale x|) ≤
        10 * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) := by
      have hper_pair : ∀ d₁ ∈ S_D, ∀ d₂ ∈ S_D,
          ∑ p ∈ P_st,
            |fiCongCount x (p * Nat.lcm d₁ d₂) -
              fiLocalDensity (p * Nat.lcm d₁ d₂) * fiMainScale x| ≤
          C_ext * x ^ ((373 : ℝ) / 500) := by
        intro d₁ hd₁ d₂ hd₂
        set L := Nat.lcm d₁ d₂
        have hL_pos : 1 ≤ L := (mem_selbergSupportFI_iff.mp (lcm_mem_and_fiLocalDensity_eq hd₁ hd₂).1).1
        set img := P_st.image (fun p => p * L)
        have hinj : Set.InjOn (fun p : ℕ => p * L) (↑P_st : Set ℕ) :=
          fun p₁ _ p₂ _ h => Nat.eq_of_mul_eq_mul_right hL_pos h
        have himg_cond : ∀ d ∈ img, d ∈ Finset.Icc 1 ⌊x ^ ((251 : ℝ) / 500)⌋₊ ∧ Squarefree d ∧ Odd d := by
          intro d hd
          rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
          rcases hpL_props p hp d₁ hd₁ d₂ hd₂ with ⟨hI, hsqf, hodd, _⟩
          exact ⟨hI, hsqf, hodd⟩
        rw [← Finset.sum_image (f := fun d => |fiCongCount x d - fiLocalDensity d * fiMainScale x|)
          (fun x hx y hy h => hinj hx hy h)]
        exact hExt x hx_ext img himg_cond
      have hcard_SD : (S_D.card : ℝ) ≤ x ^ ((1 : ℝ) / 2000) := by
        have hsub : S_D ⊆ Finset.Icc 1 D_s := fun d hd =>
          Finset.mem_Icc.mpr ⟨(mem_selbergSupportFI_iff.mp hd).1, (mem_selbergSupportFI_iff.mp hd).2.1⟩
        have hc : S_D.card ≤ D_s := by
          have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; omega
        exact (by exact_mod_cast hc : (S_D.card : ℝ) ≤ (D_s : ℝ)).trans hDs_le
      have htot_747 :
          (∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, ∑ p ∈ P_st,
            |fiCongCount x (p * Nat.lcm d₁ d₂) -
              fiLocalDensity (p * Nat.lcm d₁ d₂) * fiMainScale x|) ≤
          C_ext * x ^ ((747 : ℝ) / 1000) := by
        calc (∑ d₁ ∈ S_D, ∑ d₂ ∈ S_D, ∑ p ∈ P_st,
                |fiCongCount x (p * Nat.lcm d₁ d₂) -
                  fiLocalDensity (p * Nat.lcm d₁ d₂) * fiMainScale x|)
            ≤ ∑ _d₁ ∈ S_D, ∑ _d₂ ∈ S_D, (C_ext * x ^ ((373 : ℝ) / 500)) :=
              Finset.sum_le_sum (fun d₁ hd₁ => Finset.sum_le_sum (fun d₂ hd₂ => hper_pair d₁ hd₁ d₂ hd₂))
          _ = (S_D.card : ℝ) * (S_D.card : ℝ) * (C_ext * x ^ ((373 : ℝ) / 500)) := by
              simp only [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ x ^ ((1 : ℝ) / 2000) * x ^ ((1 : ℝ) / 2000) * (C_ext * x ^ ((373 : ℝ) / 500)) := by
              have hm := mul_le_mul hcard_SD hcard_SD (Nat.cast_nonneg _) (by positivity)
              exact mul_le_mul_of_nonneg_right hm (by positivity)
          _ = C_ext * (x ^ ((1 : ℝ) / 2000) * x ^ ((1 : ℝ) / 2000) * x ^ ((373 : ℝ) / 500)) := by ring
          _ = C_ext * x ^ ((747 : ℝ) / 1000) := by
              congr 1; rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
      have hlog_1000 : Real.log x ≤ 1000 * x ^ ((1 : ℝ) / 1000) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 1000))
        rw [Real.log_rpow hx_pos] at h; linarith
      have hx1000_ge : 1000 * C_ext / δ ≤ x ^ ((1 : ℝ) / 1000) := by
        have h1 : Real.exp (Real.log M_req) ≤ x ^ ((1 : ℝ) / 1000) := by
          rw [Real.rpow_def_of_pos hx_pos]
          exact Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_log hM_pos] at h1
        exact hM_ge.trans h1
      have hcoeff : 1000 * C_ext ≤ δ * x ^ ((1 : ℝ) / 1000) := by
        have := (div_le_iff₀ hδ_pos).mp hx1000_ge; linarith
      have h747_dom : C_ext * x ^ ((747 : ℝ) / 1000) ≤ 10 * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) := by
        rw [mul_div_assoc', le_div_iff₀ hlogx_pos]
        have hx_prod : x ^ ((747 : ℝ) / 1000) * x ^ ((1 : ℝ) / 1000) * x ^ ((1 : ℝ) / 1000) ≤
            x ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
          exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        have hnn_term : 0 ≤ δ * x ^ ((3 : ℝ) / 4) := by positivity
        calc C_ext * x ^ ((747 : ℝ) / 1000) * Real.log x
            ≤ C_ext * x ^ ((747 : ℝ) / 1000) * (1000 * x ^ ((1 : ℝ) / 1000)) :=
              mul_le_mul_of_nonneg_left hlog_1000 (by positivity)
          _ = (1000 * C_ext) * (x ^ ((747 : ℝ) / 1000) * x ^ ((1 : ℝ) / 1000)) := by ring
          _ ≤ (δ * x ^ ((1 : ℝ) / 1000)) * (x ^ ((747 : ℝ) / 1000) * x ^ ((1 : ℝ) / 1000)) :=
              mul_le_mul_of_nonneg_right hcoeff (by positivity)
          _ = δ * (x ^ ((747 : ℝ) / 1000) * x ^ ((1 : ℝ) / 1000) * x ^ ((1 : ℝ) / 1000)) := by ring
          _ ≤ δ * x ^ ((3 : ℝ) / 4) := mul_le_mul_of_nonneg_left hx_prod hδ_pos.le
          _ ≤ 10 * δ * x ^ ((3 : ℝ) / 4) := by linarith
      exact htot_747.trans h747_dom
    have hsum_sel := Finset.sum_le_sum hselberg_p
    have htot := hsum_sel.trans (hsplit_main_err.trans (add_le_add hmain_term_le herr_term_le))
    have hrew : (2000000 * C_psi) * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) +
        10 * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) =
        (2000000 * C_psi + 10) * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) := by ring
    rwa [hrew] at htot
  · unfold buchstabTerm
    rw [Nat.add_sub_cancel]
    have hemp : (Finset.Icc A B).filter Nat.Prime = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]
    positivity

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
