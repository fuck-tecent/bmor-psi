import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.FundamentalLemmaFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.PsiMod4Asymptotic
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.SelbergStripBridgeFI


namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

/-!
# Final Assembly Bridge for Friedlander-Iwaniec (1998)

This standalone bridge module imports only the already-compiled core modules
(`FundamentalLemmaFI`, `PsiMod4Asymptotic`, and their transitive dependencies
`AsymptoticSieveCore`, `ComparisonSequence`, `ComparisonSequenceWeighted`,
`JacobiBilinearCancellation`, `MainTermAsymptotic`, `PrimeAndCoprimeReduction`,
`TypeIEstimate`, `BasicSetup`), accepts the extended L1 Type I bound at level
`x ^ (251 / 500)` as an explicit hypothesis matching `TypeIExtendedAssemblyFI`,
and exports the final reductions to the exact frozen Friedlander-Iwaniec target:

1. `frozen_main_of_odd_vonMangoldt_asymptotic` and `frozen_main_of_odd_vonMangoldt_diff`:
   combine `cFI_pos`, `cFI_riemann_bounds`, `frozen_parts_B_and_C_of_odd_vonMangoldt_asymptotic`,
   and `fiCompWeight_vonMangoldt_eps_bound`.
2. `frozen_main_of_prime_sum_diff` and `frozen_main_of_siftedSum_sqrt_diff`:
   remove prime-power contributions (`k >= 2`) and small primes (`p <= sqrt x`) and pass
   from `siftedSum` at `Nat.sqrt ⌊x⌋₊ + 1` to the von Mangoldt difference via discrete
   Abel summation on `log n`.
3. `fiCompWeight_strip_upper` and `fiOddRep_selberg_strip_upper_of_typeI_extended`:
   bound the narrow-strip Buchstab sum on `[⌊x ^ (1 / 2 - δ)⌋₊, Nat.sqrt ⌊x⌋₊ + 1)` by
   `C * δ * (x ^ (3 / 4) / log x)` unconditionally for `fiCompWeight` and from the
   explicit extended Type I hypothesis for `fiOddRep` via Selberg's quadratic form.
4. `frozen_main_of_typeI_extended_and_typeII` (and companion variants):
   combine `fundamental_lemma_fi`, the two narrow-strip upper bounds, and the Type II
   bilinear cancellation hypothesis on `[z₀, ⌊x ^ (1 / 2 - δ)⌋₊)` to deduce the full
   frozen Friedlander-Iwaniec theorem `FrozenMainStatementFI`.
-/

/-! ### Section 1: Exact Frozen Target and Outer Von Mangoldt Reductions -/

/-- Exact frozen target proposition of Friedlander-Iwaniec (1998). -/
def FrozenMainStatementFI : Prop :=
  letI := Classical.propDecidable;
  ∃ c_fi : ℝ, 0 < c_fi ∧
    (∀ M : ℕ, 1 ≤ M →
      (4 / Real.pi) * ((1 / (M : ℝ)) *
        (∑ j ∈ Finset.Icc 1 M,
          Real.sqrt (1 - ((((j : ℝ) / (M : ℝ)) ^ 4))))) ≤ c_fi ∧
      c_fi ≤ (4 / Real.pi) * ((1 / (M : ℝ)) *
        (∑ j ∈ Finset.range M,
          Real.sqrt (1 - ((((j : ℝ) / (M : ℝ)) ^ 4)))))) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ X₀ : ℝ, 4 ≤ X₀ ∧
        ∀ x : ℝ, X₀ ≤ x →
          |(∑ a ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
              ∑ b ∈ (Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x)⌋₊).filter
                (fun b : ℕ => (((a ^ 2 + b ^ 4 : ℕ) : ℝ) ≤ x)),
                ArithmeticFunction.vonMangoldt (a ^ 2 + b ^ 4)) -
           c_fi * (x ^ ((3 : ℝ) / 4))| ≤
            ε * (x ^ ((3 : ℝ) / 4))) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ X₁ : ℝ, 4 ≤ X₁ ∧
        ∀ x : ℝ, X₁ ≤ x →
          |(∑ a ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
              (((Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x)⌋₊).filter
                  (fun b : ℕ =>
                    (((a ^ 2 + b ^ 4 : ℕ) : ℝ) ≤ x) ∧ (a ^ 2 + b ^ 4).Prime)).card : ℝ)) -
           c_fi * (x ^ ((3 : ℝ) / 4)) / Real.log x| ≤
            ε * (x ^ ((3 : ℝ) / 4)) / Real.log x)

/-- Outer reduction: the odd-coprime von Mangoldt asymptotic for `fiOddRep` directly
yields the complete frozen Friedlander-Iwaniec theorem (Parts A, B, and C). -/
theorem frozen_main_of_odd_vonMangoldt_asymptotic
    (hodd : ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 4 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (fiOddRep n : ℝ) * ArithmeticFunction.vonMangoldt n) -
        cFI * (x ^ ((3 : ℝ) / 4))| ≤ ε * (x ^ ((3 : ℝ) / 4))) :
    FrozenMainStatementFI := by
  classical
  have hBC := frozen_parts_B_and_C_of_odd_vonMangoldt_asymptotic hodd
  exact ⟨cFI, cFI_pos, cFI_riemann_bounds, hBC.1, hBC.2⟩

/-- Comparison reduction: since `fiCompWeight_vonMangoldt_eps_bound` is proved unconditionally
in `PsiMod4Asymptotic`, `FrozenMainStatementFI` reduces to `o(x ^ (3 / 4))` cancellation of
`(fiOddRep n - fiCompWeight n) * vonMangoldt n`. -/
theorem frozen_main_of_odd_vonMangoldt_diff
    (hdiff : ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 4 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((fiOddRep n : ℝ) - fiCompWeight n) * ArithmeticFunction.vonMangoldt n| ≤
        ε * (x ^ ((3 : ℝ) / 4))) :
    FrozenMainStatementFI := by
  apply frozen_main_of_odd_vonMangoldt_asymptotic
  intro ε hε
  obtain ⟨X₁, hX₁4, hX₁⟩ := hdiff (ε / 2) (by linarith)
  obtain ⟨X₂, hX₂4, hX₂⟩ := fiCompWeight_vonMangoldt_eps_bound (ε / 2) (by linarith)
  refine ⟨max X₁ X₂, le_trans hX₁4 (le_max_left _ _), fun x hx => ?_⟩
  have h1 := hX₁ x ((le_max_left _ _).trans hx)
  have h2 := hX₂ x ((le_max_right _ _).trans hx)
  have hsplit :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (fiOddRep n : ℝ) * ArithmeticFunction.vonMangoldt n) -
        cFI * (x ^ ((3 : ℝ) / 4)) =
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((fiOddRep n : ℝ) - fiCompWeight n) * ArithmeticFunction.vonMangoldt n) +
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, fiCompWeight n * ArithmeticFunction.vonMangoldt n) -
        cFI * (x ^ ((3 : ℝ) / 4))) := by
    have hsub :
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((fiOddRep n : ℝ) - fiCompWeight n) * ArithmeticFunction.vonMangoldt n) =
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (fiOddRep n : ℝ) * ArithmeticFunction.vonMangoldt n) -
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, fiCompWeight n * ArithmeticFunction.vonMangoldt n) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro n _
      ring
    linarith
  rw [hsplit]
  have htri := abs_add_le
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      ((fiOddRep n : ℝ) - fiCompWeight n) * ArithmeticFunction.vonMangoldt n)
    ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, fiCompWeight n * ArithmeticFunction.vonMangoldt n) -
      cFI * (x ^ ((3 : ℝ) / 4)))
  linarith

/-! ### Section 2: Prime-Power Removal, Small Primes, and Discrete Abel Summation -/

/-- Elementary upper bound `3 * fiIntegral / Real.pi <= 1`. -/
lemma three_mul_fiIntegral_div_pi_le_one : 3 * fiIntegral / Real.pi ≤ 1 := by
  have hI : fiIntegral ≤ 1 := fiIntegral_le_one
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rw [div_le_one (by linarith)]
  linarith

/-- On every prime power `p ^ k` (`k >= 1`), `fiCompWeight (p ^ k) <= 2`. -/
lemma fiCompWeight_prime_pow_le_two {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) :
    fiCompWeight (p ^ k) ≤ 2 := by
  have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  rw [fiCompWeight_of_pos hpk1]
  have hc : 3 * fiIntegral / Real.pi ≤ 1 := three_mul_fiIntegral_div_pi_le_one
  have hmod : (fiModelWeight (p ^ k) : ℝ) ≤ 2 := by
    rw [fiModelWeight_prime_pow hp hk]
    split_ifs <;> norm_num
  have hpow_le : ((p ^ k : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) ≤ 1 := by
    have hpkR : (1 : ℝ) ≤ ((p ^ k : ℕ) : ℝ) := by exact_mod_cast hpk1
    have hpos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by linarith
    rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg hpos.le,
      inv_le_one₀ (Real.rpow_pos_of_pos hpos _)]
    exact Real.one_le_rpow hpkR (by norm_num)
  have hpow_nn : 0 ≤ ((p ^ k : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) := by positivity
  have hmod_nn : 0 ≤ (fiModelWeight (p ^ k) : ℝ) := Nat.cast_nonneg _
  calc (3 * fiIntegral / Real.pi) * (fiModelWeight (p ^ k) : ℝ) *
        ((p ^ k : ℕ) : ℝ) ^ (-(1 : ℝ) / 4)
      ≤ (1 * 2) * 1 := by
        apply mul_le_mul (mul_le_mul hc hmod hmod_nn zero_le_one) hpow_le hpow_nn (by norm_num)
    _ = 2 := by norm_num

lemma fiCompWeight_one_le_two : fiCompWeight 1 ≤ 2 := by
  rw [fiCompWeight_of_pos le_rfl, fiModelWeight_one, Nat.cast_one, Real.one_rpow, mul_one, mul_one]
  exact le_trans three_mul_fiIntegral_div_pi_le_one (by norm_num)

lemma fiOddRep_le_fiRep (n : ℕ) : fiOddRep n ≤ fiRep n := by
  unfold fiOddRep fiRep fiOddRepSet
  exact Finset.card_le_card
    (fun ab hab => (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hab |>.1)

/-- Cardinality of proper prime powers `p ^ k <= N` (`k >= 2`) is at most `sqrt N * (log₂ N + 1)`. -/
private lemma card_nonprime_isPrimePow_le (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n ∧ IsPrimePow n)).card ≤
      Nat.sqrt N * (Nat.log 2 N + 1) := by
  classical
  set S := (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n ∧ IsPrimePow n)
  set T := (Finset.Icc 1 (Nat.sqrt N)) ×ˢ (Finset.range (Nat.log 2 N + 1))
  have hT : T.card = Nat.sqrt N * (Nat.log 2 N + 1) := by
    simp [T, Nat.card_Icc]
  rw [← hT]
  refine Finset.card_le_card_of_injOn (fun n => (n.minFac, Nat.log 2 n)) ?_ ?_
  · intro n hn
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnN⟩, hnotp, hpp⟩
    rcases hpp with ⟨p, k, hp0, hk_pos, hpkeq⟩
    have hp : Nat.Prime p := Nat.prime_iff.mpr hp0
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      rw [pow_one] at hpkeq
      exact hnotp (hpkeq ▸ hp)
    have hne1 : n ≠ 1 := by
      intro h1; subst h1; exact not_isPrimePow_one ⟨p, k, hp0, hk_pos, hpkeq⟩
    have hmf_pr : n.minFac.Prime := Nat.minFac_prime hne1
    have hmf_dvd : n.minFac ∣ p ^ k := hpkeq ▸ Nat.minFac_dvd n
    have hmf_eq : n.minFac = p :=
      (hp.eq_one_or_self_of_dvd _ (hmf_pr.dvd_of_dvd_pow hmf_dvd)).resolve_left hmf_pr.ne_one
    have hp_sq : p * p ≤ N := by
      calc p * p = p ^ 2 := (sq p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        _ = n := hpkeq
        _ ≤ N := hnN
    have hp_sqrt : n.minFac ≤ Nat.sqrt N := by
      rw [hmf_eq]; exact Nat.le_sqrt.mpr hp_sq
    have hlog_le : Nat.log 2 n < Nat.log 2 N + 1 :=
      Nat.lt_succ_of_le (Nat.log_mono_right hnN)
    simp only [Finset.mem_coe, T, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    exact ⟨⟨hmf_eq ▸ hp.one_le, hp_sqrt⟩, hlog_le⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
    have hpair : (n₁.minFac, Nat.log 2 n₁) = (n₂.minFac, Nat.log 2 n₂) := heq
    rcases (Prod.mk.injEq _ _ _ _).mp hpair with ⟨hfst, hsnd⟩
    obtain ⟨p₁, k₁, hp₁0, hk₁_pos, hpk₁⟩ := hn₁.2.2
    obtain ⟨p₂, k₂, hp₂0, hk₂_pos, hpk₂⟩ := hn₂.2.2
    have hp₁ : Nat.Prime p₁ := Nat.prime_iff.mpr hp₁0
    have hp₂ : Nat.Prime p₂ := Nat.prime_iff.mpr hp₂0
    have hne1₁ : n₁ ≠ 1 := by intro h; rw [h] at hn₁; exact not_isPrimePow_one hn₁.2.2
    have hne1₂ : n₂ ≠ 1 := by intro h; rw [h] at hn₂; exact not_isPrimePow_one hn₂.2.2
    have hdvd₁ : n₁.minFac ∣ p₁ ^ k₁ := by rw [hpk₁]; exact Nat.minFac_dvd n₁
    have hdvd₂ : n₂.minFac ∣ p₂ ^ k₂ := by rw [hpk₂]; exact Nat.minFac_dvd n₂
    have hmf₁ : n₁.minFac = p₁ :=
      (hp₁.eq_one_or_self_of_dvd _ ((Nat.minFac_prime hne1₁).dvd_of_dvd_pow hdvd₁)).resolve_left
        (Nat.minFac_prime hne1₁).ne_one
    have hmf₂ : n₂.minFac = p₂ :=
      (hp₂.eq_one_or_self_of_dvd _ ((Nat.minFac_prime hne1₂).dvd_of_dvd_pow hdvd₂)).resolve_left
        (Nat.minFac_prime hne1₂).ne_one
    have hp_eq : p₁ = p₂ := by rw [← hmf₁, hfst, hmf₂]
    subst hp_eq
    have hk_eq : k₁ = k₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : 2 * p₁ ^ k₁ ≤ p₁ ^ k₂ := by
          calc 2 * p₁ ^ k₁ ≤ p₁ * p₁ ^ k₁ := Nat.mul_le_mul_right _ hp₁.two_le
            _ = p₁ ^ (k₁ + 1) := (pow_succ' p₁ k₁).symm
            _ ≤ p₁ ^ k₂ := Nat.pow_le_pow_right hp₁.pos hlt
        have hlog1 : Nat.log 2 (2 * p₁ ^ k₁) = Nat.log 2 (p₁ ^ k₁) + 1 := by
          rw [mul_comm]
          exact Nat.log_mul_base (by norm_num) (pow_ne_zero k₁ hp₁.ne_zero)
        have hlog2 : Nat.log 2 (2 * p₁ ^ k₁) ≤ Nat.log 2 (p₁ ^ k₂) := Nat.log_mono_right hle
        rw [hpk₁] at hlog1
        rw [hpk₁, hpk₂] at hlog2
        omega
      · have hle : 2 * p₁ ^ k₂ ≤ p₁ ^ k₁ := by
          calc 2 * p₁ ^ k₂ ≤ p₁ * p₁ ^ k₂ := Nat.mul_le_mul_right _ hp₁.two_le
            _ = p₁ ^ (k₂ + 1) := (pow_succ' p₁ k₂).symm
            _ ≤ p₁ ^ k₁ := Nat.pow_le_pow_right hp₁.pos hgt
        have hlog1 : Nat.log 2 (2 * p₁ ^ k₂) = Nat.log 2 (p₁ ^ k₂) + 1 := by
          rw [mul_comm]
          exact Nat.log_mul_base (by norm_num) (pow_ne_zero k₂ hp₁.ne_zero)
        have hlog2 : Nat.log 2 (2 * p₁ ^ k₂) ≤ Nat.log 2 (p₁ ^ k₁) := Nat.log_mono_right hle
        rw [hpk₂] at hlog1
        rw [hpk₁, hpk₂] at hlog2
        omega
    rw [← hpk₁, ← hpk₂, hk_eq]

/-- Non-prime von Mangoldt contribution of `fiCompWeight` is `O(sqrt x * (log x) ^ 2)`. -/
lemma sum_fiCompWeight_vonMangoldt_nonprime_le {x : ℝ} (hx : 4 ≤ x) :
    ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n),
      fiCompWeight n * ArithmeticFunction.vonMangoldt n ≤
      2 * x ^ ((1 : ℝ) / 2) * (Real.log x / Real.log 2 + 1) * Real.log x := by
  classical
  set N := ⌊x⌋₊
  have hx_pos : 0 < x := by linarith
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hN_le_x : (N : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hN_pos : 1 ≤ N := Nat.le_floor (by linarith : (1 : ℝ) ≤ x)
  set S := (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n ∧ IsPrimePow n)
  have hfilt :
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
        fiCompWeight n * ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ S, fiCompWeight n * ArithmeticFunction.vonMangoldt n := by
    symm
    apply Finset.sum_subset_zero_on_sdiff
    · intro n hn
      simp only [S, Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, hn.2.1⟩
    · intro n hn
      simp only [Finset.mem_sdiff, S, Finset.mem_filter] at hn
      have hnotpp : ¬ IsPrimePow n := fun hpp => hn.2 ⟨hn.1.1, hn.1.2, hpp⟩
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnotpp, mul_zero]
    · intro _ _; rfl
  rw [hfilt]
  have hterm : ∀ n ∈ S, fiCompWeight n * ArithmeticFunction.vonMangoldt n ≤ 2 * Real.log x := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn.2.2 with ⟨p, k, hp0, hk, hpk⟩
    have hp : Nat.Prime p := Nat.prime_iff.mpr hp0
    have hw : fiCompWeight n ≤ 2 := hpk ▸ fiCompWeight_prime_pow_le_two hp hk
    have hlam : ArithmeticFunction.vonMangoldt n ≤ Real.log x :=
      ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hn.1.1) ((by exact_mod_cast hn.1.2 : (n : ℝ) ≤ (N : ℝ)).trans hN_le_x))
    exact mul_le_mul hw hlam ArithmeticFunction.vonMangoldt_nonneg (by norm_num)
  have hcard : (S.card : ℝ) ≤ x ^ ((1 : ℝ) / 2) * (Real.log x / Real.log 2 + 1) := by
    have hc := card_nonprime_isPrimePow_le N
    have hsqrt : (Nat.sqrt N : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      have hsq : ((Nat.sqrt N : ℝ)) ^ 2 ≤ x :=
        (by exact_mod_cast Nat.sqrt_le' N : ((Nat.sqrt N : ℝ)) ^ 2 ≤ (N : ℝ)).trans hN_le_x
      exact Real.le_sqrt_of_sq_le hsq
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogN : (Nat.log 2 N : ℝ) ≤ Real.log x / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]
      have h2pow : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ x :=
        (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0) :
          ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ (N : ℝ)).trans hN_le_x
      have h := Real.log_le_log (by positivity) h2pow
      rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
    calc (S.card : ℝ) ≤ ((Nat.sqrt N * (Nat.log 2 N + 1) : ℕ) : ℝ) := by exact_mod_cast hc
      _ = (Nat.sqrt N : ℝ) * ((Nat.log 2 N : ℝ) + 1) := by push_cast; ring
      _ ≤ x ^ ((1 : ℝ) / 2) * (Real.log x / Real.log 2 + 1) := by
          apply mul_le_mul hsqrt (by linarith) (by positivity) (by positivity)
  calc ∑ n ∈ S, fiCompWeight n * ArithmeticFunction.vonMangoldt n
      ≤ ∑ _n ∈ S, (2 * Real.log x) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (2 * Real.log x) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (x ^ ((1 : ℝ) / 2) * (Real.log x / Real.log 2 + 1)) * (2 * Real.log x) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * x ^ ((1 : ℝ) / 2) * (Real.log x / Real.log 2 + 1) * Real.log x := by ring

/-- Small-prime (`p <= Nat.sqrt m`) discrepancy between the full prime sum and `siftedSum`
at `Nat.sqrt m + 1` is at most `3 * m ^ (5 / 8) + 2`. -/
private lemma abs_prime_sum_sub_siftedSum_sqrt_le {m : ℕ} (hm : 1 ≤ m) :
    |(∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, ((fiOddRep p : ℝ) - fiCompWeight p)) -
      (siftedSum (fun n => (fiOddRep n : ℝ)) m (Nat.sqrt m + 1) -
        siftedSum fiCompWeight m (Nat.sqrt m + 1))| ≤
      3 * (m : ℝ) ^ ((5 : ℝ) / 8) + 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hs1 := siftedSum_sqrt_succ_eq_prime_sum (fun n => (fiOddRep n : ℝ)) m hm
  have hs2 := siftedSum_sqrt_succ_eq_prime_sum fiCompWeight m hm
  rw [fiOddRep_one, Nat.cast_zero, zero_add] at hs1
  have hpart : ∀ f : ℕ → ℝ,
      ∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, f p =
        (∑ p ∈ (Finset.Icc 1 (Nat.sqrt m)).filter Nat.Prime, f p) +
        (∑ p ∈ (Finset.Icc (Nat.sqrt m + 1) m).filter Nat.Prime, f p) := by
    intro f
    have hsplit : (Finset.Icc 1 m).filter Nat.Prime =
        ((Finset.Icc 1 (Nat.sqrt m)).filter Nat.Prime) ∪
        ((Finset.Icc (Nat.sqrt m + 1) m).filter Nat.Prime) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc]
      have hsq : Nat.sqrt m ≤ m := Nat.sqrt_le_self m
      constructor
      · rintro ⟨⟨hp1, hpm⟩, hpr⟩
        by_cases hle : p ≤ Nat.sqrt m
        · exact Or.inl ⟨⟨hp1, hle⟩, hpr⟩
        · exact Or.inr ⟨⟨by omega, hpm⟩, hpr⟩
      · rintro (⟨⟨hp1, hle⟩, hpr⟩ | ⟨⟨hgt, hpm⟩, hpr⟩)
        · exact ⟨⟨hp1, le_trans hle hsq⟩, hpr⟩
        · exact ⟨⟨by omega, hpm⟩, hpr⟩
    have hdisj : Disjoint ((Finset.Icc 1 (Nat.sqrt m)).filter Nat.Prime)
        ((Finset.Icc (Nat.sqrt m + 1) m).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
      omega
    rw [hsplit, Finset.sum_union hdisj]
  have hrew :
      (∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, ((fiOddRep p : ℝ) - fiCompWeight p)) -
        (siftedSum (fun n => (fiOddRep n : ℝ)) m (Nat.sqrt m + 1) -
          siftedSum fiCompWeight m (Nat.sqrt m + 1)) =
      (∑ p ∈ (Finset.Icc 1 (Nat.sqrt m)).filter Nat.Prime, (fiOddRep p : ℝ)) -
      (∑ p ∈ (Finset.Icc 1 (Nat.sqrt m)).filter Nat.Prime, fiCompWeight p) +
      fiCompWeight 1 := by
    rw [Finset.sum_sub_distrib, hs1, hs2, hpart (fun n => (fiOddRep n : ℝ)), hpart fiCompWeight]
    ring
  rw [hrew]
  set P_sm := (Finset.Icc 1 (Nat.sqrt m)).filter Nat.Prime
  have hcard_sm : (P_sm.card : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 2) := by
    have hsub : P_sm ⊆ Finset.Icc 1 (Nat.sqrt m) := Finset.filter_subset _ _
    have hc : P_sm.card ≤ Nat.sqrt m := by
      have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; omega
    have hsq : ((Nat.sqrt m : ℝ)) ^ 2 ≤ (m : ℝ) := by exact_mod_cast Nat.sqrt_le' m
    rw [← Real.sqrt_eq_rpow]
    exact (by exact_mod_cast hc : (P_sm.card : ℝ) ≤ (Nat.sqrt m : ℝ)).trans
      (Real.le_sqrt_of_sq_le hsq)
  have hodd_sm : ∑ p ∈ P_sm, (fiOddRep p : ℝ) ≤ (m : ℝ) ^ ((5 : ℝ) / 8) := by
    have hpt : ∀ p ∈ P_sm, (fiOddRep p : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 8) := by
      intro p hp
      simp only [P_sm, Finset.mem_filter, Finset.mem_Icc] at hp
      have h1 : fiOddRep p ≤ fiRep p := fiOddRep_le_fiRep p
      have h2 := fiRep_le_fourth_root p
      have hp_le : (p : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow]
        have hsq : ((Nat.sqrt m : ℝ)) ^ 2 ≤ (m : ℝ) := by exact_mod_cast Nat.sqrt_le' m
        exact (by exact_mod_cast hp.1.2 : (p : ℝ) ≤ (Nat.sqrt m : ℝ)).trans
          (Real.le_sqrt_of_sq_le hsq)
      calc (fiOddRep p : ℝ) ≤ (⌊Real.sqrt (Real.sqrt (p : ℝ))⌋₊ : ℝ) := by
            exact_mod_cast (le_trans h1 h2)
        _ ≤ Real.sqrt (Real.sqrt (p : ℝ)) := Nat.floor_le (Real.sqrt_nonneg _)
        _ = (p : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg p)]
            norm_num
        _ ≤ ((m : ℝ) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (Nat.cast_nonneg p) hp_le (by norm_num)
        _ = (m : ℝ) ^ ((1 : ℝ) / 8) := by
            rw [← Real.rpow_mul hm_pos.le]; norm_num
    calc ∑ p ∈ P_sm, (fiOddRep p : ℝ)
        ≤ ∑ _p ∈ P_sm, (m : ℝ) ^ ((1 : ℝ) / 8) := Finset.sum_le_sum hpt
      _ = (P_sm.card : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 8) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ ((1 : ℝ) / 8) :=
          mul_le_mul_of_nonneg_right hcard_sm (by positivity)
      _ = (m : ℝ) ^ ((5 : ℝ) / 8) := by rw [← Real.rpow_add hm_pos]; norm_num
  have hcomp_sm : ∑ p ∈ P_sm, fiCompWeight p ≤ 2 * (m : ℝ) ^ ((5 : ℝ) / 8) := by
    have hpt : ∀ p ∈ P_sm, fiCompWeight p ≤ 2 := by
      intro p hp
      have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
      simpa using fiCompWeight_prime_pow_le_two hpr le_rfl
    have hm12_le : (m : ℝ) ^ ((1 : ℝ) / 2) ≤ (m : ℝ) ^ ((5 : ℝ) / 8) :=
      Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)
    calc ∑ p ∈ P_sm, fiCompWeight p
        ≤ ∑ _p ∈ P_sm, (2 : ℝ) := Finset.sum_le_sum hpt
      _ = (P_sm.card : ℝ) * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) ^ ((1 : ℝ) / 2) * 2 := mul_le_mul_of_nonneg_right hcard_sm (by norm_num)
      _ ≤ 2 * (m : ℝ) ^ ((5 : ℝ) / 8) := by linarith
  have hodd_nn : 0 ≤ ∑ p ∈ P_sm, (fiOddRep p : ℝ) :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hcomp_nn : 0 ≤ ∑ p ∈ P_sm, fiCompWeight p :=
    Finset.sum_nonneg (fun p _ => fiCompWeight_nonneg p)
  have hc1_nn : 0 ≤ fiCompWeight 1 := fiCompWeight_nonneg 1
  have hc1_le : fiCompWeight 1 ≤ 2 := fiCompWeight_one_le_two
  rw [abs_le]
  constructor <;> linarith

/-- Prime-count difference reduction: if `|∑_{p <= x} (fiOddRep p - fiCompWeight p)| = o(x^(3/4) / log x)`,
then `FrozenMainStatementFI` holds unconditionally via discrete Abel summation on `log n`. -/
theorem frozen_main_of_prime_sum_diff
    (hprime : ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      |∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, ((fiOddRep p : ℝ) - fiCompWeight p)| ≤
        ε * (x ^ ((3 : ℝ) / 4) / Real.log x)) :
    FrozenMainStatementFI := by
  apply frozen_main_of_odd_vonMangoldt_diff
  intro ε hε
  set η : ℝ := ε / 16
  have hη : 0 < η := by positivity
  obtain ⟨X_p, hXp16, hXp⟩ := hprime η hη
  obtain ⟨X_pp, hXpp4, hXpp⟩ := prime_power_error_little_o (ε / 8) (by positivity)
  set N₀ : ℕ := max 16 (⌈X_p⌉₊ + 1)
  let A : ℕ → ℝ := fun m =>
    ∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, ((fiOddRep p : ℝ) - fiCompWeight p)
  set M₀ : ℝ := ∑ m ∈ Finset.Icc 1 N₀, |A m|
  have hM₀_nn : 0 ≤ M₀ := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  set B_cut : ℝ := max (max ((N₀ : ℝ) + 2) X_pp) (((M₀ + 1) / η) ^ ((4 : ℝ) / 3) + 4)
  refine ⟨B_cut, ?_, fun x hx => ?_⟩
  · have : (16 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (le_max_left 16 (⌈X_p⌉₊ + 1))
    have : (N₀ : ℝ) + 2 ≤ B_cut := (le_max_left _ _).trans (le_max_left _ _)
    linarith
  have hx_N0 : (N₀ : ℝ) + 2 ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx_pp : X_pp ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hx_M0 : ((M₀ + 1) / η) ^ ((4 : ℝ) / 3) + 4 ≤ x := (le_max_right _ _).trans hx
  have hN0_ge16 : (16 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (le_max_left 16 (⌈X_p⌉₊ + 1))
  have hx4 : 4 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  set N : ℕ := ⌊x⌋₊
  have hN_ge_N0 : N₀ + 1 ≤ N := by
    have : ((N₀ + 1 : ℕ) : ℝ) ≤ x := by push_cast; linarith
    exact Nat.le_floor this
  have hN1 : 1 ≤ N := by omega
  have hN_le_x : (N : ℝ) ≤ x := Nat.floor_le hx_pos.le
  -- Step 1: Split full von Mangoldt difference into prime sum + two non-prime sums
  have hsplit :
      (∑ n ∈ Finset.Icc 1 N,
        ((fiOddRep n : ℝ) - fiCompWeight n) * ArithmeticFunction.vonMangoldt n) =
      (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        ((fiOddRep p : ℝ) - fiCompWeight p) * Real.log (p : ℝ)) +
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
        (fiOddRep n : ℝ) * ArithmeticFunction.vonMangoldt n) -
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
        fiCompWeight n * ArithmeticFunction.vonMangoldt n) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime
      (fun n => ((fiOddRep n : ℝ) - fiCompWeight n) * ArithmeticFunction.vonMangoldt n)).symm
    rw [h1]
    have hp_eq :
        ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          ((fiOddRep p : ℝ) - fiCompWeight p) * ArithmeticFunction.vonMangoldt p =
        ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          ((fiOddRep p : ℝ) - fiCompWeight p) * Real.log (p : ℝ) := by
      apply Finset.sum_congr rfl; intro p hp
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
    have hnp_eq :
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
          ((fiOddRep n : ℝ) - fiCompWeight n) * ArithmeticFunction.vonMangoldt n =
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
          (fiOddRep n : ℝ) * ArithmeticFunction.vonMangoldt n) -
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
          fiCompWeight n * ArithmeticFunction.vonMangoldt n) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro n _; ring
    rw [hp_eq, hnp_eq]; ring
  -- Step 2: Bound both non-prime sums by `(ε / 4) * x ^ (3 / 4)` each
  have hpp_val := hXpp x hx_pp
  have hnp_odd :
      |∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
        (fiOddRep n : ℝ) * ArithmeticFunction.vonMangoldt n| ≤ (ε / 8) * x ^ ((3 : ℝ) / 4) := by
    have hnn : 0 ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
        (fiOddRep n : ℝ) * ArithmeticFunction.vonMangoldt n :=
      Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg)
    rw [abs_of_nonneg hnn]
    have hle_rep :
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
          (fiOddRep n : ℝ) * ArithmeticFunction.vonMangoldt n ≤
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
          (fiRep n : ℝ) * ArithmeticFunction.vonMangoldt n := by
      apply Finset.sum_le_sum; intro n _
      have hcard : fiOddRep n ≤ fiRep n := fiOddRep_le_fiRep n
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) ArithmeticFunction.vonMangoldt_nonneg
    have hrep := sum_fiRep_vonMangoldt_nonprime_le hx4
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  have hnp_comp :
      |∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
        fiCompWeight n * ArithmeticFunction.vonMangoldt n| ≤ (ε / 4) * x ^ ((3 : ℝ) / 4) := by
    have hnn : 0 ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
        fiCompWeight n * ArithmeticFunction.vonMangoldt n :=
      Finset.sum_nonneg (fun n _ => mul_nonneg (fiCompWeight_nonneg n) ArithmeticFunction.vonMangoldt_nonneg)
    rw [abs_of_nonneg hnn]
    have hc_le := sum_fiCompWeight_vonMangoldt_nonprime_le hx4
    have hx12_le : x ^ ((1 : ℝ) / 2) ≤ x ^ ((7 : ℝ) / 12) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hlog_nn : 0 ≤ (Real.log x / Real.log 2 + 1) * Real.log x := by
      have : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      positivity
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hdom :
        2 * x ^ ((1 : ℝ) / 2) * (Real.log x / Real.log 2 + 1) * Real.log x ≤
        2 * (Real.log 2 + (3 * x ^ ((1 : ℝ) / 2) +
          x ^ ((7 : ℝ) / 12) * (Real.log x / Real.log 2 + 1)) * Real.log x) := by
      have h1 : x ^ ((1 : ℝ) / 2) * ((Real.log x / Real.log 2 + 1) * Real.log x) ≤
          x ^ ((7 : ℝ) / 12) * ((Real.log x / Real.log 2 + 1) * Real.log x) :=
        mul_le_mul_of_nonneg_right hx12_le hlog_nn
      have h2 : 0 ≤ x ^ ((1 : ℝ) / 2) * Real.log x := by
        have : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
        positivity
      nlinarith
    linarith [hc_le, hdom, hpp_val]
  -- Step 3: Bound the prime log-weighted sum by `6 * η * x ^ (3 / 4)` via discrete Abel summation
  have hA_large : ∀ m : ℕ, N₀ < m → |A m| ≤ η * ((m : ℝ) ^ ((3 : ℝ) / 4) / Real.log (m : ℝ)) := by
    intro m hm
    have hm_ge : X_p ≤ (m : ℝ) := by
      have h1 : X_p ≤ (⌈X_p⌉₊ : ℝ) := Nat.le_ceil X_p
      have h2 : ⌈X_p⌉₊ + 1 ≤ N₀ := le_max_right 16 (⌈X_p⌉₊ + 1)
      have h3 : (⌈X_p⌉₊ : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : ⌈X_p⌉₊ < m)
      linarith
    have h := hXp (m : ℝ) hm_ge
    rwa [Nat.floor_natCast] at h
  let a_seq : ℕ → ℝ := fun n => if Nat.Prime n then (fiOddRep n : ℝ) - fiCompWeight n else 0
  let f_seq : ℕ → ℝ := fun n => Real.log (n : ℝ)
  have hA_eq : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, a_seq k = A m := by
    intro m
    dsimp only [A, a_seq]
    rw [Finset.sum_filter]
  have hprime_abel :
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        ((fiOddRep p : ℝ) - fiCompWeight p) * Real.log (p : ℝ) =
      A N * Real.log (N : ℝ) +
        ∑ n ∈ Finset.Icc 1 (N - 1), A n * (Real.log (n : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)) := by
    have lhs_eq :
        ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          ((fiOddRep p : ℝ) - fiCompWeight p) * Real.log (p : ℝ) =
        ∑ n ∈ Finset.Icc 1 N, a_seq n * f_seq n := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro n _
      dsimp only [a_seq, f_seq]
      split_ifs <;> ring
    rw [lhs_eq, sum_Icc_mul_eq_abel hN1 a_seq f_seq, hA_eq N]
    congr 1
    apply Finset.sum_congr rfl; intro n _
    rw [hA_eq n]
  have hlog_diff_bounds : ∀ n : ℕ, 1 ≤ n →
      0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ∧
        Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
    refine ⟨?_, ?_⟩
    · have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      linarith [Real.log_le_log hn_pos hle]
    · have h := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
      rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at h
      have hdiv : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
        push_cast; field_simp [hn_pos.ne']; ring
      linarith
  have hlog3_ge1 : ∀ n : ℕ, 3 ≤ n → (1 : ℝ) ≤ Real.log (n : ℝ) := by
    intro n hn
    have he3 : Real.exp 1 ≤ (n : ℝ) := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h := Real.log_le_log (Real.exp_pos 1) he3
    rwa [Real.log_exp] at h
  have hbd_N : |A N * Real.log (N : ℝ)| ≤ η * x ^ ((3 : ℝ) / 4) := by
    have hAN := hA_large N (by omega)
    have hlogN_pos : 0 < Real.log (N : ℝ) := by
      have : (1 : ℝ) ≤ Real.log (N : ℝ) := hlog3_ge1 N (by have : 16 ≤ N₀ := le_max_left _ _; omega)
      linarith
    rw [abs_mul, abs_of_pos hlogN_pos]
    calc |A N| * Real.log (N : ℝ)
        ≤ (η * ((N : ℝ) ^ ((3 : ℝ) / 4) / Real.log (N : ℝ))) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_right hAN hlogN_pos.le
      _ = η * (N : ℝ) ^ ((3 : ℝ) / 4) := by field_simp [hlogN_pos.ne']
      _ ≤ η * x ^ ((3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le_x (by norm_num)) hη.le
  have hbd_sum :
      |∑ n ∈ Finset.Icc 1 (N - 1), A n * (Real.log (n : ℝ) - Real.log ((n + 1 : ℕ) : ℝ))| ≤
        M₀ + 4 * η * x ^ ((3 : ℝ) / 4) := by
    have hN1_pos : 1 ≤ N - 1 := by have : 16 ≤ N₀ := le_max_left _ _; omega
    have hpt : ∀ n ∈ Finset.Icc 1 (N - 1),
        |A n * (Real.log (n : ℝ) - Real.log ((n + 1 : ℕ) : ℝ))| ≤
          (if n ≤ N₀ then |A n| else 0) + η * (n : ℝ) ^ (-(1 : ℝ) / 4) := by
      intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨hn1, _⟩
      rcases hlog_diff_bounds n hn1 with ⟨hdiff_nn, hdiff_ub⟩
      have habs_diff : |Real.log (n : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)| =
          Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
      rw [abs_mul, habs_diff]
      by_cases hle : n ≤ N₀
      · simp only [hle, ↓reduceIte]
        have h1n : 1 / (n : ℝ) ≤ 1 := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          exact div_le_one_of_le₀ this (by positivity)
        have h1 : |A n| * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤ |A n| * 1 :=
          mul_le_mul_of_nonneg_left (hdiff_ub.trans h1n) (abs_nonneg _)
        have h2 : 0 ≤ η * (n : ℝ) ^ (-(1 : ℝ) / 4) := by positivity
        linarith
      · simp only [hle, ↓reduceIte, zero_add]
        have hAn := hA_large n (by omega)
        have hn3 : 3 ≤ n := by have : 16 ≤ N₀ := le_max_left _ _; omega
        have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := hlog3_ge1 n hn3
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hAn' : |A n| ≤ η * (n : ℝ) ^ ((3 : ℝ) / 4) := by
          have hdiv_le : (n : ℝ) ^ ((3 : ℝ) / 4) / Real.log (n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one hlog_ge1
          rw [div_one] at hdiv_le
          exact hAn.trans (mul_le_mul_of_nonneg_left hdiv_le hη.le)
        have hpow_eq : (n : ℝ) ^ ((3 : ℝ) / 4) * (1 / (n : ℝ)) = (n : ℝ) ^ (-(1 : ℝ) / 4) := by
          rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
          norm_num
        calc |A n| * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))
            ≤ (η * (n : ℝ) ^ ((3 : ℝ) / 4)) * (1 / (n : ℝ)) :=
              mul_le_mul hAn' hdiff_ub hdiff_nn (by positivity)
          _ = η * ((n : ℝ) ^ ((3 : ℝ) / 4) * (1 / (n : ℝ))) := by ring
          _ = η * (n : ℝ) ^ (-(1 : ℝ) / 4) := by rw [hpow_eq]
    have hpref : ∑ n ∈ Finset.Icc 1 (N - 1), (if n ≤ N₀ then |A n| else 0) ≤ M₀ := by
      rw [← Finset.sum_filter]
      have hsub : (Finset.Icc 1 (N - 1)).filter (fun n => n ≤ N₀) ⊆ Finset.Icc 1 N₀ := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        exact ⟨hn.1.1, hn.2⟩
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
    have htail_rpow : ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) ^ (-(1 : ℝ) / 4) ≤ 4 * x ^ ((3 : ℝ) / 4) := by
      have hb := (abs_le.mp (abs_sum_rpow_neg_quarter_sub_le (N - 1) hN1_pos)).2
      have hle : ((N - 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) ≤ x ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _)
          ((by exact_mod_cast Nat.sub_le N 1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ)).trans hN_le_x)
          (by norm_num)
      have hx34_ge1 : (1 : ℝ) ≤ x ^ ((3 : ℝ) / 4) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      linarith
    calc |∑ n ∈ Finset.Icc 1 (N - 1), A n * (Real.log (n : ℝ) - Real.log ((n + 1 : ℕ) : ℝ))|
        ≤ ∑ n ∈ Finset.Icc 1 (N - 1), |A n * (Real.log (n : ℝ) - Real.log ((n + 1 : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 (N - 1), ((if n ≤ N₀ then |A n| else 0) + η * (n : ℝ) ^ (-(1 : ℝ) / 4)) :=
          Finset.sum_le_sum hpt
      _ = (∑ n ∈ Finset.Icc 1 (N - 1), (if n ≤ N₀ then |A n| else 0)) +
          η * (∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) ^ (-(1 : ℝ) / 4)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ M₀ + η * (4 * x ^ ((3 : ℝ) / 4)) := add_le_add hpref (mul_le_mul_of_nonneg_left htail_rpow hη.le)
      _ = M₀ + 4 * η * x ^ ((3 : ℝ) / 4) := by ring
  have hM0_le : M₀ ≤ η * x ^ ((3 : ℝ) / 4) := by
    have hge : ((M₀ + 1) / η) ^ ((4 : ℝ) / 3) ≤ x := by linarith
    have hpow := Real.rpow_le_rpow (by positivity) hge (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [← Real.rpow_mul (by positivity)] at hpow
    norm_num at hpow
    have := (div_le_iff₀ hη).mp hpow
    linarith
  have hprime_bound :
      |∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        ((fiOddRep p : ℝ) - fiCompWeight p) * Real.log (p : ℝ)| ≤ 6 * η * x ^ ((3 : ℝ) / 4) := by
    rw [hprime_abel]
    have htri := abs_add_le (A N * Real.log (N : ℝ))
      (∑ n ∈ Finset.Icc 1 (N - 1), A n * (Real.log (n : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)))
    linarith
  rw [hsplit]
  have htri1 := abs_sub
    ((∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        ((fiOddRep p : ℝ) - fiCompWeight p) * Real.log (p : ℝ)) +
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
        (fiOddRep n : ℝ) * ArithmeticFunction.vonMangoldt n))
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
      fiCompWeight n * ArithmeticFunction.vonMangoldt n)
  have htri2 := abs_add_le
    (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
      ((fiOddRep p : ℝ) - fiCompWeight p) * Real.log (p : ℝ))
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
      (fiOddRep n : ℝ) * ArithmeticFunction.vonMangoldt n)
  dsimp only [η] at hprime_bound
  have hx34_nn : 0 ≤ x ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hx_pos.le _
  nlinarith

/-- Sifted-sum difference reduction at `Nat.sqrt ⌊x⌋₊ + 1`:
if `|siftedSum fiOddRep ⌊x⌋₊ (√⌊x⌋₊ + 1) - siftedSum fiCompWeight ⌊x⌋₊ (√⌊x⌋₊ + 1)| = o(x^(3/4) / log x)`,
then `FrozenMainStatementFI` holds unconditionally. -/
theorem frozen_main_of_siftedSum_sqrt_diff
    (hsift : ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      |siftedSum (fun n => (fiOddRep n : ℝ)) ⌊x⌋₊ (Nat.sqrt ⌊x⌋₊ + 1) -
       siftedSum fiCompWeight ⌊x⌋₊ (Nat.sqrt ⌊x⌋₊ + 1)| ≤
        ε * (x ^ ((3 : ℝ) / 4) / Real.log x)) :
    FrozenMainStatementFI := by
  apply frozen_main_of_prime_sum_diff
  intro ε hε
  obtain ⟨X₁, hX₁16, hX₁⟩ := hsift (ε / 2) (by positivity)
  -- Need `(3 * x^(5/8) + 2) * log x <= (ε / 2) * x^(3/4)`
  set X_sm : ℝ := max X₁ ((800 / ε) ^ 16 + 16)
  refine ⟨X_sm, le_trans hX₁16 (le_max_left _ _), fun x hx => ?_⟩
  have hx1 : X₁ ≤ x := (le_max_left _ _).trans hx
  have hx_sm : (800 / ε) ^ 16 + 16 ≤ x := (le_max_right _ _).trans hx
  have hx16 : 16 ≤ x := le_trans hX₁16 hx1
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  set m : ℕ := ⌊x⌋₊
  have hm1 : 1 ≤ m := Nat.le_floor (by linarith : (1 : ℝ) ≤ x)
  have hm_le_x : (m : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have h1 := hX₁ x hx1
  have h2 := abs_prime_sum_sub_siftedSum_sqrt_le hm1
  -- Show `3 * m^(5/8) + 2 <= (ε / 2) * (x^(3/4) / log x)`
  have hsm_bound : 3 * (m : ℝ) ^ ((5 : ℝ) / 8) + 2 ≤ (ε / 2) * (x ^ ((3 : ℝ) / 4) / Real.log x) := by
    have hm58 : (m : ℝ) ^ ((5 : ℝ) / 8) ≤ x ^ ((5 : ℝ) / 8) :=
      Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le_x (by norm_num)
    have h2_le : (2 : ℝ) ≤ 2 * x ^ ((5 : ℝ) / 8) := by
      have : (1 : ℝ) ≤ x ^ ((5 : ℝ) / 8) := Real.one_le_rpow (by linarith) (by norm_num)
      linarith
    have hlog_le : Real.log x ≤ 16 * x ^ ((1 : ℝ) / 16) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 16))
      rw [Real.log_rpow hx_pos] at h
      linarith
    have hx116_ge : 800 / ε ≤ x ^ ((1 : ℝ) / 16) := by
      have hge : (800 / ε) ^ (16 : ℕ) ≤ x := by linarith
      have hpow := Real.rpow_le_rpow (by positivity) hge (by norm_num : (0 : ℝ) ≤ 1 / 16)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow
      norm_num at hpow
      exact hpow
    have hcoeff : 160 ≤ ε * x ^ ((1 : ℝ) / 16) := by
      have := (div_le_iff₀ hε).mp hx116_ge
      linarith
    rw [mul_div_assoc', le_div_iff₀ hlogx_pos]
    have hx_prod : x ^ ((5 : ℝ) / 8) * x ^ ((1 : ℝ) / 16) * x ^ ((1 : ℝ) / 16) = x ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
    calc (3 * (m : ℝ) ^ ((5 : ℝ) / 8) + 2) * Real.log x
        ≤ (5 * x ^ ((5 : ℝ) / 8)) * (16 * x ^ ((1 : ℝ) / 16)) := by
          apply mul_le_mul (by linarith) hlog_le hlogx_pos.le (by positivity)
      _ = (1 / 2 : ℝ) * 160 * (x ^ ((5 : ℝ) / 8) * x ^ ((1 : ℝ) / 16)) := by ring
      _ ≤ (1 / 2 : ℝ) * (ε * x ^ ((1 : ℝ) / 16)) * (x ^ ((5 : ℝ) / 8) * x ^ ((1 : ℝ) / 16)) := by
          have : 0 ≤ x ^ ((5 : ℝ) / 8) * x ^ ((1 : ℝ) / 16) := by positivity
          nlinarith
      _ = (ε / 2) * (x ^ ((5 : ℝ) / 8) * x ^ ((1 : ℝ) / 16) * x ^ ((1 : ℝ) / 16)) := by ring
      _ = (ε / 2) * x ^ ((3 : ℝ) / 4) := by rw [hx_prod]
  have htri :
      |∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, ((fiOddRep p : ℝ) - fiCompWeight p)| ≤
      |(∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, ((fiOddRep p : ℝ) - fiCompWeight p)) -
        (siftedSum (fun n => (fiOddRep n : ℝ)) m (Nat.sqrt m + 1) -
          siftedSum fiCompWeight m (Nat.sqrt m + 1))| +
      |siftedSum (fun n => (fiOddRep n : ℝ)) m (Nat.sqrt m + 1) -
        siftedSum fiCompWeight m (Nat.sqrt m + 1)| := by
    set U := ∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, ((fiOddRep p : ℝ) - fiCompWeight p)
    set V := siftedSum (fun n => (fiOddRep n : ℝ)) m (Nat.sqrt m + 1) -
      siftedSum fiCompWeight m (Nat.sqrt m + 1)
    have hid : U = (U - V) + V := by ring
    conv_lhs => rw [hid]
    exact abs_add_le (U - V) V
  linarith

/-! ### Section 3: Unconditional Narrow-Strip Upper Bound for `fiCompWeight` -/

/-- If `1 <= m < p ^ 2` and `isRough p m`, then `m = 1` or `m` is a prime `>= p`. -/
private lemma isRough_lt_sq_iff {p m : ℕ} (_hp2 : 2 ≤ p) (hm1 : 1 ≤ m) (hmp : m < p ^ 2) :
    isRough p m ↔ m = 1 ∨ (m.Prime ∧ p ≤ m) := by
  constructor
  · intro h
    by_cases h1 : m = 1
    · exact Or.inl h1
    · right
      set q := m.minFac
      have hq_pr : q.Prime := Nat.minFac_prime h1
      have hq_dvd : q ∣ m := Nat.minFac_dvd m
      have hp_le_q : p ≤ q := by
        by_contra hlt
        exact h q (lt_of_not_ge hlt) hq_pr hq_dvd
      have hm_pr : m.Prime := by
        by_contra hnotp
        have hsq : q ^ 2 ≤ m := by
          have := Nat.minFac_sq_le_self (by omega : 0 < m) hnotp
          simpa [q, sq] using this
        have hp_sq : p ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hp_le_q 2
        omega
      have hqm : q = m := hm_pr.minFac_eq
      exact ⟨hm_pr, hqm ▸ hp_le_q⟩
  · rintro (rfl | ⟨hm_pr, hp_le⟩)
    · exact isRough_one p
    · intro q hq_lt hq_pr hqd
      have hqm : q = m := (hm_pr.eq_one_or_self_of_dvd q hqd).resolve_left hq_pr.ne_one
      omega

/-- Unconditional narrow-strip Buchstab upper bound for `fiCompWeight`:
there exists an absolute constant `C_comp > 0` such that for every `0 < δ <= 1 / 12`,
for all sufficiently large `x`,
`buchstabTerm fiCompWeight ⌊x⌋₊ ⌊x ^ (1 / 2 - δ)⌋₊ (Nat.sqrt ⌊x⌋₊ + 1) <= C_comp * δ * (x ^ (3 / 4) / log x)`. -/
theorem fiCompWeight_strip_upper :
    ∃ C_comp : ℝ, 0 < C_comp ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 12 →
        ∃ X_c : ℝ, 16 ≤ X_c ∧
          ∀ x : ℝ, X_c ≤ x →
            buchstabTerm fiCompWeight ⌊x⌋₊ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ (Nat.sqrt ⌊x⌋₊ + 1) ≤
              C_comp * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) := by
  obtain ⟨C_psi, hCpsi1, hpsi⟩ := exists_psi_linear_upper
  refine ⟨1000 * C_psi ^ 2 + 10, by positivity, fun δ hδ_pos hδ_le => ?_⟩
  set X_c : ℝ := max (Real.exp (max 100 (4 / δ))) ((100 / δ) ^ 16 + 4096)
  refine ⟨X_c, ?_, fun x hx => ?_⟩
  · have : (4096 : ℝ) ≤ (100 / δ) ^ 16 + 4096 := by
      have : (0 : ℝ) ≤ (100 / δ) ^ 16 := by positivity
      linarith
    have : (4096 : ℝ) ≤ X_c := this.trans (le_max_right _ _)
    linarith
  have hx_exp : Real.exp (max 100 (4 / δ)) ≤ x := (le_max_left _ _).trans hx
  have hx_pow : (100 / δ) ^ 16 + 4096 ≤ x := (le_max_right _ _).trans hx
  have hx4096 : (4096 : ℝ) ≤ x := by
    have : (0 : ℝ) ≤ (100 / δ) ^ 16 := by positivity
    linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : max 100 (4 / δ) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos _) hx_exp
    rwa [Real.log_exp] at h
  have hlogx_ge100 : (100 : ℝ) ≤ Real.log x := (le_max_left _ _).trans hlogx_ge
  have hlogx_ge_inv : 4 / δ ≤ Real.log x := (le_max_right _ _).trans hlogx_ge
  have hlogx_pos : 0 < Real.log x := by linarith
  set N : ℕ := ⌊x⌋₊
  set A : ℕ := ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊
  set B : ℕ := Nat.sqrt N
  have hN_le_x : (N : ℝ) ≤ x := Nat.floor_le hx_pos.le
  -- Lower bound on `x ^ (1 / 2 - δ) >= x ^ (5 / 12)`
  have hexp_lb : (5 : ℝ) / 12 ≤ (1 : ℝ) / 2 - δ := by linarith
  have hx512_ge16 : (16 : ℝ) ≤ x ^ ((5 : ℝ) / 12) := by
    have h4096 : (4096 : ℝ) ^ ((5 : ℝ) / 12) ≤ x ^ ((5 : ℝ) / 12) :=
      Real.rpow_le_rpow (by norm_num) hx4096 (by norm_num)
    have h16 : (16 : ℝ) ≤ (4096 : ℝ) ^ ((5 : ℝ) / 12) := by
      have : (4096 : ℝ) = (2 : ℝ) ^ (12 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact h16.trans h4096
  have hxA_ge16 : (16 : ℝ) ≤ x ^ ((1 : ℝ) / 2 - δ) :=
    hx512_ge16.trans (Real.rpow_le_rpow_of_exponent_le hx1 hexp_lb)
  have hA_ge16 : 16 ≤ A := Nat.le_floor hxA_ge16
  have hA_gt_half : x ^ ((1 : ℝ) / 2 - δ) / 2 ≤ (A : ℝ) := by
    have hlt := Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 2 - δ))
    linarith
  have hB_le_sqrt : (B : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    have hsq : ((B : ℝ)) ^ 2 ≤ x :=
      (by exact_mod_cast Nat.sqrt_le' N : ((B : ℝ)) ^ 2 ≤ (N : ℝ)).trans hN_le_x
    exact Real.le_sqrt_of_sq_le hsq
  by_cases hAB : A ≤ B
  · -- Nonempty strip `[A, B]`
    unfold buchstabTerm
    rw [Nat.add_sub_cancel]
    set P_st := (Finset.Icc A B).filter Nat.Prime
    -- Step 1: Bound each `siftedCongSum fiCompWeight N p p` for `p ∈ P_st`
    have hper_p : ∀ p ∈ P_st,
        siftedCongSum fiCompWeight N p p ≤
          2 + (64 * C_psi) * (x ^ ((3 : ℝ) / 4) / Real.log x) * ((1 : ℝ) / (p : ℝ)) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩
      rcases Finset.mem_Icc.mp hpI with ⟨hpA, hpB⟩
      have hp_ge16 : 16 ≤ p := le_trans hA_ge16 hpA
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      -- Verify `N / p < p ^ 2` since `p ^ 3 >= A ^ 3 >= (x^(5/12) / 2)^3 = x^(5/4) / 8 > x >= N`
      have hNp_lt_sq : N / p < p ^ 2 := by
        have hA_512 : x ^ ((5 : ℝ) / 12) / 2 ≤ (p : ℝ) := by
          have h1 : x ^ ((5 : ℝ) / 12) ≤ x ^ ((1 : ℝ) / 2 - δ) :=
            Real.rpow_le_rpow_of_exponent_le hx1 hexp_lb
          have h2 : (A : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpA
          linarith
        have hx14_gt8 : (8 : ℝ) < x ^ ((1 : ℝ) / 4) := by
          have h1 : (8 : ℝ) = (4096 : ℝ) ^ ((1 : ℝ) / 4) := by
            have : (4096 : ℝ) = (8 : ℝ) ^ (4 : ℕ) := by norm_num
            rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          have h2 : (4096 : ℝ) < x := by
            have : (0 : ℝ) < (100 / δ) ^ 16 := by positivity
            linarith
          rw [h1]
          exact Real.rpow_lt_rpow (by norm_num) h2 (by norm_num)
        have hp3_gt_x : x < (p : ℝ) ^ 3 := by
          have hcube : (x ^ ((5 : ℝ) / 12) / 2) ^ 3 ≤ (p : ℝ) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hA_512 3
          have hpow54 : (x ^ ((5 : ℝ) / 12) / 2) ^ 3 = x ^ ((5 : ℝ) / 4) / 8 := by
            rw [div_pow, ← Real.rpow_natCast (x ^ ((5 : ℝ) / 12)) 3, ← Real.rpow_mul hx_pos.le]
            norm_num
          have hx54_eq : x ^ ((5 : ℝ) / 4) = x * x ^ ((1 : ℝ) / 4) := by
            conv_rhs => arg 1; rw [← Real.rpow_one x]
            rw [← Real.rpow_add hx_pos]; norm_num
          rw [hpow54, hx54_eq] at hcube
          nlinarith
        have hNp_le : ((N / p : ℕ) : ℝ) * (p : ℝ) ≤ x := by
          have hnat : (N / p) * p ≤ N := Nat.div_mul_le_self N p
          exact (by exact_mod_cast hnat : ((N / p : ℕ) : ℝ) * (p : ℝ) ≤ (N : ℝ)).trans hN_le_x
        have hltR : ((N / p : ℕ) : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by
          push_cast
          by_contra hge
          have hge' : (p : ℝ) ^ 2 ≤ ((N / p : ℕ) : ℝ) := lt_or_ge ((N / p : ℕ) : ℝ) ((p : ℝ) ^ 2) |>.resolve_left hge
          have : (p : ℝ) ^ 3 ≤ ((N / p : ℕ) : ℝ) * (p : ℝ) := by
            calc (p : ℝ) ^ 3 = (p : ℝ) ^ 2 * (p : ℝ) := by ring
              _ ≤ ((N / p : ℕ) : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_right hge' hp_pos.le
          linarith
        exact_mod_cast hltR
      -- Therefore every `m ∈ (Icc 1 (N / p)).filter (isRough p)` is `1` or a prime `q >= p`
      unfold siftedCongSum
      set M_p := N / p
      have hsub_rough : (Finset.Icc 1 M_p).filter (fun m => isRough p m) ⊆
          insert 1 ((Finset.Icc p M_p).filter Nat.Prime) := by
        intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hmI, hrough⟩
        rcases Finset.mem_Icc.mp hmI with ⟨hm1, hmM⟩
        have hlt_sq : m < p ^ 2 := lt_of_le_of_lt hmM hNp_lt_sq
        rcases (isRough_lt_sq_iff (by omega) hm1 hlt_sq).mp hrough with rfl | ⟨hm_pr, hpm⟩
        · exact Finset.mem_insert_self 1 _
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpm, hmM⟩, hm_pr⟩)
      have hnot1 : (1 : ℕ) ∉ (Finset.Icc p M_p).filter Nat.Prime := by
        simp only [Finset.mem_filter, not_and]; intro _; exact Nat.not_prime_one
      have hstep_split :
          ∑ m ∈ (Finset.Icc 1 M_p).filter (fun m => isRough p m), fiCompWeight (p * m) ≤
          fiCompWeight p + ∑ q ∈ (Finset.Icc p M_p).filter Nat.Prime, fiCompWeight (p * q) := by
        calc ∑ m ∈ (Finset.Icc 1 M_p).filter (fun m => isRough p m), fiCompWeight (p * m)
            ≤ ∑ m ∈ insert 1 ((Finset.Icc p M_p).filter Nat.Prime), fiCompWeight (p * m) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_rough (fun m _ _ => fiCompWeight_nonneg _)
          _ = fiCompWeight p + ∑ q ∈ (Finset.Icc p M_p).filter Nat.Prime, fiCompWeight (p * q) := by
              rw [Finset.sum_insert hnot1, mul_one]
      have hwp_le2 : fiCompWeight p ≤ 2 := by
        simpa using fiCompWeight_prime_pow_le_two hpr le_rfl
      -- Bound the prime-q sum
      by_cases hMp_ge1 : 1 ≤ M_p
      · -- Pointwise `fiCompWeight (p * q) <= 4 * p^(-1/4) * q^(-1/4)`
        have hpq_le : ∀ q ∈ (Finset.Icc p M_p).filter Nat.Prime,
            fiCompWeight (p * q) ≤ 4 * (p : ℝ) ^ (-(1 : ℝ) / 4) * (q : ℝ) ^ (-(1 : ℝ) / 4) := by
          intro q hq
          have hq_pr : Nat.Prime q := (Finset.mem_filter.mp hq).2
          have hpq_pos : 1 ≤ p * q := Nat.mul_pos hpr.pos hq_pr.pos
          rw [fiCompWeight_of_pos hpq_pos]
          have hmw_le4 : (fiModelWeight (p * q) : ℝ) ≤ 4 := by
            unfold fiModelWeight
            have hpq_ne0 : p * q ≠ 0 := by omega
            split_ifs with h0 hcond
            · norm_num
            · have hpf_sub : (p * q).primeFactors ⊆ {p, q} := by
                rw [Nat.primeFactors_mul hpr.ne_zero hq_pr.ne_zero, hpr.primeFactors, hq_pr.primeFactors]
                intro r hr; exact hr
              have hcard_le2 : (p * q).primeFactors.card ≤ 2 :=
                (Finset.card_le_card hpf_sub).trans (Finset.card_le_two)
              have hpow_le4 : 2 ^ (p * q).primeFactors.card ≤ 4 :=
                (Nat.pow_le_pow_right (by norm_num) hcard_le2)
              exact_mod_cast hpow_le4
            · norm_num
          have hc_le1 : 3 * fiIntegral / Real.pi ≤ 1 := three_mul_fiIntegral_div_pi_le_one
          have hmul_rpow : ((p * q : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) =
              (p : ℝ) ^ (-(1 : ℝ) / 4) * (q : ℝ) ^ (-(1 : ℝ) / 4) := by
            rw [Nat.cast_mul, Real.mul_rpow hp_pos.le (Nat.cast_nonneg q)]
          rw [hmul_rpow]
          have h1 : (3 * fiIntegral / Real.pi) * (fiModelWeight (p * q) : ℝ) ≤ 1 * 4 :=
            mul_le_mul hc_le1 hmw_le4 (Nat.cast_nonneg _) zero_le_one
          have h2 : 0 ≤ (p : ℝ) ^ (-(1 : ℝ) / 4) * (q : ℝ) ^ (-(1 : ℝ) / 4) := by positivity
          nlinarith
        -- `log p >= (1 / 4) * log x`
        have hlogp_ge : (1 / 4 : ℝ) * Real.log x ≤ Real.log (p : ℝ) := by
          have hp_ge_half : x ^ ((5 : ℝ) / 12) / 2 ≤ (p : ℝ) := by
            have h1 : x ^ ((5 : ℝ) / 12) ≤ x ^ ((1 : ℝ) / 2 - δ) :=
              Real.rpow_le_rpow_of_exponent_le hx1 hexp_lb
            have h2 : (A : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpA
            linarith
          have hl := Real.log_le_log (by positivity) hp_ge_half
          rw [Real.log_div (Real.rpow_pos_of_pos hx_pos _).ne' (by norm_num),
            Real.log_rpow hx_pos] at hl
          have hlog2_le1 : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
          linarith
        -- Bound `∑_{q ∈ [p, M_p] prime} q^(-1/4) <= (4 / log x) * ∑_{n=1}^{M_p} Λ(n) * n^(-1/4)`
        have hq_sum :
            ∑ q ∈ (Finset.Icc p M_p).filter Nat.Prime, (q : ℝ) ^ (-(1 : ℝ) / 4) ≤
            (4 / Real.log x) * ∑ n ∈ Finset.Icc 1 M_p,
              ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ) / 4) := by
          have hsub : (Finset.Icc p M_p).filter Nat.Prime ⊆ Finset.Icc 1 M_p := by
            intro q hq
            rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1 with ⟨hqp, hqM⟩
            exact Finset.mem_Icc.mpr ⟨by omega, hqM⟩
          rw [Finset.mul_sum]
          calc ∑ q ∈ (Finset.Icc p M_p).filter Nat.Prime, (q : ℝ) ^ (-(1 : ℝ) / 4)
              ≤ ∑ q ∈ (Finset.Icc p M_p).filter Nat.Prime,
                  (4 / Real.log x) * (ArithmeticFunction.vonMangoldt q * (q : ℝ) ^ (-(1 : ℝ) / 4)) := by
                apply Finset.sum_le_sum; intro q hq
                rcases Finset.mem_filter.mp hq with ⟨hqI, hq_pr⟩
                have hqp : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hqI).1
                have hlogq : (1 / 4 : ℝ) * Real.log x ≤ Real.log (q : ℝ) :=
                  hlogp_ge.trans (Real.log_le_log hp_pos hqp)
                have h1_le : (1 : ℝ) ≤ (4 / Real.log x) * Real.log (q : ℝ) := by
                  rw [div_mul_eq_mul_div, one_le_div hlogx_pos]; linarith
                rw [ArithmeticFunction.vonMangoldt_apply_prime hq_pr, ← mul_assoc]
                simpa using mul_le_mul_of_nonneg_right h1_le (Real.rpow_nonneg (Nat.cast_nonneg q) _)
            _ ≤ ∑ n ∈ Finset.Icc 1 M_p,
                  (4 / Real.log x) * (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ) / 4)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by
                  have := ArithmeticFunction.vonMangoldt_nonneg (n := n); positivity)
        -- Apply `sum_mul_le_of_partial_sum_linear` to `n^(-1/4)` on `[1, M_p]`
        have habel_Mp :
            ∑ n ∈ Finset.Icc 1 M_p, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ) / 4) ≤
            C_psi * (4 * (x / (p : ℝ)) ^ ((3 : ℝ) / 4)) := by
          have hanti_rpow : ∀ n ∈ Finset.Icc 1 (M_p - 1),
              ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) ≤ (n : ℝ) ^ (-(1 : ℝ) / 4) := by
            intro n hn
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
            have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
            rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring,
              Real.rpow_neg hn1_pos.le, Real.rpow_neg hn_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _)
              (Real.rpow_le_rpow hn_pos.le (by exact_mod_cast Nat.le_succ n) (by norm_num))
          have h1 := sum_mul_le_of_partial_sum_linear
            (f := fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 4)) hMp_ge1
            (fun n hn => hpsi n (Finset.mem_Icc.mp hn).1)
            (Real.rpow_nonneg (Nat.cast_nonneg M_p) _) hanti_rpow
          have h2 : ∑ n ∈ Finset.Icc 1 M_p, (n : ℝ) ^ (-(1 : ℝ) / 4) ≤ 4 * (M_p : ℝ) ^ ((3 : ℝ) / 4) := by
            have hb := (abs_le.mp (abs_sum_rpow_neg_quarter_sub_le M_p hMp_ge1)).2
            have hge1 : (1 : ℝ) ≤ (M_p : ℝ) ^ ((3 : ℝ) / 4) :=
              Real.one_le_rpow (by exact_mod_cast hMp_ge1) (by norm_num)
            linarith
          have hMp_le_div : (M_p : ℝ) ≤ x / (p : ℝ) := by
            rw [le_div_iff₀ hp_pos]
            have hnat : M_p * p ≤ N := Nat.div_mul_le_self N p
            exact (by exact_mod_cast hnat : (M_p : ℝ) * (p : ℝ) ≤ (N : ℝ)).trans hN_le_x
          have h3 : (M_p : ℝ) ^ ((3 : ℝ) / 4) ≤ (x / (p : ℝ)) ^ ((3 : ℝ) / 4) :=
            Real.rpow_le_rpow (Nat.cast_nonneg M_p) hMp_le_div (by norm_num)
          exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (by linarith)) (by linarith))
        have hp_rpow_cancel :
            (p : ℝ) ^ (-(1 : ℝ) / 4) * (x / (p : ℝ)) ^ ((3 : ℝ) / 4) =
            x ^ ((3 : ℝ) / 4) * ((1 : ℝ) / (p : ℝ)) := by
          rw [Real.div_rpow hx_pos.le hp_pos.le]
          have hp_comb : (p : ℝ) ^ (-(1 : ℝ) / 4) / (p : ℝ) ^ ((3 : ℝ) / 4) = (1 : ℝ) / (p : ℝ) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hp_pos.le, ← Real.rpow_add hp_pos]
            norm_num
            exact Real.rpow_neg_one (p : ℝ)
          calc (p : ℝ) ^ (-(1 : ℝ) / 4) * (x ^ ((3 : ℝ) / 4) / (p : ℝ) ^ ((3 : ℝ) / 4))
              = x ^ ((3 : ℝ) / 4) * ((p : ℝ) ^ (-(1 : ℝ) / 4) / (p : ℝ) ^ ((3 : ℝ) / 4)) := by ring
            _ = x ^ ((3 : ℝ) / 4) * ((1 : ℝ) / (p : ℝ)) := by rw [hp_comb]
        have hq_tot :
            ∑ q ∈ (Finset.Icc p M_p).filter Nat.Prime, fiCompWeight (p * q) ≤
            (64 * C_psi) * (x ^ ((3 : ℝ) / 4) / Real.log x) * ((1 : ℝ) / (p : ℝ)) := by
          calc ∑ q ∈ (Finset.Icc p M_p).filter Nat.Prime, fiCompWeight (p * q)
              ≤ ∑ q ∈ (Finset.Icc p M_p).filter Nat.Prime,
                  4 * (p : ℝ) ^ (-(1 : ℝ) / 4) * (q : ℝ) ^ (-(1 : ℝ) / 4) :=
                Finset.sum_le_sum hpq_le
            _ = 4 * (p : ℝ) ^ (-(1 : ℝ) / 4) *
                  ∑ q ∈ (Finset.Icc p M_p).filter Nat.Prime, (q : ℝ) ^ (-(1 : ℝ) / 4) := by
                rw [Finset.mul_sum]
            _ ≤ 4 * (p : ℝ) ^ (-(1 : ℝ) / 4) *
                  ((4 / Real.log x) * (C_psi * (4 * (x / (p : ℝ)) ^ ((3 : ℝ) / 4)))) := by
                apply mul_le_mul_of_nonneg_left
                · exact hq_sum.trans (mul_le_mul_of_nonneg_left habel_Mp (by positivity))
                · positivity
            _ = (64 * C_psi / Real.log x) *
                  ((p : ℝ) ^ (-(1 : ℝ) / 4) * (x / (p : ℝ)) ^ ((3 : ℝ) / 4)) := by ring
            _ = (64 * C_psi) * (x ^ ((3 : ℝ) / 4) / Real.log x) * ((1 : ℝ) / (p : ℝ)) := by
                rw [hp_rpow_cancel]; ring
        linarith
      · -- `M_p = 0`, so `Icc p M_p` is empty
        have hemp : (Finset.Icc p M_p).filter Nat.Prime = ∅ := by
          ext q; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
          omega
        rw [hemp, Finset.sum_empty, add_zero] at hstep_split
        have hnn : 0 ≤ (64 * C_psi) * (x ^ ((3 : ℝ) / 4) / Real.log x) * ((1 : ℝ) / (p : ℝ)) := by
          positivity
        linarith
    -- Step 2: Sum `hper_p` over `p ∈ P_st`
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
        nlinarith [hexp_lb, hlogx_ge100]
      have hlogA_pos : 0 < Real.log (A : ℝ) := by linarith
      have hnum_ub : 1 + Real.log (B : ℝ) - Real.log (A : ℝ) ≤ 3 * δ * Real.log x := by
        have h2_le : (2 : ℝ) ≤ 2 * δ * Real.log x := by
          have := (div_le_iff₀ hδ_pos).mp hlogx_ge_inv
          linarith
        linarith
      have hnum_nn : 0 ≤ 1 + Real.log (B : ℝ) - Real.log (A : ℝ) := by
        have : Real.log (A : ℝ) ≤ Real.log (B : ℝ) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < A)) (by exact_mod_cast hAB)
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
    have hcard_Pst : 2 * (P_st.card : ℝ) ≤ 10 * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) := by
      have hsub : P_st ⊆ Finset.Icc 1 B := by
        intro p hp
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1 with ⟨hpA, hpB⟩
        exact Finset.mem_Icc.mpr ⟨by omega, hpB⟩
      have hc : (P_st.card : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
        have hnat : P_st.card ≤ B := by
          have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; omega
        exact (by exact_mod_cast hnat : (P_st.card : ℝ) ≤ (B : ℝ)).trans hB_le_sqrt
      have hlog_le : Real.log x ≤ 16 * x ^ ((1 : ℝ) / 16) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 16))
        rw [Real.log_rpow hx_pos] at h; linarith
      have hx116_ge : 100 / δ ≤ x ^ ((1 : ℝ) / 16) := by
        have hge : (100 / δ) ^ (16 : ℕ) ≤ x := by linarith
        have hpow := Real.rpow_le_rpow (by positivity) hge (by norm_num : (0 : ℝ) ≤ 1 / 16)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow
        norm_num at hpow; exact hpow
      have hcoeff : 32 ≤ 10 * δ * x ^ ((1 : ℝ) / 16) := by
        have := (div_le_iff₀ hδ_pos).mp hx116_ge; linarith
      rw [mul_div_assoc', le_div_iff₀ hlogx_pos]
      have hx_prod : x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 16) * x ^ ((1 : ℝ) / 16) ≤ x ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      calc 2 * (P_st.card : ℝ) * Real.log x
          ≤ (2 * x ^ ((1 : ℝ) / 2)) * (16 * x ^ ((1 : ℝ) / 16)) :=
            mul_le_mul (by linarith) hlog_le hlogx_pos.le (by positivity)
        _ = 32 * (x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 16)) := by ring
        _ ≤ (10 * δ * x ^ ((1 : ℝ) / 16)) * (x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 16)) :=
            mul_le_mul_of_nonneg_right hcoeff (by positivity)
        _ = 10 * δ * (x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 16) * x ^ ((1 : ℝ) / 16)) := by ring
        _ ≤ 10 * δ * x ^ ((3 : ℝ) / 4) := mul_le_mul_of_nonneg_left hx_prod (by positivity)
    calc ∑ p ∈ P_st, siftedCongSum fiCompWeight N p p
        ≤ ∑ p ∈ P_st, (2 + (64 * C_psi) * (x ^ ((3 : ℝ) / 4) / Real.log x) * ((1 : ℝ) / (p : ℝ))) :=
          Finset.sum_le_sum hper_p
      _ = 2 * (P_st.card : ℝ) +
          ((64 * C_psi) * (x ^ ((3 : ℝ) / 4) / Real.log x)) * (∑ p ∈ P_st, (1 : ℝ) / (p : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
      _ ≤ 10 * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) +
          ((64 * C_psi) * (x ^ ((3 : ℝ) / 4) / Real.log x)) * (12 * C_psi * δ) := by
          refine add_le_add hcard_Pst ?_
          exact mul_le_mul_of_nonneg_left hinv_sum (by positivity)
      _ = (768 * C_psi ^ 2 + 10) * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) := by ring
      _ ≤ (1000 * C_psi ^ 2 + 10) * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) := by
          have : 0 ≤ C_psi ^ 2 := sq_nonneg C_psi
          have : 0 ≤ δ * (x ^ ((3 : ℝ) / 4) / Real.log x) := by positivity
          nlinarith
  · -- Empty strip (`B < A`)
    unfold buchstabTerm
    rw [Nat.add_sub_cancel]
    have hemp : (Finset.Icc A B).filter Nat.Prime = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]
    positivity

/-! ### Section 5: Master Final Reduction Theorems to `FrozenMainStatementFI` -/

/-- General Buchstab-strip assembly theorem: given any narrow-strip upper bound for `fiOddRep`
on `[⌊x ^ (1 / 2 - δ)⌋₊, Nat.sqrt ⌊x⌋₊ + 1)` and the Type II bilinear cancellation bound on
`[z₀, ⌊x ^ (1 / 2 - δ)⌋₊)`, combines `fundamental_lemma_fi` and `fiCompWeight_strip_upper`
with `frozen_main_of_siftedSum_sqrt_diff` to prove `FrozenMainStatementFI`. -/
theorem frozen_main_of_strip_and_typeII
    (hStripOdd : ∃ C_odd : ℝ, 0 < C_odd ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 12 →
        ∃ X_o : ℝ, 16 ≤ X_o ∧
          ∀ x : ℝ, X_o ≤ x →
            buchstabTerm (fun n => (fiOddRep n : ℝ)) ⌊x⌋₊
              ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ (Nat.sqrt ⌊x⌋₊ + 1) ≤
              C_odd * δ * (x ^ ((3 : ℝ) / 4) / Real.log x))
    (hTypeII : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 12 →
      ∀ ε : ℝ, 0 < ε →
        ∃ X_II : ℝ, 16 ≤ X_II ∧
          ∀ x : ℝ, X_II ≤ x →
            ∀ z₀ : ℕ, 16 ≤ z₀ → (Real.log x) ^ 20 ≤ (z₀ : ℝ) → (z₀ : ℝ) ≤ x ^ ((1 : ℝ) / 100) →
              |buchstabTerm (fun n => (fiOddRep n : ℝ) - fiCompWeight n)
                ⌊x⌋₊ z₀ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊| ≤
                ε * (x ^ ((3 : ℝ) / 4) / Real.log x)) :
    FrozenMainStatementFI := by
  obtain ⟨X_fl, hXfl16, hFL⟩ := fundamental_lemma_fi
  obtain ⟨C_odd, hCodd_pos, hOdd⟩ := hStripOdd
  obtain ⟨C_comp, hCcomp_pos, hComp⟩ := fiCompWeight_strip_upper
  apply frozen_main_of_siftedSum_sqrt_diff
  intro ε hε
  set δ : ℝ := min (1 / 12 : ℝ) (ε / (4 * (C_odd + C_comp + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ_le : δ ≤ 1 / 12 := min_le_left _ _
  obtain ⟨X_o, hXo16, hXo⟩ := hOdd δ hδ_pos hδ_le
  obtain ⟨X_c, hXc16, hXc⟩ := hComp δ hδ_pos hδ_le
  obtain ⟨X_II, hXII16, hXII⟩ := hTypeII δ hδ_pos hδ_le (ε / 2) (by positivity)
  set X_all : ℝ := max (max (max X_fl X_o) (max X_c X_II))
    (Real.exp (max 100 ((4 / ε) + 4)) + 4096)
  refine ⟨X_all, le_trans hXfl16 (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)),
    fun x hx => ?_⟩
  have hx_fl : X_fl ≤ x := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hx
  have hx_o : X_o ≤ x := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hx
  have hx_c : X_c ≤ x := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hx
  have hx_II : X_II ≤ x := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hx
  have hx_exp : Real.exp (max 100 ((4 / ε) + 4)) ≤ x := by
    have := (le_max_right _ _).trans hx; linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith [le_trans hXfl16 hx_fl]
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : max 100 ((4 / ε) + 4) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos _) hx_exp
    rwa [Real.log_exp] at h
  have hlogx_ge100 : (100 : ℝ) ≤ Real.log x := (le_max_left _ _).trans hlogx_ge
  have hlogx_ge_eps : (4 / ε) + 4 ≤ Real.log x := (le_max_right _ _).trans hlogx_ge
  have hlogx_pos : 0 < Real.log x := by linarith
  obtain ⟨z₀, hz16, hz_log, hz_ub, hfl_bound⟩ := hFL x hx_fl
  set N : ℕ := ⌊x⌋₊
  set u : ℕ := ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊
  set Z : ℕ := Nat.sqrt N + 1
  let Δ : ℕ → ℝ := fun n => (fiOddRep n : ℝ) - fiCompWeight n
  -- Ordering `2 <= z₀ <= u <= Z`
  have hz2 : 2 ≤ z₀ := by omega
  have hz_le_u : z₀ ≤ u := by
    have h1 : x ^ ((1 : ℝ) / 100) ≤ x ^ ((1 : ℝ) / 2 - δ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    exact Nat.le_floor (hz_ub.trans h1)
  have hu_le_Z : u ≤ Z := by
    have huR : (u : ℝ) ≤ x ^ ((1 : ℝ) / 2) :=
      (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
    have hZR : x ^ ((1 : ℝ) / 2) < ((Z : ℕ) : ℝ) + 1 := by
      have hsq : x < ((Nat.sqrt N + 1 : ℕ) : ℝ) ^ 2 + 1 := by
        have h1 : N < (Nat.sqrt N + 1) ^ 2 := Nat.lt_succ_sqrt' N
        have h2 : (N : ℝ) + 1 ≤ ((Nat.sqrt N + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast h1
        have h3 := Nat.lt_floor_add_one x
        linarith
      rw [← Real.sqrt_eq_rpow]
      have hZ_nn : (0 : ℝ) ≤ (Z : ℝ) := Nat.cast_nonneg Z
      have hsq2 : x < ((Z : ℝ) + 1) ^ 2 := by
        dsimp only [Z] at hZ_nn ⊢; nlinarith
      exact (Real.sqrt_lt' (by positivity)).mpr hsq2
    have hu_lt : (u : ℝ) < (Z : ℝ) + 1 := lt_of_le_of_lt huR hZR
    have : u < Z + 1 := by exact_mod_cast hu_lt
    omega
  -- Apply 1-step Buchstab twice: `siftedSum Δ N z₀ = siftedSum Δ N Z + buchstabTerm Δ N z₀ u + buchstabTerm Δ N u Z`
  have hb1 := buchstab_identity Δ N z₀ u hz2 hz_le_u
  have hb2 := buchstab_identity Δ N u Z (le_trans hz2 hz_le_u) hu_le_Z
  rw [siftedSum_sub] at hb1 hb2
  rw [siftedSum_sub] at hb1 hb2
  have hrel :
      (siftedSum (fun n => (fiOddRep n : ℝ)) N Z - siftedSum fiCompWeight N Z) =
      (siftedSum (fun n => (fiOddRep n : ℝ)) N z₀ - siftedSum fiCompWeight N z₀) -
      buchstabTerm Δ N z₀ u - buchstabTerm Δ N u Z := by
    linarith
  -- Bound the 3 pieces: FL (`<= ε / 4`), Type II (`<= ε / 2`), Strip (`<= ε / 4`)
  have hpiece_fl :
      |siftedSum (fun n => (fiOddRep n : ℝ)) N z₀ - siftedSum fiCompWeight N z₀| ≤
      (ε / 4) * (x ^ ((3 : ℝ) / 4) / Real.log x) := by
    have hlog3 : 4 / ε ≤ (Real.log x) ^ 3 := by
      have h1 : 4 / ε ≤ Real.log x := by linarith
      have hsq : (1 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith
      have hsplit : (Real.log x) ^ 3 = Real.log x * (Real.log x) ^ 2 := by ring
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 4) hε]
    have hden : (4 / ε) * Real.log x ≤ (Real.log x) ^ 4 := by
      have hsplit : (Real.log x) ^ 4 = (Real.log x) ^ 3 * Real.log x := by ring
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hlog3 hlogx_pos.le
    calc |siftedSum (fun n => (fiOddRep n : ℝ)) N z₀ - siftedSum fiCompWeight N z₀|
        ≤ x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 4 := hfl_bound
      _ ≤ x ^ ((3 : ℝ) / 4) / ((4 / ε) * Real.log x) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hx_pos.le _) (by positivity) hden
      _ = (ε / 4) * (x ^ ((3 : ℝ) / 4) / Real.log x) := by
          field_simp [hε.ne', hlogx_pos.ne']
  have hpiece_II :
      |buchstabTerm Δ N z₀ u| ≤ (ε / 2) * (x ^ ((3 : ℝ) / 4) / Real.log x) :=
    hXII x hx_II z₀ hz16 hz_log hz_ub
  have hpiece_strip :
      |buchstabTerm Δ N u Z| ≤ (ε / 4) * (x ^ ((3 : ℝ) / 4) / Real.log x) := by
    have hsub_bt : buchstabTerm Δ N u Z =
        buchstabTerm (fun n => (fiOddRep n : ℝ)) N u Z - buchstabTerm fiCompWeight N u Z :=
      buchstabTerm_sub (fun n => (fiOddRep n : ℝ)) fiCompWeight N u Z
    have hbt_odd_nn : 0 ≤ buchstabTerm (fun n => (fiOddRep n : ℝ)) N u Z :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
    have hbt_comp_nn : 0 ≤ buchstabTerm fiCompWeight N u Z :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => fiCompWeight_nonneg _))
    have habs_bt : |buchstabTerm Δ N u Z| ≤
        buchstabTerm (fun n => (fiOddRep n : ℝ)) N u Z + buchstabTerm fiCompWeight N u Z := by
      rw [hsub_bt, abs_le]; constructor <;> linarith
    have ho := hXo x hx_o
    have hc := hXc x hx_c
    have hδ_ub : (C_odd + C_comp) * δ ≤ ε / 4 := by
      have h1 : δ ≤ ε / (4 * (C_odd + C_comp + 1)) := min_le_right _ _
      have hden_pos : 0 < 4 * (C_odd + C_comp + 1) := by positivity
      have h2 := (le_div_iff₀' hden_pos).mp h1
      nlinarith [hCodd_pos, hCcomp_pos, hδ_pos]
    calc |buchstabTerm Δ N u Z|
        ≤ C_odd * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) +
          C_comp * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) :=
          habs_bt.trans (add_le_add ho hc)
      _ = ((C_odd + C_comp) * δ) * (x ^ ((3 : ℝ) / 4) / Real.log x) := by ring
      _ ≤ (ε / 4) * (x ^ ((3 : ℝ) / 4) / Real.log x) :=
          mul_le_mul_of_nonneg_right hδ_ub (by positivity)
  rw [hrel]
  set F1 := siftedSum (fun n => (fiOddRep n : ℝ)) N z₀ - siftedSum fiCompWeight N z₀
  set F2 := buchstabTerm Δ N z₀ u
  set F3 := buchstabTerm Δ N u Z
  have htri1 := abs_sub (F1 - F2) F3
  have htri2 := abs_sub F1 F2
  linarith

/-- **Primary Final Reduction Theorem**:
accepting the extended L1 Type I bound `hTypeIExt : TypeIExtendedBoundFI` (matching
`TypeIExtendedAssemblyFI.fiCongCount_typeI_extended`) and the Type II bilinear cancellation
bound on `[z₀, ⌊x ^ (1 / 2 - δ)⌋₊)` as explicit hypotheses, directly yields the complete
frozen Friedlander-Iwaniec (1998) main theorem `FrozenMainStatementFI`. -/
theorem frozen_main_of_typeI_extended_and_typeII
    (hTypeIExt : TypeIExtendedBoundFI)
    (hTypeII : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 12 →
      ∀ ε : ℝ, 0 < ε →
        ∃ X_II : ℝ, 16 ≤ X_II ∧
          ∀ x : ℝ, X_II ≤ x →
            ∀ z₀ : ℕ, 16 ≤ z₀ → (Real.log x) ^ 20 ≤ (z₀ : ℝ) → (z₀ : ℝ) ≤ x ^ ((1 : ℝ) / 100) →
              |buchstabTerm (fun n => (fiOddRep n : ℝ) - fiCompWeight n)
                ⌊x⌋₊ z₀ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊| ≤
                ε * (x ^ ((3 : ℝ) / 4) / Real.log x)) :
    FrozenMainStatementFI :=
  frozen_main_of_strip_and_typeII
    (fiOddRep_selberg_strip_upper_of_typeI_extended hTypeIExt)
    hTypeII

set_option maxHeartbeats 800000 in
/-- Two-step Buchstab variant using `fundamental_lemma_fi_cong` on `[z₀, ⌊x ^ (1 / 4)⌋₊)`:
automatically discharges the 1-prime fundamental-lemma term `∑_{z₀ <= p < ⌊x^(1/4)⌋₊} siftedCongSum Δ ⌊x⌋₊ p z₀`,
reducing `FrozenMainStatementFI` (given `hTypeIExt : TypeIExtendedBoundFI`) to:
1. the 2-prime bilinear sum `z₀ <= q < p < ⌊x ^ (1 / 4)⌋₊`, and
2. the large-prime Type II Buchstab sum on `[⌊x ^ (1 / 4)⌋₊, ⌊x ^ (1 / 2 - δ)⌋₊)`. -/
theorem frozen_main_of_typeI_extended_and_two_step_typeII
    (hTypeIExt : TypeIExtendedBoundFI)
    (hTwoStepII : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 12 →
      ∀ ε : ℝ, 0 < ε →
        ∃ X_II : ℝ, 16 ≤ X_II ∧
          ∀ x : ℝ, X_II ≤ x →
            ∀ z₀ : ℕ, 16 ≤ z₀ → (Real.log x) ^ 20 ≤ (z₀ : ℝ) → (z₀ : ℝ) ≤ x ^ ((1 : ℝ) / 100) →
              |∑ p ∈ (Finset.Icc z₀ (⌊x ^ ((1 : ℝ) / 4)⌋₊ - 1)).filter Nat.Prime,
                ∑ q ∈ (Finset.Icc z₀ (p - 1)).filter Nat.Prime,
                  siftedCongSum (fun n => (fiOddRep n : ℝ) - fiCompWeight n) ⌊x⌋₊ (p * q) q| +
              |buchstabTerm (fun n => (fiOddRep n : ℝ) - fiCompWeight n)
                ⌊x⌋₊ ⌊x ^ ((1 : ℝ) / 4)⌋₊ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊| ≤
                ε * (x ^ ((3 : ℝ) / 4) / Real.log x)) :
    FrozenMainStatementFI := by
  obtain ⟨C_odd, hCodd_pos, hOdd⟩ := fiOddRep_selberg_strip_upper_of_typeI_extended hTypeIExt
  obtain ⟨C_comp, hCcomp_pos, hComp⟩ := fiCompWeight_strip_upper
  obtain ⟨C_err, X_flc, hCerr_pos, hXflc16, hFLC⟩ := fundamental_lemma_fi_cong
  obtain ⟨C_M, hCM1, hMertens⟩ := sum_fiLocalDensity_oddPrimesLt_le
  apply frozen_main_of_siftedSum_sqrt_diff
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_le, hδ_ub⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 12 ∧ (C_odd + C_comp) * δ ≤ ε / 4 := by
    let d0 : ℝ := min (1 / 12 : ℝ) (ε / (4 * (C_odd + C_comp + 1)))
    have hd0_pos : 0 < d0 := lt_min (by norm_num) (div_pos hε (by positivity))
    have hd0_ub : (C_odd + C_comp) * d0 ≤ ε / 4 := by
      have h1 : d0 ≤ ε / (4 * (C_odd + C_comp + 1)) := min_le_right _ _
      have hden : 0 < 4 * (C_odd + C_comp + 1) := by positivity
      have h2 := (le_div_iff₀' hden).mp h1
      nlinarith [hCodd_pos, hCcomp_pos, hd0_pos]
    exact ⟨d0, hd0_pos, min_le_left _ _, hd0_ub⟩
  obtain ⟨X_o, hXo16, hXo⟩ := hOdd δ hδ_pos hδ_le
  obtain ⟨X_c, hXc16, hXc⟩ := hComp δ hδ_pos hδ_le
  obtain ⟨X_II, hXII16, hXII⟩ := hTwoStepII δ hδ_pos hδ_le (ε / 4) (by positivity)
  obtain ⟨K_fl, hKfl_pos, hKfl_ge⟩ :
      ∃ K_fl : ℝ, 0 < K_fl ∧ 1000 * (C_M + C_err + 1) / ε + 100 ≤ K_fl :=
    ⟨1000 * (C_M + C_err + 1) / ε + 100, by positivity, le_rfl⟩
  obtain ⟨X_all, hXa_flc, hXa_o, hXa_c, hXa_II, hXa_4096, hXa_100, hXa_K, hXa_pow⟩ :
      ∃ X_all : ℝ, X_flc ≤ X_all ∧ X_o ≤ X_all ∧ X_c ≤ X_all ∧ X_II ≤ X_all ∧
        (4096 : ℝ) ≤ X_all ∧
        Real.exp 100 ≤ X_all ∧
        Real.exp K_fl ≤ X_all ∧
        Real.exp (20 * Real.log (1000 * K_fl)) ≤ X_all := by
    let M1 := max (max X_flc X_o) (max X_c X_II)
    let L := max (max (100 : ℝ) K_fl) (20 * Real.log (1000 * K_fl))
    refine ⟨max (max M1 4096) (Real.exp L),
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _),
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _),
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_left _ _),
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _),
      (Real.exp_le_exp.mpr ((le_max_left _ _).trans (le_max_left _ _))).trans (le_max_right _ _),
      (Real.exp_le_exp.mpr ((le_max_right _ _).trans (le_max_left _ _))).trans (le_max_right _ _),
      (Real.exp_le_exp.mpr (le_max_right _ _)).trans (le_max_right _ _)⟩
  refine ⟨X_all, le_trans hXflc16 hXa_flc, fun x hx => ?_⟩
  have hx_flc : X_flc ≤ x := hXa_flc.trans hx
  have hx_o : X_o ≤ x := hXa_o.trans hx
  have hx_c : X_c ≤ x := hXa_c.trans hx
  have hx_II : X_II ≤ x := hXa_II.trans hx
  have hx4096 : (4096 : ℝ) ≤ x := hXa_4096.trans hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlog_of_exp : ∀ a : ℝ, Real.exp a ≤ x → a ≤ Real.log x := fun a ha => by
    have h := Real.log_le_log (Real.exp_pos a) ha
    rwa [Real.log_exp] at h
  have hlogx_ge100 : (100 : ℝ) ≤ Real.log x := hlog_of_exp _ (hXa_100.trans hx)
  have hlogx_geK : K_fl ≤ Real.log x := hlog_of_exp _ (hXa_K.trans hx)
  have hlogx_ge_pow : 20 * Real.log (1000 * K_fl) ≤ Real.log x := hlog_of_exp _ (hXa_pow.trans hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  obtain ⟨z₀, hz16, hz_log, hz_ub, hfl_cong⟩ := hFLC x hx_flc
  set N : ℕ := ⌊x⌋₊
  set v : ℕ := ⌊x ^ ((1 : ℝ) / 4)⌋₊
  set u : ℕ := ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊
  set Z : ℕ := Nat.sqrt N + 1
  let Δ : ℕ → ℝ := fun n => (fiOddRep n : ℝ) - fiCompWeight n
  have hz2 : 2 ≤ z₀ := by omega
  have hzv : z₀ ≤ v :=
    Nat.le_floor (hz_ub.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)))
  have hvu : v ≤ u :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have huZ : u ≤ Z := by
    have huR : (u : ℝ) ≤ x ^ ((1 : ℝ) / 2) :=
      (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
    have hZR : x ^ ((1 : ℝ) / 2) < ((Z : ℕ) : ℝ) + 1 := by
      have hsq : x < ((Nat.sqrt N + 1 : ℕ) : ℝ) ^ 2 + 1 := by
        have h1 : N < (Nat.sqrt N + 1) ^ 2 := Nat.lt_succ_sqrt' N
        have h2 : (N : ℝ) + 1 ≤ ((Nat.sqrt N + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast h1
        have h3 := Nat.lt_floor_add_one x
        linarith
      rw [← Real.sqrt_eq_rpow]
      have hZ_nn : (0 : ℝ) ≤ (Z : ℝ) := Nat.cast_nonneg Z
      have hsq2 : x < ((Z : ℝ) + 1) ^ 2 := by dsimp only [Z] at hZ_nn ⊢; nlinarith
      exact (Real.sqrt_lt' (by positivity)).mpr hsq2
    have : u < Z + 1 := by exact_mod_cast lt_of_le_of_lt huR hZR
    omega
  -- Combine `buchstab_two_step_identity` on `[z₀, v, u]` with `buchstab_identity` on `[u, Z]`
  have htwo := buchstab_two_step_identity Δ N z₀ v u hz2 hzv hvu
  have hstr := buchstab_identity Δ N u Z (le_trans hz2 (le_trans hzv hvu)) huZ
  rw [siftedSum_sub] at htwo hstr
  rw [siftedSum_sub] at htwo hstr
  -- Bound `|siftedSum Δ N z₀|` at `q = 1` + `∑_{z₀ <= p < v} |siftedCongSum Δ N p z₀|` via `hfl_cong`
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
  have hx120_ge : 1000 * K_fl ≤ x ^ ((1 : ℝ) / 20) := by
    have h1 : Real.exp (Real.log (1000 * K_fl)) ≤ x ^ ((1 : ℝ) / 20) := by
      rw [Real.rpow_def_of_pos hx_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    rwa [Real.exp_log (by positivity)] at h1
  -- Bound `q = 1` term
  have hfl_q1 :
      |siftedSum (fun n => (fiOddRep n : ℝ)) N z₀ - siftedSum fiCompWeight N z₀| ≤
      (ε / 4) * (x ^ ((3 : ℝ) / 4) / Real.log x) := by
    have h1 := hfl_cong 1 odd_one squarefree_one (by simpa using Real.one_le_rpow hx1 (by norm_num))
      (isRough_one z₀)
    rw [siftedCongSum_one, siftedCongSum_one, fiLocalDensity_one, one_mul, Nat.cast_one, div_one] at h1
    have hp1 : fiMainScale x / (Real.log x) ^ 6 ≤ (ε / 8) * (x ^ ((3 : ℝ) / 4) / Real.log x) := by
      have hden : (8 / ε) * Real.log x ≤ (Real.log x) ^ 6 := by
        have h8 : 8 / ε ≤ Real.log x := by
          have hK_lb := hKfl_ge.trans hlogx_geK
          have : 8 / ε ≤ 1000 * (C_M + C_err + 1) / ε :=
            div_le_div_of_nonneg_right (by linarith [hCM1, hCerr_pos]) hε.le
          linarith
        have h4 : (1 : ℝ) ≤ (Real.log x) ^ 4 := one_le_pow₀ (by linarith)
        have hsplit : (Real.log x) ^ 6 = (Real.log x * Real.log x) * (Real.log x) ^ 4 := by ring
        have hmul1 : (8 / ε) * Real.log x ≤ Real.log x * Real.log x :=
          mul_le_mul_of_nonneg_right h8 hlogx_pos.le
        rw [hsplit]
        calc (8 / ε) * Real.log x = ((8 / ε) * Real.log x) * 1 := (mul_one _).symm
          _ ≤ (Real.log x * Real.log x) * (Real.log x) ^ 4 :=
              mul_le_mul hmul1 h4 zero_le_one (by positivity)
      calc fiMainScale x / (Real.log x) ^ 6
          ≤ x ^ ((3 : ℝ) / 4) / ((8 / ε) * Real.log x) :=
            (div_le_div_of_nonneg_right hms_le (by positivity)).trans
              (div_le_div_of_nonneg_left (Real.rpow_nonneg hx_pos.le _) (by positivity) hden)
        _ = (ε / 8) * (x ^ ((3 : ℝ) / 4) / Real.log x) := by field_simp [hε.ne', hlogx_pos.ne']
    have hp2 : C_err * (x ^ ((11 : ℝ) / 20) + x ^ ((2 : ℝ) / 5)) ≤
        (ε / 8) * (x ^ ((3 : ℝ) / 4) / Real.log x) := by
      have hx25 : x ^ ((2 : ℝ) / 5) ≤ x ^ ((11 : ℝ) / 20) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      have hlog20 : Real.log x ≤ 20 * x ^ ((1 : ℝ) / 20) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 20))
        rw [Real.log_rpow hx_pos] at h; linarith
      have hcerr_le : 320 * C_err ≤ ε * x ^ ((1 : ℝ) / 20) := by
        have hK : 320 * C_err / ε ≤ 1000 * K_fl := by
          have : 320 * C_err / ε ≤ 1000 * (C_M + C_err + 1) / ε :=
            div_le_div_of_nonneg_right (by linarith [hCM1, hCerr_pos]) hε.le
          linarith [hKfl_pos, hKfl_ge]
        have := (div_le_iff₀ hε).mp (hK.trans hx120_ge); linarith
      rw [mul_div_assoc', le_div_iff₀ hlogx_pos]
      have hx_prod : x ^ ((11 : ℝ) / 20) * x ^ ((1 : ℝ) / 20) * x ^ ((1 : ℝ) / 20) ≤ x ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      have hsum_err : C_err * (x ^ ((11 : ℝ) / 20) + x ^ ((2 : ℝ) / 5)) ≤
          2 * C_err * x ^ ((11 : ℝ) / 20) := by
        have := mul_le_mul_of_nonneg_left (add_le_add_left hx25 (x ^ ((11 : ℝ) / 20))) hCerr_pos.le
        linarith
      calc C_err * (x ^ ((11 : ℝ) / 20) + x ^ ((2 : ℝ) / 5)) * Real.log x
          ≤ (2 * C_err * x ^ ((11 : ℝ) / 20)) * (20 * x ^ ((1 : ℝ) / 20)) :=
            mul_le_mul hsum_err hlog20 hlogx_pos.le (by positivity)
        _ = (1 / 8 : ℝ) * (320 * C_err) * (x ^ ((11 : ℝ) / 20) * x ^ ((1 : ℝ) / 20)) := by ring
        _ ≤ (1 / 8 : ℝ) * (ε * x ^ ((1 : ℝ) / 20)) * (x ^ ((11 : ℝ) / 20) * x ^ ((1 : ℝ) / 20)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcerr_le (by norm_num)) (by positivity)
        _ = (ε / 8) * (x ^ ((11 : ℝ) / 20) * x ^ ((1 : ℝ) / 20) * x ^ ((1 : ℝ) / 20)) := by ring
        _ ≤ (ε / 8) * x ^ ((3 : ℝ) / 4) := mul_le_mul_of_nonneg_left hx_prod (by positivity)
    exact h1.trans (add_le_add hp1 hp2 |> fun h => by linarith)
  -- Bound 1-prime sum `|∑_{z₀ <= p < v, p prime} siftedCongSum Δ N p z₀|` via `hfl_cong`
  have hfl_1prime :
      |∑ p ∈ (Finset.Icc z₀ (v - 1)).filter Nat.Prime, siftedCongSum Δ N p z₀| ≤
      (ε / 4) * (x ^ ((3 : ℝ) / 4) / Real.log x) := by
    set P_v := (Finset.Icc z₀ (v - 1)).filter Nat.Prime
    have hv_ge16 : 16 ≤ v := le_trans hz16 hzv
    have hv_le_x14 : (v : ℝ) ≤ x ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
    have hpt : ∀ p ∈ P_v,
        |siftedCongSum Δ N p z₀| ≤
          fiLocalDensity p * fiMainScale x / (Real.log x) ^ 6 +
          C_err * (x ^ ((11 : ℝ) / 20) / (p : ℝ) + x ^ ((2 : ℝ) / 5)) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩
      rcases Finset.mem_Icc.mp hpI with ⟨hpz, hpv⟩
      have hp_odd : Odd p := hpr.odd_of_ne_two (by omega)
      have hp_le14 : (p : ℝ) ≤ x ^ ((1 : ℝ) / 4) :=
        (by exact_mod_cast (by omega : p ≤ v) : (p : ℝ) ≤ (v : ℝ)).trans hv_le_x14
      have hp_rough : isRough z₀ p := by
        intro q hq_lt hq_pr hqd
        have hqp : q = p := (hpr.eq_one_or_self_of_dvd q hqd).resolve_left hq_pr.ne_one
        omega
      dsimp only [Δ]
      rw [siftedCongSum_sub]
      exact hfl_cong p hp_odd hpr.squarefree hp_le14 hp_rough
    have hdens_Pv : ∑ p ∈ P_v, fiLocalDensity p ≤ C_M * (Real.log x + 1) := by
      have hsub : P_v ⊆ oddPrimesLt (v + 1) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩
        rcases Finset.mem_Icc.mp hpI with ⟨hpz, hpv⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpr⟩
      have hm := hMertens (v + 1) (by omega)
      have hv1_le_x : ((v + 1 : ℕ) : ℝ) ≤ x := by
        push_cast
        have hx14_le : x ^ ((1 : ℝ) / 4) + 1 ≤ x := by
          have hx34_ge2 : (2 : ℝ) ≤ x ^ ((3 : ℝ) / 4) := by
            have : (4096 : ℝ) ^ ((3 : ℝ) / 4) ≤ x ^ ((3 : ℝ) / 4) :=
              Real.rpow_le_rpow (by norm_num) hx4096 (by norm_num)
            have h512 : (4096 : ℝ) ^ ((3 : ℝ) / 4) = 512 := by
              have : (4096 : ℝ) = (8 : ℝ) ^ (4 : ℕ) := by norm_num
              rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            linarith
          have hprod : x ^ ((1 : ℝ) / 4) * x ^ ((3 : ℝ) / 4) = x := by
            rw [← Real.rpow_add hx_pos]; norm_num
          have hx14_ge1 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := Real.one_le_rpow hx1 (by norm_num)
          nlinarith
        linarith
      have hll_le : Real.log (Real.log ((v + 1 : ℕ) : ℝ)) ≤ Real.log x := by
        have h1 : Real.log ((v + 1 : ℕ) : ℝ) ≤ Real.log x := Real.log_le_log (by positivity) hv1_le_x
        have h2 : Real.log (Real.log ((v + 1 : ℕ) : ℝ)) ≤ Real.log ((v + 1 : ℕ) : ℝ) := by
          have hv1_gt1 : (1 : ℝ) < ((v + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < v + 1)
          have := Real.log_le_sub_one_of_pos (Real.log_pos hv1_gt1); linarith
        linarith
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => fiLocalDensity_nonneg p)).trans
        (hm.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))
    have hharm_Pv : ∑ p ∈ P_v, (1 : ℝ) / (p : ℝ) ≤ Real.log x + 1 := by
      have hsub : P_v ⊆ Finset.Icc 1 v := by
        intro p hp
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1 with ⟨hpz, hpv⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
        (sum_Icc_one_div_le_log_add_one v (by omega))
      have hv_le_x : (v : ℝ) ≤ x :=
        hv_le_x14.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans (Real.rpow_one x).le)
      have hlogv : Real.log (v : ℝ) ≤ Real.log x := Real.log_le_log (by exact_mod_cast (by omega : 0 < v)) hv_le_x
      linarith
    have hcard_Pv : (P_v.card : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
      have hsub : P_v ⊆ Finset.Icc 1 v := by
        intro p hp
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1 with ⟨hpz, hpv⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hc : P_v.card ≤ v := by have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; omega
      exact (by exact_mod_cast hc : (P_v.card : ℝ) ≤ (v : ℝ)).trans hv_le_x14
    have hpartA :
        (∑ p ∈ P_v, fiLocalDensity p) * (fiMainScale x / (Real.log x) ^ 6) ≤
        (ε / 8) * (x ^ ((3 : ℝ) / 4) / Real.log x) := by
      have hl1 : Real.log x + 1 ≤ 2 * Real.log x := by linarith
      have hCM_log : 16 * C_M ≤ ε * (Real.log x) ^ 4 := by
        have h1 : 16 * C_M / ε ≤ Real.log x := by
          have hK_lb := hKfl_ge.trans hlogx_geK
          have : 16 * C_M / ε ≤ 1000 * (C_M + C_err + 1) / ε :=
            div_le_div_of_nonneg_right (by linarith [hCM1, hCerr_pos]) hε.le
          linarith
        have h2 : 16 * C_M ≤ ε * Real.log x := by
          have := (div_le_iff₀ hε).mp h1; linarith
        have h3 : Real.log x ≤ (Real.log x) ^ 4 := by
          have h13 : (1 : ℝ) ≤ (Real.log x) ^ 3 := one_le_pow₀ (by linarith)
          calc Real.log x = Real.log x * 1 := (mul_one _).symm
            _ ≤ Real.log x * (Real.log x) ^ 3 := mul_le_mul_of_nonneg_left h13 hlogx_pos.le
            _ = (Real.log x) ^ 4 := by ring
        exact h2.trans (mul_le_mul_of_nonneg_left h3 hε.le)
      calc (∑ p ∈ P_v, fiLocalDensity p) * (fiMainScale x / (Real.log x) ^ 6)
          ≤ (C_M * (2 * Real.log x)) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 6) :=
            mul_le_mul (hdens_Pv.trans (mul_le_mul_of_nonneg_left hl1 (by linarith)))
              (div_le_div_of_nonneg_right hms_le (by positivity))
              (div_nonneg (fiMainScale_pos hx1).le (by positivity))
              (mul_nonneg (by linarith [hCM1]) (by positivity))
        _ = (1 / 8 : ℝ) * ((16 * C_M) / (Real.log x) ^ 4) * (x ^ ((3 : ℝ) / 4) / Real.log x) := by
            field_simp [hlogx_pos.ne']; norm_num
        _ ≤ (1 / 8 : ℝ) * ε * (x ^ ((3 : ℝ) / 4) / Real.log x) := by
            have hdiv : (16 * C_M) / (Real.log x) ^ 4 ≤ ε :=
              (div_le_iff₀ (by positivity)).mpr hCM_log
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by norm_num)) (by positivity)
        _ = (ε / 8) * (x ^ ((3 : ℝ) / 4) / Real.log x) := by ring
    have hpartB :
        C_err * (x ^ ((11 : ℝ) / 20) * (∑ p ∈ P_v, (1 : ℝ) / (p : ℝ)) + (P_v.card : ℝ) * x ^ ((2 : ℝ) / 5)) ≤
        (ε / 8) * (x ^ ((3 : ℝ) / 4) / Real.log x) := by
      have hlog40 : Real.log x + 1 ≤ 41 * x ^ ((1 : ℝ) / 40) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 40))
        rw [Real.log_rpow hx_pos] at h
        have h1 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 40) := Real.one_le_rpow hx1 (by norm_num)
        linarith
      have hbr : x ^ ((11 : ℝ) / 20) * (∑ p ∈ P_v, (1 : ℝ) / (p : ℝ)) + (P_v.card : ℝ) * x ^ ((2 : ℝ) / 5) ≤
          42 * x ^ ((13 : ℝ) / 20) := by
        have ht1 : x ^ ((11 : ℝ) / 20) * (∑ p ∈ P_v, (1 : ℝ) / (p : ℝ)) ≤ 41 * x ^ ((13 : ℝ) / 20) := by
          calc x ^ ((11 : ℝ) / 20) * (∑ p ∈ P_v, (1 : ℝ) / (p : ℝ))
              ≤ x ^ ((11 : ℝ) / 20) * (41 * x ^ ((1 : ℝ) / 40)) :=
                mul_le_mul_of_nonneg_left (hharm_Pv.trans hlog40) (by positivity)
            _ = 41 * (x ^ ((11 : ℝ) / 20) * x ^ ((1 : ℝ) / 40)) := by ring
            _ = 41 * x ^ ((23 : ℝ) / 40) := by rw [← Real.rpow_add hx_pos]; norm_num
            _ ≤ 41 * x ^ ((13 : ℝ) / 20) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by norm_num)
        have ht2 : (P_v.card : ℝ) * x ^ ((2 : ℝ) / 5) ≤ x ^ ((13 : ℝ) / 20) := by
          calc (P_v.card : ℝ) * x ^ ((2 : ℝ) / 5)
              ≤ x ^ ((1 : ℝ) / 4) * x ^ ((2 : ℝ) / 5) :=
                mul_le_mul_of_nonneg_right hcard_Pv (by positivity)
            _ = x ^ ((13 : ℝ) / 20) := by rw [← Real.rpow_add hx_pos]; norm_num
        linarith
      have hcerr_le : 42 * 8 * 41 * C_err ≤ ε * x ^ ((1 : ℝ) / 20) := by
        have hK : 42 * 8 * 41 * C_err / ε ≤ 1000 * K_fl := by
          have h1 : 42 * 8 * 41 * C_err / ε ≤ 1000 * (1000 * (C_M + C_err + 1) / ε) := by
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right (by linarith [hCM1, hCerr_pos]) hε.le
          linarith [hKfl_ge]
        have := (div_le_iff₀ hε).mp (hK.trans hx120_ge); linarith
      rw [mul_div_assoc', le_div_iff₀ hlogx_pos]
      have hx_prod : x ^ ((13 : ℝ) / 20) * x ^ ((1 : ℝ) / 40) * x ^ ((1 : ℝ) / 20) ≤ x ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      have hlog_only : Real.log x ≤ 41 * x ^ ((1 : ℝ) / 40) := by linarith
      calc C_err * (x ^ ((11 : ℝ) / 20) * (∑ p ∈ P_v, (1 : ℝ) / (p : ℝ)) +
              (P_v.card : ℝ) * x ^ ((2 : ℝ) / 5)) * Real.log x
          ≤ (C_err * (42 * x ^ ((13 : ℝ) / 20))) * (41 * x ^ ((1 : ℝ) / 40)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hbr hCerr_pos.le) hlog_only hlogx_pos.le (by positivity)
        _ = (1 / 8 : ℝ) * (42 * 8 * 41 * C_err) * (x ^ ((13 : ℝ) / 20) * x ^ ((1 : ℝ) / 40)) := by ring
        _ ≤ (1 / 8 : ℝ) * (ε * x ^ ((1 : ℝ) / 20)) * (x ^ ((13 : ℝ) / 20) * x ^ ((1 : ℝ) / 40)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcerr_le (by norm_num)) (by positivity)
        _ = (ε / 8) * (x ^ ((13 : ℝ) / 20) * x ^ ((1 : ℝ) / 40) * x ^ ((1 : ℝ) / 20)) := by ring
        _ ≤ (ε / 8) * x ^ ((3 : ℝ) / 4) := mul_le_mul_of_nonneg_left hx_prod (by positivity)
    calc |∑ p ∈ P_v, siftedCongSum Δ N p z₀|
        ≤ ∑ p ∈ P_v, |siftedCongSum Δ N p z₀| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ P_v, (fiLocalDensity p * fiMainScale x / (Real.log x) ^ 6 +
            C_err * (x ^ ((11 : ℝ) / 20) / (p : ℝ) + x ^ ((2 : ℝ) / 5))) := Finset.sum_le_sum hpt
      _ = (∑ p ∈ P_v, fiLocalDensity p) * (fiMainScale x / (Real.log x) ^ 6) +
          C_err * (x ^ ((11 : ℝ) / 20) * (∑ p ∈ P_v, (1 : ℝ) / (p : ℝ)) +
            (P_v.card : ℝ) * x ^ ((2 : ℝ) / 5)) := by
          simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib, Finset.sum_const,
            nsmul_eq_mul, div_eq_mul_inv]
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
          ring
      _ ≤ (ε / 8) * (x ^ ((3 : ℝ) / 4) / Real.log x) + (ε / 8) * (x ^ ((3 : ℝ) / 4) / Real.log x) := add_le_add hpartA hpartB
      _ = (ε / 4) * (x ^ ((3 : ℝ) / 4) / Real.log x) := by ring
  -- Bound Strip `[u, Z)`
  have hpiece_strip :
      |buchstabTerm Δ N u Z| ≤ (ε / 4) * (x ^ ((3 : ℝ) / 4) / Real.log x) := by
    have hsub_bt : buchstabTerm Δ N u Z =
        buchstabTerm (fun n => (fiOddRep n : ℝ)) N u Z - buchstabTerm fiCompWeight N u Z :=
      buchstabTerm_sub (fun n => (fiOddRep n : ℝ)) fiCompWeight N u Z
    have hbt_odd_nn : 0 ≤ buchstabTerm (fun n => (fiOddRep n : ℝ)) N u Z :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
    have hbt_comp_nn : 0 ≤ buchstabTerm fiCompWeight N u Z :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => fiCompWeight_nonneg _))
    have habs_bt : |buchstabTerm Δ N u Z| ≤
        buchstabTerm (fun n => (fiOddRep n : ℝ)) N u Z + buchstabTerm fiCompWeight N u Z := by
      rw [hsub_bt, abs_le]; constructor <;> linarith
    have ho := hXo x hx_o
    have hc := hXc x hx_c
    calc |buchstabTerm Δ N u Z|
        ≤ C_odd * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) +
          C_comp * δ * (x ^ ((3 : ℝ) / 4) / Real.log x) := habs_bt.trans (add_le_add ho hc)
      _ = ((C_odd + C_comp) * δ) * (x ^ ((3 : ℝ) / 4) / Real.log x) := by ring
      _ ≤ (ε / 4) * (x ^ ((3 : ℝ) / 4) / Real.log x) :=
          mul_le_mul_of_nonneg_right hδ_ub (by positivity)
  have hpiece_II := hXII x hx_II z₀ hz16 hz_log hz_ub
  -- Combine all 4 pieces (`ε/4 + ε/4 + ε/4 + ε/4 = ε`)
  set A0 := siftedSum (fun n => (fiOddRep n : ℝ)) N z₀ - siftedSum fiCompWeight N z₀
  set T1 := ∑ p ∈ (Finset.Icc z₀ (v - 1)).filter Nat.Prime, siftedCongSum Δ N p z₀
  set T2 := ∑ p ∈ (Finset.Icc z₀ (v - 1)).filter Nat.Prime,
    ∑ q ∈ (Finset.Icc z₀ (p - 1)).filter Nat.Prime, siftedCongSum Δ N (p * q) q
  set T3 := buchstabTerm Δ N v u
  set T4 := buchstabTerm Δ N u Z
  have hrel :
      (siftedSum (fun n => (fiOddRep n : ℝ)) N Z - siftedSum fiCompWeight N Z) =
      A0 - T1 + T2 - T3 - T4 := by
    linarith
  rw [hrel]
  have htri1 := abs_sub (A0 - T1 + T2 - T3) T4
  have htri2 := abs_sub (A0 - T1 + T2) T3
  have htri3 := abs_add_le (A0 - T1) T2
  have htri4 := abs_sub A0 T1
  linarith

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4



