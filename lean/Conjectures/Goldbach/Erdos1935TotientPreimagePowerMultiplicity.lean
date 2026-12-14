import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

open Finset ArithmeticFunction Filter

namespace Erdos1935Proof

/-- Non-prime prime powers up to `X` contribute at most `6 * √X * (log X)^2` to `ψ(X)`. -/
private lemma sum_vonMangoldt_nonprime_le {X : ℕ} (hX : 3 ≤ X) :
    ∑ k ∈ (Finset.range (X + 1)).filter (fun k => ¬ Nat.Prime k),
      ArithmeticFunction.vonMangoldt k ≤
      6 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  classical
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hX3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
    have he : Real.exp 1 ≤ (3 : ℝ) := le_trans Real.exp_one_lt_d9.le (by norm_num)
    have := Real.log_le_log (Real.exp_pos 1) (le_trans he hX3)
    simpa [Real.log_exp] using this
  let S := (Finset.range (X + 1)).filter (fun k => ¬ Nat.Prime k ∧ IsPrimePow k)
  have hsum_eq :
      ∑ k ∈ (Finset.range (X + 1)).filter (fun k => ¬ Nat.Prime k),
        ArithmeticFunction.vonMangoldt k =
      ∑ k ∈ S, ArithmeticFunction.vonMangoldt k := by
    symm
    apply Finset.sum_subset
    · intro k hk
      simp only [S, Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, hk.2.1⟩
    · intro k hk hnot
      simp only [S, Finset.mem_filter] at hk hnot
      have hnotpp : ¬ IsPrimePow k := fun hpp => hnot ⟨hk.1, hk.2, hpp⟩
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnotpp
  rw [hsum_eq]
  have hle_card :
      ∑ k ∈ S, ArithmeticFunction.vonMangoldt k ≤ (S.card : ℝ) * Real.log (X : ℝ) := by
    calc ∑ k ∈ S, ArithmeticFunction.vonMangoldt k
        ≤ ∑ _k ∈ S, Real.log (X : ℝ) := by
          apply Finset.sum_le_sum
          intro k hk
          have hkX : k ≤ X := by
            simp only [S, Finset.mem_filter, Finset.mem_range] at hk
            omega
          have hkpos : 0 < k := by
            simp only [S, Finset.mem_filter] at hk
            exact hk.2.2.pos
          exact le_trans ArithmeticFunction.vonMangoldt_le_log
            (Real.log_le_log (by exact_mod_cast hkpos) (by exact_mod_cast hkX))
      _ = (S.card : ℝ) * Real.log (X : ℝ) := by simp
  -- Bound S.card via (p, e) ↦ p ^ e on (Icc 2 (Nat.sqrt X)) ×ˢ (Icc 2 (Nat.log 2 X))
  let B := (Finset.Icc 2 (Nat.sqrt X)) ×ˢ (Finset.Icc 2 (Nat.log 2 X))
  have hS_sub : S ⊆ B.image (fun pe : ℕ × ℕ => pe.1 ^ pe.2) := by
    intro k hk
    simp only [S, Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hk_lt, hnotp, hpp⟩ := hk
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, e, hp, he_pos, hpe⟩ := hpp
    have he2 : 2 ≤ e := by
      by_contra hlt
      have he1 : e = 1 := by omega
      subst he1
      simp only [pow_one] at hpe
      exact hnotp (hpe ▸ hp)
    have hp2 : 2 ≤ p := hp.two_le
    have hk_le : k ≤ X := by omega
    have hp_sq : p * p ≤ X := by
      calc p * p = p ^ 2 := by ring
        _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he2
        _ = k := hpe
        _ ≤ X := hk_le
    have hp_le : p ≤ Nat.sqrt X := Nat.le_sqrt.mpr hp_sq
    have he_pow : 2 ^ e ≤ X := by
      calc 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp2 e
        _ = k := hpe
        _ ≤ X := hk_le
    have he_le : e ≤ Nat.log 2 X := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr he_pow
    rw [Finset.mem_image]
    exact ⟨(p, e), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp2, hp_le⟩,
      Finset.mem_Icc.mpr ⟨he2, he_le⟩⟩, hpe⟩
  have hScard : (S.card : ℝ) ≤ Real.sqrt (X : ℝ) * (2 * Real.log (X : ℝ)) := by
    have h1 : S.card ≤ B.card := le_trans (Finset.card_le_card hS_sub) Finset.card_image_le
    have h2 : B.card ≤ Nat.sqrt X * Nat.log 2 X := by
      simp only [B, Finset.card_product, Nat.card_Icc]
      apply Nat.mul_le_mul <;> omega
    have h3 : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have hsq : Nat.sqrt X ^ 2 ≤ X := by simpa [sq] using Nat.sqrt_le X
      exact_mod_cast hsq
    have h4 : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
      have hlg := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlg
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := le_trans (by norm_num) Real.log_two_gt_d9.le
      nlinarith
    have h12 : (S.card : ℝ) ≤ (Nat.sqrt X : ℝ) * (Nat.log 2 X : ℝ) := by
      exact_mod_cast le_trans h1 h2
    nlinarith [Real.sqrt_nonneg (X : ℝ)]
  calc ∑ k ∈ S, ArithmeticFunction.vonMangoldt k
      ≤ (S.card : ℝ) * Real.log (X : ℝ) := hle_card
    _ ≤ (Real.sqrt (X : ℝ) * (2 * Real.log (X : ℝ))) * Real.log (X : ℝ) := by
        exact mul_le_mul_of_nonneg_right hScard (by linarith)
    _ ≤ 6 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
        have hsq : 0 ≤ Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
        nlinarith

/-- Prime counting lower bound in an arithmetic progression from a `ψ(X; q, a)` error bound. -/
private lemma prime_ap_card_lower
    {C : ℝ} (_hC : 0 < C)
    (hAP : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    {q a X : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime a q) (hX : 3 ≤ X) :
    (X : ℝ) / (q : ℝ) - (C + 6) * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 ≤
      (((Finset.range (X + 1)).filter (fun p => Nat.Prime p ∧ p % q = a % q)).card : ℝ) *
        Real.log (X : ℝ) := by
  classical
  have hmain := hAP q a X (by omega) hcop (by omega)
  have hlb := (abs_sub_le_iff.mp hmain).2
  have htot_le : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hdiv_le : (X : ℝ) / (q : ℝ) ≤ (X : ℝ) / (Nat.totient q : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) htot_pos htot_le
  -- Split the AP sum into primes and non-primes
  let All := (Finset.range (X + 1)).filter (fun k => k % q = a % q)
  let Pr := (Finset.range (X + 1)).filter (fun p => Nat.Prime p ∧ p % q = a % q)
  let NonPr := (Finset.range (X + 1)).filter (fun k => ¬ Nat.Prime k ∧ k % q = a % q)
  have hsplit :
      ∑ k ∈ All, ArithmeticFunction.vonMangoldt k =
      ∑ k ∈ Pr, ArithmeticFunction.vonMangoldt k +
      ∑ k ∈ NonPr, ArithmeticFunction.vonMangoldt k := by
    rw [← Finset.sum_union]
    · congr 1
      ext k
      simp only [All, Pr, NonPr, Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Pr, NonPr, Finset.mem_filter] at hk1 hk2
      exact hk2.2.1 hk1.2.1
  have hPr_le :
      ∑ k ∈ Pr, ArithmeticFunction.vonMangoldt k ≤ (Pr.card : ℝ) * Real.log (X : ℝ) := by
    calc ∑ k ∈ Pr, ArithmeticFunction.vonMangoldt k
        ≤ ∑ _k ∈ Pr, Real.log (X : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          simp only [Pr, Finset.mem_filter, Finset.mem_range] at hp
          exact le_trans ArithmeticFunction.vonMangoldt_le_log
            (Real.log_le_log (by exact_mod_cast hp.2.1.pos) (by exact_mod_cast (by omega : p ≤ X)))
      _ = (Pr.card : ℝ) * Real.log (X : ℝ) := by simp
  have hNonPr_le :
      ∑ k ∈ NonPr, ArithmeticFunction.vonMangoldt k ≤
      6 * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 := by
    have hsub :
        ∑ k ∈ NonPr, ArithmeticFunction.vonMangoldt k ≤
        ∑ k ∈ (Finset.range (X + 1)).filter (fun k => ¬ Nat.Prime k),
          ArithmeticFunction.vonMangoldt k := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        simp only [NonPr, Finset.mem_filter] at hk ⊢
        exact ⟨hk.1, hk.2.1⟩
      · intro k _ _
        exact ArithmeticFunction.vonMangoldt_nonneg
    have hlog_le : Real.log (X : ℝ) ≤ Real.log (2 * (q : ℝ) * (X : ℝ)) := by
      apply Real.log_le_log (by positivity)
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      nlinarith
    have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    have hsq_le : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 := by
      nlinarith
    calc ∑ k ∈ NonPr, ArithmeticFunction.vonMangoldt k
        ≤ 6 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 :=
          le_trans hsub (sum_vonMangoldt_nonprime_le hX)
      _ ≤ 6 * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 := by
          have : 0 ≤ 6 * Real.sqrt (X : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_left hsq_le this
  linarith

/-- Lower bound on the number of primes in `(y / 2, y]` from `hAP` at `q = 1`. -/
private lemma dyadic_primes_lower
    {C : ℝ} (hC : 0 < C)
    (hAP : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    {y : ℕ} (hy : 6 ≤ y) :
    (y : ℝ) / 2 - (2 * C + 6) * Real.sqrt (y : ℝ) * (Real.log (2 * (y : ℝ))) ^ 2 ≤
      (((Finset.Ioc (y / 2) y).filter Nat.Prime).card : ℝ) * Real.log (y : ℝ) := by
  classical
  have hy2 : 2 ≤ y / 2 := by omega
  have h1 := hAP 1 1 y (by omega) (Nat.coprime_one_right 1) (by omega)
  have h2 := hAP 1 1 (y / 2) (by omega) (Nat.coprime_one_right 1) hy2
  have hfilt : ∀ N : ℕ, (Finset.range (N + 1)).filter (fun k => k % 1 = 1 % 1) =
      Finset.range (N + 1) := by
    intro N
    ext k
    simp [Nat.mod_one]
  rw [hfilt y, Nat.totient_one, Nat.cast_one, div_one, mul_one] at h1
  rw [hfilt (y / 2), Nat.totient_one, Nat.cast_one, div_one, mul_one] at h2
  have hlb1 := (abs_sub_le_iff.mp h1).2
  have hub2 := (abs_sub_le_iff.mp h2).1
  have hy2_le : ((y / 2 : ℕ) : ℝ) ≤ (y : ℝ) / 2 := by
    have : 2 * (y / 2) ≤ y := Nat.mul_div_le y 2
    have hR : (2 : ℝ) * ((y / 2 : ℕ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast this
    linarith
  have hsqrt_le : Real.sqrt ((y / 2 : ℕ) : ℝ) ≤ Real.sqrt (y : ℝ) :=
    Real.sqrt_le_sqrt (by linarith)
  have hlog_le : Real.log (2 * ((y / 2 : ℕ) : ℝ)) ≤ Real.log (2 * (y : ℝ)) := by
    apply Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * (y / 2)))
    linarith
  have hlog2_nn : 0 ≤ Real.log (2 * ((y / 2 : ℕ) : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * (y / 2)))
  have hlog_sq_le :
      (Real.log (2 * ((y / 2 : ℕ) : ℝ))) ^ 2 ≤ (Real.log (2 * (y : ℝ))) ^ 2 := by
    nlinarith
  have herr2 :
      C * Real.sqrt ((y / 2 : ℕ) : ℝ) * (Real.log (2 * ((y / 2 : ℕ) : ℝ))) ^ 2 ≤
      C * Real.sqrt (y : ℝ) * (Real.log (2 * (y : ℝ))) ^ 2 := by
    have h1' : C * Real.sqrt ((y / 2 : ℕ) : ℝ) ≤ C * Real.sqrt (y : ℝ) :=
      mul_le_mul_of_nonneg_left hsqrt_le hC.le
    exact mul_le_mul h1' hlog_sq_le (by positivity) (by positivity)
  have hdiff :
      ∑ k ∈ Finset.range (y + 1), ArithmeticFunction.vonMangoldt k -
      ∑ k ∈ Finset.range (y / 2 + 1), ArithmeticFunction.vonMangoldt k =
      ∑ k ∈ Finset.Ioc (y / 2) y, ArithmeticFunction.vonMangoldt k := by
    have hunion : Finset.range (y + 1) = Finset.range (y / 2 + 1) ∪ Finset.Ioc (y / 2) y := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
      omega
    have hdisj : Disjoint (Finset.range (y / 2 + 1)) (Finset.Ioc (y / 2) y) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_range, Finset.mem_Ioc] at hk1 hk2
      omega
    rw [hunion, Finset.sum_union hdisj]
    ring
  have hIoc_split :
      ∑ k ∈ Finset.Ioc (y / 2) y, ArithmeticFunction.vonMangoldt k =
      ∑ k ∈ (Finset.Ioc (y / 2) y).filter Nat.Prime, ArithmeticFunction.vonMangoldt k +
      ∑ k ∈ (Finset.Ioc (y / 2) y).filter (fun k => ¬ Nat.Prime k),
        ArithmeticFunction.vonMangoldt k := by
    rw [← Finset.sum_union]
    · congr 1
      ext k
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_filter] at hk1 hk2
      exact hk2.2 hk1.2
  have hPr_le :
      ∑ k ∈ (Finset.Ioc (y / 2) y).filter Nat.Prime, ArithmeticFunction.vonMangoldt k ≤
      (((Finset.Ioc (y / 2) y).filter Nat.Prime).card : ℝ) * Real.log (y : ℝ) := by
    calc ∑ k ∈ (Finset.Ioc (y / 2) y).filter Nat.Prime, ArithmeticFunction.vonMangoldt k
        ≤ ∑ _k ∈ (Finset.Ioc (y / 2) y).filter Nat.Prime, Real.log (y : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
          exact le_trans ArithmeticFunction.vonMangoldt_le_log
            (Real.log_le_log (by exact_mod_cast hp.2.pos) (by exact_mod_cast hp.1.2))
      _ = (((Finset.Ioc (y / 2) y).filter Nat.Prime).card : ℝ) * Real.log (y : ℝ) := by simp
  have hNonPr_le :
      ∑ k ∈ (Finset.Ioc (y / 2) y).filter (fun k => ¬ Nat.Prime k),
        ArithmeticFunction.vonMangoldt k ≤
      6 * Real.sqrt (y : ℝ) * (Real.log (2 * (y : ℝ))) ^ 2 := by
    have hsub :
        ∑ k ∈ (Finset.Ioc (y / 2) y).filter (fun k => ¬ Nat.Prime k),
          ArithmeticFunction.vonMangoldt k ≤
        ∑ k ∈ (Finset.range (y + 1)).filter (fun k => ¬ Nat.Prime k),
          ArithmeticFunction.vonMangoldt k := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hk ⊢
        exact ⟨by omega, hk.2⟩
      · intro k _ _
        exact ArithmeticFunction.vonMangoldt_nonneg
    have hlog_y_le : Real.log (y : ℝ) ≤ Real.log (2 * (y : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog_y_nn : 0 ≤ Real.log (y : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ y))
    have hsq_le : (Real.log (y : ℝ)) ^ 2 ≤ (Real.log (2 * (y : ℝ))) ^ 2 := by nlinarith
    calc ∑ k ∈ (Finset.Ioc (y / 2) y).filter (fun k => ¬ Nat.Prime k),
          ArithmeticFunction.vonMangoldt k
        ≤ 6 * Real.sqrt (y : ℝ) * (Real.log (y : ℝ)) ^ 2 :=
          le_trans hsub (sum_vonMangoldt_nonprime_le (by omega))
      _ ≤ 6 * Real.sqrt (y : ℝ) * (Real.log (2 * (y : ℝ))) ^ 2 := by
          exact mul_le_mul_of_nonneg_left hsq_le (by positivity)
  linarith

/-- The prime factors of a product of a finite set of primes is that exact set. -/
private lemma primeFactors_prod_primes (A : Finset ℕ) (hA : ∀ p ∈ A, Nat.Prime p) :
    (∏ p ∈ A, p).primeFactors = A := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp_prime : Nat.Prime p := hA p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, Nat.Prime q := fun q hq => hA q (Finset.mem_insert_of_mem hq)
    have hprod_ne : (∏ q ∈ s, q) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro q hq
      exact (hs_prime q hq).ne_zero
    rw [Finset.prod_insert hp, Nat.primeFactors_mul hp_prime.ne_zero hprod_ne,
      hp_prime.primeFactors, ih hs_prime, Finset.singleton_union]

/-- Totient of a product of distinct primes. -/
private lemma totient_prod_primes (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p) :
    Nat.totient (∏ p ∈ T, p) = ∏ p ∈ T, (p - 1) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp_prime : Nat.Prime p := hT p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, Nat.Prime q := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hne : p ≠ q := fun h => hp (h ▸ hq)
      exact (Nat.coprime_primes hp_prime (hs_prime q hq)).mpr hne
    rw [Finset.prod_insert hp, Nat.totient_mul hcop, Nat.totient_prime hp_prime,
      ih hs_prime, Finset.prod_insert hp]

/-- Each positive totient fiber `{n : ℕ // Nat.totient n = m}` is finite. -/
private lemma finite_totient_fiber {m : ℕ} (hm : 1 ≤ m) :
    Finite {n : ℕ // Nat.totient n = m} := by
  classical
  -- Every n with φ(n) = m satisfies n ≠ 0 and every prime power p^e ∣ n has p ≤ m + 1 and e ≤ m + 1.
  let B := ∏ p ∈ Finset.Icc 1 (m + 1), p ^ (m + 1)
  have hle : ∀ n : ℕ, Nat.totient n = m → n ≤ B := by
    intro n hn
    have hn0 : n ≠ 0 := by
      intro h0
      subst h0
      simp at hn
      omega
    have hfac := Nat.prod_factorization_pow_eq_self hn0
    rw [← hfac, Finsupp.prod]
    have hsub : n.factorization.support ⊆ Finset.Icc 1 (m + 1) := by
      intro p hp
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
      obtain ⟨hp_prime, hp_dvd, _⟩ := hp
      have htot_dvd : p - 1 ∣ m := by
        rw [← hn]
        have h1 : Nat.totient p ∣ Nat.totient n := Nat.totient_dvd_of_dvd hp_dvd
        rwa [Nat.totient_prime hp_prime] at h1
      have hp1_le : p - 1 ≤ m := Nat.le_of_dvd (by omega) htot_dvd
      exact Finset.mem_Icc.mpr ⟨hp_prime.pos, by omega⟩
    calc ∏ p ∈ n.factorization.support, p ^ n.factorization p
        ≤ ∏ p ∈ n.factorization.support, p ^ (m + 1) := by
          apply Finset.prod_le_prod
          intro p hp
          rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
          obtain ⟨hp_prime, hp_dvd, hn0'⟩ := hp
          have he_pos : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (by
            rw [← Finsupp.mem_support_iff, Nat.support_factorization]
            exact Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, hn0'⟩)
          have hpow_dvd : p ^ (n.factorization p) ∣ n := Nat.ordProj_dvd n p
          have htot_dvd : Nat.totient (p ^ (n.factorization p)) ∣ m := by
            rw [← hn]
            exact Nat.totient_dvd_of_dvd hpow_dvd
          rw [Nat.totient_prime_pow hp_prime he_pos] at htot_dvd
          have hle_m : p ^ (n.factorization p - 1) ≤ m :=
            Nat.le_of_dvd (by omega) (dvd_trans (dvd_mul_right _ _) htot_dvd)
          have he_lt : n.factorization p - 1 ≤ m := by
            have : n.factorization p - 1 < p ^ (n.factorization p - 1) :=
              Nat.lt_pow_self hp_prime.one_lt
            omega
          exact Nat.pow_le_pow_right hp_prime.pos (by omega)
      _ ≤ ∏ p ∈ Finset.Icc 1 (m + 1), p ^ (m + 1) := by
          apply Finset.prod_le_prod_of_subset_of_one_le hsub
          intro p hp _
          have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
          exact Nat.one_le_pow _ _ hp1
  apply Finite.of_injective (fun x : {n : ℕ // Nat.totient n = m} =>
    (⟨x.1, Nat.lt_succ_of_le (hle x.1 x.2)⟩ : Fin (B + 1)))
  intro x y hxy
  exact Subtype.ext (congrArg Fin.val hxy)

/-- Elementary lower bound on binomial coefficients: `(N - s) ^ s ≤ s ^ s * Nat.choose N s`. -/
private lemma pow_le_pow_mul_choose (N s : ℕ) (hs : s ≤ N) :
    (N - s) ^ s ≤ s ^ s * Nat.choose N s := by
  have h1 : N.descFactorial s = Nat.choose N s * s.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  have h2 : (N - s) ^ s ≤ N.descFactorial s := by
    clear h1
    induction s generalizing N with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ]
      have hk : k ≤ N := by omega
      have hsub : N - (k + 1) ≤ N - k := by omega
      have hfactor : N - (k + 1) ≤ N - k := hsub
      calc (N - (k + 1)) ^ (k + 1)
          = (N - (k + 1)) * (N - (k + 1)) ^ k := by ring
        _ ≤ (N - k) * (N - k) ^ k :=
            Nat.mul_le_mul hfactor (Nat.pow_le_pow_left hsub k)
        _ ≤ (N - k) * N.descFactorial k := Nat.mul_le_mul_left _ (ih N hk)
  have h3 : s.factorial ≤ s ^ s := Nat.factorial_le_pow s
  calc (N - s) ^ s
      ≤ N.descFactorial s := h2
    _ = Nat.choose N s * s.factorial := h1
    _ ≤ Nat.choose N s * s ^ s := Nat.mul_le_mul_left _ h3
    _ = s ^ s * Nat.choose N s := mul_comm _ _

/-- Finset pigeonhole: if `f` maps `A` into nonempty `B`, some fiber has card `* B.card ≥ A.card`. -/
private lemma exists_fiber_mul_ge {α β : Type*} [DecidableEq β]
    (A : Finset α) (B : Finset β) (hB : B.Nonempty) (f : α → β)
    (hmap : ∀ a ∈ A, f a ∈ B) :
    ∃ b ∈ B, A.card ≤ (A.filter (fun a => f a = b)).card * B.card := by
  classical
  have hsum : ∑ b ∈ B, (A.filter (fun a => f a = b)).card = A.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, ha, _⟩ => ha, fun ha => ⟨f a, hmap a ha, ha, rfl⟩⟩
    · intro b₁ _ b₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      simp only [Finset.mem_filter] at ha1 ha2
      exact hne (ha1.2.symm.trans ha2.2)
  by_contra hcontra
  push Not at hcontra
  have hlt : ∑ b ∈ B, (A.filter (fun a => f a = b)).card * B.card <
      ∑ _b ∈ B, A.card := Finset.sum_lt_sum_of_nonempty hB hcontra
  rw [← Finset.sum_mul, hsum, Finset.sum_const, smul_eq_mul, mul_comm] at hlt
  exact lt_irrefl _ hlt

/-- Asymptotic threshold where all log-vs-power inequalities hold. -/
private lemma exists_large_threshold (C : ℝ) (hC : 0 < C) :
    ∃ Y0 : ℕ, ∀ y : ℕ, Y0 ≤ y →
      ((2 * C + 6) * Real.sqrt (y : ℝ) * (Real.log (2 * (y : ℝ))) ^ 2 ≤ (y : ℝ) / 4 ∧
      (C + 6) * ((y : ℝ) ^ 5) * (Real.log (2 * (y : ℝ) ^ 14)) ^ 2 ≤ (y : ℝ) ^ 6 / 2) ∧
      ((16 : ℝ) * Real.log (y : ℝ) ≤ (y : ℝ) ∧
      (10 ^ 10 : ℝ) * (Real.log (y : ℝ)) ^ 5 ≤ (y : ℝ)) ∧
      100 ≤ y := by
  have h_ev1 : ∀ᶠ y : ℕ in atTop,
      (2 * C + 6) * Real.sqrt (y : ℝ) * (Real.log (2 * (y : ℝ))) ^ 2 ≤ (y : ℝ) / 4 := by
    have hlo : (fun x : ℝ => (Real.log (2 * x)) ^ 2) =o[atTop] (fun x : ℝ => x ^ ((1 : ℝ) / 2)) := by
      have h1 : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ ((1 : ℝ) / 4)) :=
        isLittleO_log_rpow_atTop (by norm_num)
      have h2 := h1.comp_tendsto (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id)
      have h3 := h2.mul h2
      have h4 : (fun x : ℝ => (2 * x) ^ ((1 : ℝ) / 4) * (2 * x) ^ ((1 : ℝ) / 4)) =O[atTop]
          (fun x : ℝ => x ^ ((1 : ℝ) / 2)) := by
        refine Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ ((1 : ℝ) / 2)) ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2 * x)]
        norm_num
        rw [Real.mul_rpow (by norm_num) (by linarith)]
      have h5 := h3.trans_isBigO h4
      simpa [sq] using h5
    have hmul : (fun x : ℝ => (2 * C + 6) * Real.sqrt x * (Real.log (2 * x)) ^ 2) =o[atTop]
        (fun x : ℝ => x) := by
      have hconst := hlo.const_mul_left (2 * C + 6)
      have hsq : (fun x : ℝ => Real.sqrt x) =O[atTop] (fun x : ℝ => x ^ ((1 : ℝ) / 2)) := by
        refine Asymptotics.IsBigO.of_bound 1 ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
        rw [Real.sqrt_eq_rpow, one_mul]
      have := hsq.mul_isLittleO hconst
      have heq : (fun x : ℝ => Real.sqrt x * ((2 * C + 6) * (Real.log (2 * x)) ^ 2)) =
          (fun x : ℝ => (2 * C + 6) * Real.sqrt x * (Real.log (2 * x)) ^ 2) := by
        ext x; ring
      rw [heq] at this
      refine this.trans_isBigO (Asymptotics.IsBigO.of_bound 1 ?_)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
      rw [← Real.rpow_add (by positivity)]
      norm_num
    have hbound := hmul.bound (by norm_num : (0 : ℝ) < 1 / 4)
    have hnat : ∀ᶠ y : ℕ in atTop,
        ‖(2 * C + 6) * Real.sqrt (y : ℝ) * (Real.log (2 * (y : ℝ))) ^ 2‖ ≤
        1 / 4 * ‖(y : ℝ)‖ := tendsto_natCast_atTop_atTop.eventually hbound
    filter_upwards [hnat, eventually_ge_atTop (1 : ℕ)] with y hy hy1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hy
    linarith
  have h_ev2 : ∀ᶠ y : ℕ in atTop,
      (C + 6) * ((y : ℝ) ^ 5) * (Real.log (2 * (y : ℝ) ^ 14)) ^ 2 ≤ (y : ℝ) ^ 6 / 2 := by
    have h1 : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ ((1 : ℝ) / 4)) :=
      isLittleO_log_rpow_atTop (by norm_num)
    have hlog14 : (fun x : ℝ => Real.log (2 * x ^ (14 : ℕ))) =O[atTop] (fun x : ℝ => Real.log x) := by
      refine Asymptotics.IsBigO.of_bound 16 ?_
      filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
      have hlogx : 1 ≤ Real.log x := by
        have he : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (le_trans he hx)
      have hx14 : (1 : ℝ) ≤ x ^ (14 : ℕ) := one_le_pow₀ (by linarith)
      rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
        Real.norm_of_nonneg (by linarith)]
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9; linarith
      push_cast
      linarith
    have hsq := (hlog14.trans_isLittleO h1).mul (hlog14.trans_isLittleO h1)
    have hbig : (fun x : ℝ => x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4)) =O[atTop] (fun x : ℝ => x) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
      rw [← Real.rpow_add (by linarith : (0 : ℝ) < x)]
      calc x ^ ((1 : ℝ) / 4 + (1 : ℝ) / 4) ≤ x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
        _ = x := Real.rpow_one x
    have hlo : (fun x : ℝ => (C + 6) * (Real.log (2 * x ^ (14 : ℕ))) ^ 2) =o[atTop]
        (fun x : ℝ => x) := by
      have h3 := (hsq.const_mul_left (C + 6)).trans_isBigO hbig
      simpa [sq] using h3
    have hbound := hlo.bound (by norm_num : (0 : ℝ) < 1 / 2)
    have hnat : ∀ᶠ y : ℕ in atTop,
        ‖(C + 6) * (Real.log (2 * (y : ℝ) ^ (14 : ℕ))) ^ 2‖ ≤
        1 / 2 * ‖(y : ℝ)‖ := tendsto_natCast_atTop_atTop.eventually hbound
    filter_upwards [hnat, eventually_ge_atTop (1 : ℕ)] with y hy hy1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hy
    have hy5 : 0 ≤ (y : ℝ) ^ 5 := by positivity
    have := mul_le_mul_of_nonneg_left hy hy5
    linarith [show (y : ℝ) ^ 5 * ((C + 6) * Real.log (2 * (y : ℝ) ^ 14) ^ 2) =
      (C + 6) * (y : ℝ) ^ 5 * Real.log (2 * (y : ℝ) ^ 14) ^ 2 by ring,
      show (y : ℝ) ^ 5 * (1 / 2 * (y : ℝ)) = (y : ℝ) ^ 6 / 2 by ring]
  have h_ev3 : ∀ᶠ y : ℕ in atTop,
      (16 : ℝ) * Real.log (y : ℝ) ≤ (y : ℝ) ∧
      (10 ^ 10 : ℝ) * (Real.log (y : ℝ)) ^ 5 ≤ (y : ℝ) := by
    have h1 : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ ((1 : ℝ) / 6)) :=
      isLittleO_log_rpow_atTop (by norm_num)
    have h5 : (fun x : ℝ => (Real.log x) ^ 5) =o[atTop] (fun x : ℝ => x) := by
      have hp : (fun x : ℝ => (Real.log x) ^ 5) =o[atTop] (fun x : ℝ => (x ^ ((1 : ℝ) / 6)) ^ 5) := by
        simpa [pow_succ, pow_zero] using (((h1.mul h1).mul h1).mul h1).mul h1
      refine hp.trans_isBigO (Asymptotics.IsBigO.of_bound 1 ?_)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
      rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 6)) 5, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ x)]
      have hexp : (1 : ℝ) / 6 * (5 : ℕ) ≤ 1 := by norm_num
      calc x ^ ((1 : ℝ) / 6 * (5 : ℕ)) ≤ x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hx hexp
        _ = x := Real.rpow_one x
    have hb1 : ∀ᶠ y : ℕ in atTop,
        ‖Real.log (y : ℝ)‖ ≤ 1 / 16 * ‖(y : ℝ) ^ (1 : ℝ)‖ :=
      tendsto_natCast_atTop_atTop.eventually
        ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).bound
          (by norm_num : (0 : ℝ) < 1 / 16))
    have hb5 : ∀ᶠ y : ℕ in atTop,
        ‖(Real.log (y : ℝ)) ^ 5‖ ≤ 1 / 10 ^ 10 * ‖(y : ℝ)‖ :=
      tendsto_natCast_atTop_atTop.eventually
        (h5.bound (by norm_num : (0 : ℝ) < 1 / 10 ^ 10))
    filter_upwards [hb1, hb5, eventually_ge_atTop (3 : ℕ)] with y hy1 hy5 hy3
    rw [Real.rpow_one] at hy1
    have hln : 0 ≤ Real.log (y : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ y))
    rw [Real.norm_of_nonneg hln, Real.norm_of_nonneg (by positivity)] at hy1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hy5
    exact ⟨by linarith, by linarith⟩
  have h_ev := (h_ev1.and h_ev2).and (h_ev3.and (eventually_ge_atTop (100 : ℕ)))
  rw [Filter.eventually_atTop] at h_ev
  exact h_ev

/-- Step 5: From `≥ 2 * y^3` primes `p ≤ y^10` with `p - 1 = k0 * ∏_{q ∈ Ap p} q` (`Ap p ⊆ Q`),
build a single totient value `m ≥ max M0 1` with at least `m^(1/20)` preimages. -/
private lemma step5_pigeonhole
    (y M0 k0 : ℕ) (Q P : Finset ℕ) (Ap : ℕ → Finset ℕ)
    (hy_M0 : M0 ≤ y) (hy100 : 100 ≤ y) (hk0_pos : 1 ≤ k0)
    (hQ_card_le : Q.card ≤ y) (hP_card : 2 * y ^ 3 ≤ P.card)
    (hP_info : ∀ p ∈ P, Nat.Prime p ∧ p ≤ y ^ 10 ∧ Ap p ⊆ Q ∧
      2 ≤ ∏ q ∈ Ap p, q ∧ p - 1 = k0 * ∏ q ∈ Ap p, q) :
    ∃ m : ℕ, M0 ≤ m ∧ 1 ≤ m ∧
      ((m : ℝ) ^ ((1 : ℝ) / 20)) ≤ (Nat.card {n : ℕ // Nat.totient n = m} : ℝ) := by
  classical
  have hyR_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have hy_le_y3 : y ≤ y ^ 3 := by
    have h1 : 1 ≤ y ^ 2 := Nat.one_le_pow 2 y (by omega)
    calc y = y * 1 := by ring
      _ ≤ y * y ^ 2 := Nat.mul_le_mul_left y h1
      _ = y ^ 3 := by ring
  have hy_le_P : y ≤ P.card := by omega
  let Ts := P.powersetCard y
  let totVal : Finset ℕ → ℕ := fun T => ∏ p ∈ T, (p - 1)
  let Φ : (Q → Fin (y + 1)) → ℕ := fun f => k0 ^ y * ∏ q : Q, (q : ℕ) ^ (f q : ℕ)
  let B2 := Finset.univ.image Φ
  have hTs_map : ∀ T ∈ Ts, totVal T ∈ B2 := by
    intro T hT
    have hT' := Finset.mem_powersetCard.mp hT
    let f : Q → Fin (y + 1) := fun q =>
      ⟨(T.filter (fun p => (q : ℕ) ∈ Ap p)).card,
        Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) hT'.2.le)⟩
    rw [Finset.mem_image]
    refine ⟨f, Finset.mem_univ f, ?_⟩
    dsimp only [Φ, totVal]
    have h1 : ∏ p ∈ T, (p - 1) = ∏ p ∈ T, (k0 * ∏ q ∈ Ap p, q) := by
      apply Finset.prod_congr rfl
      intro p hp
      exact (hP_info p (hT'.1 hp)).2.2.2.2
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const, hT'.2]
    congr 1
    have h2 : ∏ p ∈ T, ∏ q ∈ Ap p, q =
        ∏ p ∈ T, ∏ q ∈ Q, (if q ∈ Ap p then q else 1) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hsub : Ap p ⊆ Q := (hP_info p (hT'.1 hp)).2.2.1
      rw [← Finset.prod_filter]
      congr 1
      ext q
      simp only [Finset.mem_filter]
      exact ⟨fun hq => ⟨hsub hq, hq⟩, fun h => h.2⟩
    rw [h2, Finset.prod_comm]
    rw [← Finset.prod_attach Q]
    rw [Finset.univ_eq_attach]
    apply Finset.prod_congr rfl
    intro q _
    rw [← Finset.prod_filter, Finset.prod_const]
  have hB2_ne : B2.Nonempty := ⟨Φ (fun _ => ⟨0, by omega⟩),
    Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  have hB2_card : B2.card ≤ (y + 1) ^ y := by
    calc B2.card ≤ (Finset.univ : Finset (Q → Fin (y + 1))).card := Finset.card_image_le
      _ = Fintype.card (Q → Fin (y + 1)) := Finset.card_univ
      _ = (y + 1) ^ Q.card := by simp [Fintype.card_pi]
      _ ≤ (y + 1) ^ y := Nat.pow_le_pow_right (by omega) hQ_card_le
  obtain ⟨m, _, hm_fib⟩ := exists_fiber_mul_ge Ts B2 hB2_ne totVal hTs_map
  let Fib2 := Ts.filter (fun T => totVal T = m)
  have hTs_card_lb : y ^ (2 * y) ≤ Ts.card := by
    have hch := pow_le_pow_mul_choose P.card y hy_le_P
    have hsub : y ^ 3 ≤ P.card - y := by omega
    have hpow : (y ^ 3) ^ y ≤ (P.card - y) ^ y := Nat.pow_le_pow_left hsub y
    have hts : Ts.card = Nat.choose P.card y := Finset.card_powersetCard y P
    rw [hts]
    have hmul : y ^ y * y ^ (2 * y) ≤ y ^ y * Nat.choose P.card y := by
      calc y ^ y * y ^ (2 * y) = y ^ (3 * y) := by rw [← pow_add]; ring_nf
        _ = (y ^ 3) ^ y := by rw [← pow_mul]
        _ ≤ (P.card - y) ^ y := hpow
        _ ≤ y ^ y * Nat.choose P.card y := hch
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega))
  have hFib2_pos : 0 < Fib2.card := by
    by_contra h0
    have hcard0 : Fib2.card = 0 := by omega
    have hts0 : Ts.card = 0 := by
      have := hm_fib
      change Ts.card ≤ Fib2.card * B2.card at this
      rw [hcard0, zero_mul] at this
      omega
    have hpos : 0 < y ^ (2 * y) := Nat.pow_pos (by omega)
    omega
  obtain ⟨T0, hT0⟩ := Finset.card_pos.mp hFib2_pos
  have hT0_mem : T0 ∈ Ts := (Finset.mem_filter.mp hT0).1
  have hT0_eq : totVal T0 = m := (Finset.mem_filter.mp hT0).2
  have hT0' := Finset.mem_powersetCard.mp hT0_mem
  have hm_lb_pow2 : 2 ^ y ≤ m := by
    rw [← hT0_eq]
    calc 2 ^ y = ∏ _p ∈ T0, (2 : ℕ) := by rw [Finset.prod_const, hT0'.2]
      _ ≤ ∏ p ∈ T0, (p - 1) := by
          apply Finset.prod_le_prod
          intro p hp
          obtain ⟨_, _, _, hd2, heq⟩ := hP_info p (hT0'.1 hp)
          have : 2 ≤ k0 * ∏ q ∈ Ap p, q := by nlinarith
          omega
  have hm_ge_M0 : M0 ≤ m := by
    have : y < 2 ^ y := Nat.lt_two_pow_self
    omega
  have hm_ge_1 : 1 ≤ m := by
    have : 1 ≤ 2 ^ y := Nat.one_le_pow y 2 (by omega)
    omega
  have hm_ub : m ≤ y ^ (10 * y) := by
    rw [← hT0_eq]
    calc ∏ p ∈ T0, (p - 1) ≤ ∏ _p ∈ T0, (y ^ 10) := by
          apply Finset.prod_le_prod
          intro p hp
          have hleX := (hP_info p (hT0'.1 hp)).2.1
          omega
      _ = (y ^ 10) ^ y := by rw [Finset.prod_const, hT0'.2]
      _ = y ^ (10 * y) := by rw [← pow_mul]
  have : Finite {n : ℕ // Nat.totient n = m} := finite_totient_fiber hm_ge_1
  have hcard_le_natcard : Fib2.card ≤ Nat.card {n : ℕ // Nat.totient n = m} := by
    let g : Fib2 → {n : ℕ // Nat.totient n = m} := fun ⟨T, hT⟩ =>
      ⟨∏ p ∈ T, p, by
        have hTmem := Finset.mem_filter.mp hT
        have hTsub := (Finset.mem_powersetCard.mp hTmem.1).1
        rw [totient_prod_primes T (fun p hp => (hP_info p (hTsub hp)).1)]
        exact hTmem.2⟩
    have hg_inj : Function.Injective g := by
      intro ⟨T1, hT1⟩ ⟨T2, hT2⟩ h12
      have hprod_eq : ∏ p ∈ T1, p = ∏ p ∈ T2, p := congrArg Subtype.val h12
      have hT1sub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT1).1).1
      have hT2sub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT2).1).1
      have h1 := primeFactors_prod_primes T1 (fun p hp => (hP_info p (hT1sub hp)).1)
      have h2 := primeFactors_prod_primes T2 (fun p hp => (hP_info p (hT2sub hp)).1)
      apply Subtype.ext
      dsimp only
      rw [← h1, ← h2, hprod_eq]
    have hle := Nat.card_le_card_of_injective g hg_inj
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hle
    exact hle
  refine ⟨m, hm_ge_M0, hm_ge_1, ?_⟩
  have hFib2_R : ((y : ℝ) / 2) ^ y ≤ (Fib2.card : ℝ) := by
    have hmul1 : (y : ℝ) ^ (2 * y) ≤ (Fib2.card : ℝ) * ((y : ℝ) + 1) ^ y := by
      have h1' : y ^ (2 * y) ≤ Fib2.card * (y + 1) ^ y :=
        le_trans hTs_card_lb (le_trans hm_fib (Nat.mul_le_mul_left _ hB2_card))
      exact_mod_cast h1'
    have hy1R : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 1 ≤ y)
    have hy1_le : ((y : ℝ) + 1) ^ y ≤ (2 * (y : ℝ)) ^ y :=
      pow_le_pow_left₀ (by positivity) (by linarith) y
    have hmul2 : (y : ℝ) ^ (2 * y) ≤ (Fib2.card : ℝ) * (2 * (y : ℝ)) ^ y :=
      le_trans hmul1 (mul_le_mul_of_nonneg_left hy1_le (by positivity))
    have hmul3 : ((y : ℝ) / 2) ^ y * (2 * (y : ℝ)) ^ y = (y : ℝ) ^ (2 * y) := by
      rw [← mul_pow, show (y : ℝ) / 2 * (2 * (y : ℝ)) = (y : ℝ) ^ 2 by ring, ← pow_mul]
    rw [← hmul3] at hmul2
    exact le_of_mul_le_mul_right hmul2 (by positivity)
  have hhalf_pow : (y : ℝ) ^ ((y : ℝ) / 2) ≤ ((y : ℝ) / 2) ^ y := by
    have hbase : (y : ℝ) ^ ((1 : ℝ) / 2) ≤ (y : ℝ) / 2 := by
      rw [← Real.sqrt_eq_rpow]
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hy100R : (100 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy100
      nlinarith
    have hpow := pow_le_pow_left₀ (by positivity) hbase y
    rw [← Real.rpow_natCast ((y : ℝ) ^ ((1 : ℝ) / 2)) y, ← Real.rpow_mul hyR_pos.le] at hpow
    convert hpow using 2
    ring
  have hm_rpow : (m : ℝ) ^ ((1 : ℝ) / 20) ≤ (y : ℝ) ^ ((y : ℝ) / 2) := by
    have hm_ubR : (m : ℝ) ≤ (y : ℝ) ^ (10 * y) := by exact_mod_cast hm_ub
    calc (m : ℝ) ^ ((1 : ℝ) / 20)
        ≤ ((y : ℝ) ^ (10 * y)) ^ ((1 : ℝ) / 20) :=
          Real.rpow_le_rpow (by positivity) hm_ubR (by norm_num)
      _ = (y : ℝ) ^ (((10 * y : ℕ) : ℝ) * ((1 : ℝ) / 20)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hyR_pos.le]
      _ = (y : ℝ) ^ ((y : ℝ) / 2) := by
          congr 1; push_cast; ring
  have hnc_R : (Fib2.card : ℝ) ≤ (Nat.card {n : ℕ // Nat.totient n = m} : ℝ) := by
    exact_mod_cast hcard_le_natcard
  linarith

/-- Main deduction of Erdős (1935) from a GRH-strength AP prime estimate. -/
private theorem erdos1935_of_grh_ap
    (hAP_ex : ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2) :
    (letI := Classical.propDecidable;
    ∃ c : ℝ, 0 < c ∧
      ∀ M0 : ℕ, ∃ m : ℕ, M0 ≤ m ∧ 1 ≤ m ∧
        ((m : ℝ) ^ c) ≤ (Nat.card {n : ℕ // Nat.totient n = m} : ℝ)) := by
  classical
  obtain ⟨C, hC, hAP⟩ := hAP_ex
  refine ⟨(1 : ℝ) / 20, by norm_num, ?_⟩
  obtain ⟨Y0, hY0⟩ := exists_large_threshold C hC
  intro M0
  let y := max M0 Y0
  have hy_ge_M0 : M0 ≤ y := le_max_left _ _
  have hy_ge_Y0 : Y0 ≤ y := le_max_right _ _
  obtain ⟨⟨h1, h2⟩, ⟨⟨h3a, h3b⟩, hy100⟩⟩ := hY0 y hy_ge_Y0
  have hyR_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have hlog_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  -- Step 1: Q = primes in (y/2, y]
  let Q := (Finset.Ioc (y / 2) y).filter Nat.Prime
  have hQ_primes : ∀ q ∈ Q, Nat.Prime q := fun q hq => (Finset.mem_filter.mp hq).2
  have hQ_card_le : Q.card ≤ y := by
    calc Q.card ≤ (Finset.Ioc (y / 2) y).card := Finset.card_filter_le _ _
      _ = y - y / 2 := Nat.card_Ioc _ _
      _ ≤ y := Nat.sub_le _ _
  have hQ_card_lb : (y : ℝ) / (4 * Real.log (y : ℝ)) ≤ (Q.card : ℝ) := by
    have hdy := dyadic_primes_lower hC hAP (by omega : 6 ≤ y)
    have hstep : (y : ℝ) / 4 ≤ (Q.card : ℝ) * Real.log (y : ℝ) := by linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hQ_ge_4 : 4 ≤ Q.card := by
    have : (4 : ℝ) ≤ (Q.card : ℝ) := by
      have hdiv : (4 : ℝ) ≤ (y : ℝ) / (4 * Real.log (y : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    exact_mod_cast this
  -- Step 2: D = products of 4 distinct primes from Q
  let F4 := Q.powersetCard 4
  let prod4 : Finset ℕ → ℕ := fun A => ∏ q ∈ A, q
  let D := F4.image prod4
  have hprod4_inj : Set.InjOn prod4 (F4 : Set (Finset ℕ)) := by
    intro A hA B hB hAB
    have hA' := Finset.mem_powersetCard.mp hA
    have hB' := Finset.mem_powersetCard.mp hB
    have h1 := primeFactors_prod_primes A (fun q hq => hQ_primes q (hA'.1 hq))
    have h2 := primeFactors_prod_primes B (fun q hq => hQ_primes q (hB'.1 hq))
    dsimp only [prod4] at hAB
    rw [← h1, ← h2, hAB]
  have hD_card : D.card = Nat.choose Q.card 4 := by
    rw [Finset.card_image_of_injOn hprod4_inj, Finset.card_powersetCard]
  have hD_card_lb : (y : ℝ) ^ 4 / (2 * 10 ^ 6 * (Real.log (y : ℝ)) ^ 4) ≤ (D.card : ℝ) := by
    have hch : (Q.card - 4) ^ 4 ≤ 4 ^ 4 * Nat.choose Q.card 4 :=
      pow_le_pow_mul_choose Q.card 4 hQ_ge_4
    have hchR : ((Q.card : ℝ) - 4) ^ 4 ≤ 256 * (D.card : ℝ) := by
      rw [hD_card]
      have hcast : ((Q.card - 4 : ℕ) : ℝ) = (Q.card : ℝ) - 4 := Nat.cast_sub hQ_ge_4
      have hch' : ((Q.card - 4 : ℕ) : ℝ) ^ 4 ≤ (4 : ℝ) ^ 4 * (Nat.choose Q.card 4 : ℝ) := by
        exact_mod_cast hch
      rw [hcast] at hch'
      linarith
    have hQhalf : (y : ℝ) / (8 * Real.log (y : ℝ)) ≤ (Q.card : ℝ) - 4 := by
      have hlog1 : 1 ≤ Real.log (y : ℝ) := by
        have he : Real.exp 1 ≤ (100 : ℝ) := le_trans Real.exp_one_lt_d9.le (by norm_num)
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
          (le_trans he (by exact_mod_cast hy100))
      have h32 : 32 * Real.log (y : ℝ) ≤ (y : ℝ) := by
        have : Real.log (y : ℝ) ≤ (Real.log (y : ℝ)) ^ 5 := by
          calc Real.log (y : ℝ) = Real.log (y : ℝ) * 1 := by ring
            _ ≤ Real.log (y : ℝ) * (Real.log (y : ℝ)) ^ 4 := by
              apply mul_le_mul_of_nonneg_left (one_le_pow₀ hlog1) (by linarith)
            _ = (Real.log (y : ℝ)) ^ 5 := by ring
        nlinarith
      have h4_le : (4 : ℝ) ≤ (y : ℝ) / (8 * Real.log (y : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hsplit : (y : ℝ) / (4 * Real.log (y : ℝ)) =
          (y : ℝ) / (8 * Real.log (y : ℝ)) + (y : ℝ) / (8 * Real.log (y : ℝ)) := by ring
      linarith
    have hpow4 : ((y : ℝ) / (8 * Real.log (y : ℝ))) ^ 4 ≤ ((Q.card : ℝ) - 4) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hQhalf 4
    have hcalc : ((y : ℝ) / (8 * Real.log (y : ℝ))) ^ 4 =
        (y : ℝ) ^ 4 / (4096 * (Real.log (y : ℝ)) ^ 4) := by
      rw [div_pow, mul_pow]
      norm_num
    rw [hcalc] at hpow4
    have hD1 : (y : ℝ) ^ 4 / (1048576 * (Real.log (y : ℝ)) ^ 4) ≤ (D.card : ℝ) := by
      have : (y : ℝ) ^ 4 / (4096 * (Real.log (y : ℝ)) ^ 4) ≤ 256 * (D.card : ℝ) :=
        le_trans hpow4 hchR
      have hdiv := div_le_div_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 256)
      have h1' : (y : ℝ) ^ 4 / (4096 * (Real.log (y : ℝ)) ^ 4) / 256 =
          (y : ℝ) ^ 4 / (1048576 * (Real.log (y : ℝ)) ^ 4) := by ring
      have h2' : 256 * (D.card : ℝ) / 256 = (D.card : ℝ) := by ring
      linarith
    have hD2 : (y : ℝ) ^ 4 / (2 * 10 ^ 6 * (Real.log (y : ℝ)) ^ 4) ≤
        (y : ℝ) ^ 4 / (1048576 * (Real.log (y : ℝ)) ^ 4) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have h4pos : 0 < (Real.log (y : ℝ)) ^ 4 := by positivity
      nlinarith
    exact le_trans hD2 hD1
  -- Bounds on each d ∈ D
  have hD_bounds : ∀ d ∈ D, (y : ℝ) ^ 4 / 16 < (d : ℝ) ∧ (d : ℝ) ≤ (y : ℝ) ^ 4 ∧ 2 ≤ d := by
    intro d hd
    rw [Finset.mem_image] at hd
    obtain ⟨A, hA, rfl⟩ := hd
    have hA' := Finset.mem_powersetCard.mp hA
    have hlower_nat : (y / 2 + 1) ^ 4 ≤ ∏ q ∈ A, q := by
      calc (y / 2 + 1) ^ 4 = ∏ _q ∈ A, (y / 2 + 1) := by rw [Finset.prod_const, hA'.2]
        _ ≤ ∏ q ∈ A, q := by
            apply Finset.prod_le_prod
            intro q hq
            have hq' := Finset.mem_Ioc.mp (Finset.mem_filter.mp (hA'.1 hq)).1
            omega
    have hupper_nat : ∏ q ∈ A, q ≤ y ^ 4 := by
      calc ∏ q ∈ A, q ≤ ∏ _q ∈ A, y := by
            apply Finset.prod_le_prod
            intro q hq
            exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hA'.1 hq)).1).2
        _ = y ^ 4 := by rw [Finset.prod_const, hA'.2]
    have hlower : (y : ℝ) ^ 4 / 16 < ((∏ q ∈ A, q : ℕ) : ℝ) := by
      have h1 : (y : ℝ) / 2 < ((y / 2 + 1 : ℕ) : ℝ) := by
        have : y < 2 * (y / 2 + 1) := by omega
        have hR : (y : ℝ) < 2 * ((y / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hpow : ((y : ℝ) / 2) ^ 4 < ((y / 2 + 1 : ℕ) : ℝ) ^ 4 :=
        pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
      have hcast_lo : ((y / 2 + 1 : ℕ) : ℝ) ^ 4 ≤ ((∏ q ∈ A, q : ℕ) : ℝ) := by
        exact_mod_cast hlower_nat
      have hpow16 : ((y : ℝ) / 2) ^ 4 = (y : ℝ) ^ 4 / 16 := by ring
      linarith
    have hupper : ((∏ q ∈ A, q : ℕ) : ℝ) ≤ (y : ℝ) ^ 4 := by exact_mod_cast hupper_nat
    have hd2 : 2 ≤ ∏ q ∈ A, q := by
      have : 2 ≤ (y / 2 + 1) ^ 4 := by
        have h1 : 2 ≤ y / 2 + 1 := by omega
        calc 2 ≤ 2 ^ 4 := by norm_num
          _ ≤ (y / 2 + 1) ^ 4 := Nat.pow_le_pow_left h1 4
      exact le_trans this hlower_nat
    exact ⟨hlower, hupper, hd2⟩
  -- Step 3: For each d ∈ D, count primes p ≤ X = y^10 with p % d = 1 % d
  let X : ℕ := y ^ 10
  have hX3 : 3 ≤ X := by
    have : 100 ≤ y := hy100
    have : 100 ^ 10 ≤ y ^ 10 := Nat.pow_le_pow_left this 10
    omega
  let Pd : ℕ → Finset ℕ := fun d =>
    (Finset.range (X + 1)).filter (fun p => Nat.Prime p ∧ p % d = 1 % d)
  have hPd_lb : ∀ d ∈ D, (y : ℝ) ^ 6 / (20 * Real.log (y : ℝ)) ≤ ((Pd d).card : ℝ) := by
    intro d hd
    obtain ⟨_, hd_le, hd2⟩ := hD_bounds d hd
    have hcop : Nat.Coprime 1 d := Nat.coprime_one_left d
    have hbase := prime_ap_card_lower hC hAP (by omega : 1 ≤ d) hcop hX3
    have hXR : (X : ℝ) = (y : ℝ) ^ 10 := by simp [X]
    have hsqrtX : Real.sqrt (X : ℝ) = (y : ℝ) ^ 5 := by
      rw [hXR, show (y : ℝ) ^ 10 = ((y : ℝ) ^ 5) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hX_div : (y : ℝ) ^ 6 ≤ (X : ℝ) / (d : ℝ) := by
      rw [hXR, le_div_iff₀ (by exact_mod_cast (by omega : 0 < d))]
      calc (y : ℝ) ^ 6 * (d : ℝ) ≤ (y : ℝ) ^ 6 * (y : ℝ) ^ 4 := by
            exact mul_le_mul_of_nonneg_left hd_le (by positivity)
        _ = (y : ℝ) ^ 10 := by ring
    have hlog_bound : Real.log (2 * (d : ℝ) * (X : ℝ)) ≤ Real.log (2 * (y : ℝ) ^ 14) := by
      apply Real.log_le_log (by positivity)
      rw [hXR]
      have : 2 * (d : ℝ) * (y : ℝ) ^ 10 ≤ 2 * (y : ℝ) ^ 4 * (y : ℝ) ^ 10 := by
        nlinarith [pow_nonneg hyR_pos.le 10]
      linarith [show 2 * (y : ℝ) ^ 4 * (y : ℝ) ^ 10 = 2 * (y : ℝ) ^ 14 by ring]
    have hlog_nn : 0 ≤ Real.log (2 * (d : ℝ) * (X : ℝ)) := by
      apply Real.log_nonneg
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
      nlinarith
    have hlog_sq : (Real.log (2 * (d : ℝ) * (X : ℝ))) ^ 2 ≤ (Real.log (2 * (y : ℝ) ^ 14)) ^ 2 := by
      nlinarith
    have herr : (C + 6) * Real.sqrt (X : ℝ) * (Real.log (2 * (d : ℝ) * (X : ℝ))) ^ 2 ≤
        (y : ℝ) ^ 6 / 2 := by
      rw [hsqrtX]
      calc (C + 6) * (y : ℝ) ^ 5 * (Real.log (2 * (d : ℝ) * (X : ℝ))) ^ 2
          ≤ (C + 6) * (y : ℝ) ^ 5 * (Real.log (2 * (y : ℝ) ^ 14)) ^ 2 := by
            exact mul_le_mul_of_nonneg_left hlog_sq (by positivity)
        _ ≤ (y : ℝ) ^ 6 / 2 := h2
    have hlogX : Real.log (X : ℝ) = 10 * Real.log (y : ℝ) := by
      rw [hXR, Real.log_pow]
      push_cast
      ring
    rw [hlogX] at hbase
    have hstep : (y : ℝ) ^ 6 / 2 ≤ ((Pd d).card : ℝ) * (10 * Real.log (y : ℝ)) := by
      change (y : ℝ) ^ 6 / 2 ≤
        (((Finset.range (X + 1)).filter (fun p => Nat.Prime p ∧ p % d = 1 % d)).card : ℝ) *
          (10 * Real.log (y : ℝ))
      linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- Step 4: Pigeonhole #1 over k = (p - 1) / d ∈ Icc 1 (16 * y^6)
  let Pairs := D.sigma Pd
  let K := Finset.Icc 1 (16 * y ^ 6)
  have hK_ne : K.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by
    have : 1 ≤ y ^ 6 := Nat.one_le_pow 6 y (by omega)
    omega⟩⟩
  have hK_card : K.card = 16 * y ^ 6 := by
    simp only [K, Nat.card_Icc]
    have : 1 ≤ y ^ 6 := Nat.one_le_pow 6 y (by omega)
    omega
  let quotOf : (d : ℕ) × ℕ → ℕ := fun x => (x.2 - 1) / x.1
  have hPairs_map : ∀ x ∈ Pairs, quotOf x ∈ K := by
    intro x hx
    rw [Finset.mem_sigma] at hx
    obtain ⟨hd, hp⟩ := hx
    obtain ⟨hd_lo, _, hd2⟩ := hD_bounds x.1 hd
    simp only [Pd, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨hp_lt, hp_prime, hp_mod⟩ := hp
    have h1mod : 1 % x.1 = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1mod] at hp_mod
    have hp_ge2 : 2 ≤ x.2 := hp_prime.two_le
    have hd_dvd : x.1 ∣ (x.2 - 1) := by
      have hdiv := Nat.div_add_mod x.2 x.1
      rw [hp_mod] at hdiv
      exact ⟨x.2 / x.1, by omega⟩
    have hq_pos : 1 ≤ (x.2 - 1) / x.1 := by
      have hp_gt : x.1 ≤ x.2 - 1 := by
        by_contra hlt
        have hlt' : x.2 - 1 < x.1 := by omega
        have h0 : x.2 - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hd_dvd hlt'
        omega
      exact Nat.div_pos hp_gt (by omega)
    have hq_le : (x.2 - 1) / x.1 ≤ 16 * y ^ 6 := by
      have hmul : (x.2 - 1) / x.1 * x.1 ≤ x.2 - 1 := Nat.div_mul_le_self _ _
      have hleX : (x.2 - 1) / x.1 * x.1 ≤ y ^ 10 := by
        have : x.2 ≤ y ^ 10 := by omega
        omega
      have hR : (((x.2 - 1) / x.1 : ℕ) : ℝ) * (x.1 : ℝ) ≤ (y : ℝ) ^ 10 := by
        exact_mod_cast hleX
      have hstrict : (((x.2 - 1) / x.1 : ℕ) : ℝ) * ((y : ℝ) ^ 4 / 16) ≤ (y : ℝ) ^ 10 := by
        have hqnn : (0 : ℝ) ≤ (((x.2 - 1) / x.1 : ℕ) : ℝ) := by positivity
        exact le_trans (mul_le_mul_of_nonneg_left hd_lo.le hqnn) hR
      have hy4_pos : (0 : ℝ) < (y : ℝ) ^ 4 / 16 := by positivity
      have hleR : (((x.2 - 1) / x.1 : ℕ) : ℝ) ≤ 16 * (y : ℝ) ^ 6 := by
        nlinarith [show 16 * (y : ℝ) ^ 6 * ((y : ℝ) ^ 4 / 16) = (y : ℝ) ^ 10 by ring]
      exact_mod_cast hleR
    exact Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩
  obtain ⟨k0, hk0_mem, hk0_fib⟩ := exists_fiber_mul_ge Pairs K hK_ne quotOf hPairs_map
  have hk0_pos : 1 ≤ k0 := (Finset.mem_Icc.mp hk0_mem).1
  let Fib1 := Pairs.filter (fun x => quotOf x = k0)
  have hPairs_card_lb :
      (D.card : ℝ) * ((y : ℝ) ^ 6 / (20 * Real.log (y : ℝ))) ≤ (Pairs.card : ℝ) := by
    rw [Finset.card_sigma, Nat.cast_sum]
    calc (D.card : ℝ) * ((y : ℝ) ^ 6 / (20 * Real.log (y : ℝ)))
        = ∑ _d ∈ D, ((y : ℝ) ^ 6 / (20 * Real.log (y : ℝ))) := by simp
      _ ≤ ∑ d ∈ D, ((Pd d).card : ℝ) := Finset.sum_le_sum hPd_lb
  have hFib1_lb : 2 * y ^ 3 ≤ Fib1.card := by
    have hFibR : (Pairs.card : ℝ) ≤ (Fib1.card : ℝ) * (16 * (y : ℝ) ^ 6) := by
      have : (Pairs.card : ℝ) ≤ (Fib1.card : ℝ) * (K.card : ℝ) := by exact_mod_cast hk0_fib
      rw [hK_card] at this
      push_cast at this
      exact this
    have h1' : (D.card : ℝ) * ((y : ℝ) ^ 6 / (20 * Real.log (y : ℝ))) ≤
        (Fib1.card : ℝ) * (16 * (y : ℝ) ^ 6) := le_trans hPairs_card_lb hFibR
    have h2' : (D.card : ℝ) ≤ (Fib1.card : ℝ) * (320 * Real.log (y : ℝ)) := by
      have hy6 : 0 < (y : ℝ) ^ 6 := by positivity
      have hmul := mul_le_mul_of_nonneg_right h1' (show (0 : ℝ) ≤ 20 * Real.log (y : ℝ) by positivity)
      have hl : (D.card : ℝ) * ((y : ℝ) ^ 6 / (20 * Real.log (y : ℝ))) * (20 * Real.log (y : ℝ)) =
          (D.card : ℝ) * (y : ℝ) ^ 6 := by
        rw [mul_assoc, div_mul_cancel₀ _ (by positivity)]
      have hr : (Fib1.card : ℝ) * (16 * (y : ℝ) ^ 6) * (20 * Real.log (y : ℝ)) =
          ((Fib1.card : ℝ) * (320 * Real.log (y : ℝ))) * (y : ℝ) ^ 6 := by ring
      rw [hl, hr] at hmul
      exact le_of_mul_le_mul_right hmul hy6
    have h3' : (y : ℝ) ^ 4 ≤ (Fib1.card : ℝ) * (64 * 10 ^ 7 * (Real.log (y : ℝ)) ^ 5) := by
      have hmul := mul_le_mul_of_nonneg_right (le_trans hD_card_lb h2')
        (show (0 : ℝ) ≤ 2 * 10 ^ 6 * (Real.log (y : ℝ)) ^ 4 by positivity)
      have hl : (y : ℝ) ^ 4 / (2 * 10 ^ 6 * (Real.log (y : ℝ)) ^ 4) *
          (2 * 10 ^ 6 * (Real.log (y : ℝ)) ^ 4) = (y : ℝ) ^ 4 :=
        div_mul_cancel₀ _ (by positivity)
      have hr : (Fib1.card : ℝ) * (320 * Real.log (y : ℝ)) * (2 * 10 ^ 6 * (Real.log (y : ℝ)) ^ 4) =
          (Fib1.card : ℝ) * (64 * 10 ^ 7 * (Real.log (y : ℝ)) ^ 5) := by ring
      rw [hl, hr] at hmul
      exact hmul
    have h4' : 2 * (y : ℝ) ^ 3 * (64 * 10 ^ 7 * (Real.log (y : ℝ)) ^ 5) ≤ (y : ℝ) ^ 4 := by
      have hpos : 0 ≤ (y : ℝ) ^ 3 * (Real.log (y : ℝ)) ^ 5 := by positivity
      calc 2 * (y : ℝ) ^ 3 * (64 * 10 ^ 7 * (Real.log (y : ℝ)) ^ 5)
          ≤ (y : ℝ) ^ 3 * ((10 ^ 10 : ℝ) * (Real.log (y : ℝ)) ^ 5) := by nlinarith
        _ ≤ (y : ℝ) ^ 3 * (y : ℝ) := mul_le_mul_of_nonneg_left h3b (by positivity)
        _ = (y : ℝ) ^ 4 := by ring
    have h5' : 2 * (y : ℝ) ^ 3 ≤ (Fib1.card : ℝ) :=
      le_of_mul_le_mul_right (le_trans h4' h3') (by positivity)
    have h6' : ((2 * y ^ 3 : ℕ) : ℝ) ≤ (Fib1.card : ℝ) := by
      push_cast; exact h5'
    exact_mod_cast h6'
  -- Project Fib1 to set of primes P
  let P := Fib1.image (fun x => x.2)
  have hFib1_eq : ∀ x ∈ Fib1, x.2 - 1 = k0 * x.1 ∧ x.1 ∈ D ∧ Nat.Prime x.2 ∧ x.2 ≤ X := by
    intro x hx
    simp only [Fib1, Pairs, Finset.mem_filter, Finset.mem_sigma] at hx
    obtain ⟨⟨hd, hp⟩, hq⟩ := hx
    obtain ⟨_, _, hd2⟩ := hD_bounds x.1 hd
    simp only [Pd, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨hp_lt, hp_prime, hp_mod⟩ := hp
    have h1mod : 1 % x.1 = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1mod] at hp_mod
    have hp_ge2 : 2 ≤ x.2 := hp_prime.two_le
    have hd_dvd : x.1 ∣ (x.2 - 1) := by
      have hdiv := Nat.div_add_mod x.2 x.1
      rw [hp_mod] at hdiv
      exact ⟨x.2 / x.1, by omega⟩
    have hmul : x.2 - 1 = k0 * x.1 := by
      have hdiv := Nat.div_mul_cancel hd_dvd
      dsimp only [quotOf] at hq
      rw [hq] at hdiv
      exact hdiv.symm
    exact ⟨hmul, hd, hp_prime, by omega⟩
  have hproj_inj : Set.InjOn (fun x : (d : ℕ) × ℕ => x.2) (Fib1 : Set ((d : ℕ) × ℕ)) := by
    intro x hx y' hy' hxy
    dsimp only at hxy
    have hx' := hFib1_eq x hx
    have hy'' := hFib1_eq y' hy'
    have h1eq : k0 * x.1 = k0 * y'.1 := by
      rw [← hx'.1, ← hy''.1, hxy]
    have hd_eq : x.1 = y'.1 := Nat.eq_of_mul_eq_mul_left (by omega) h1eq
    cases x; cases y'
    simp only at hd_eq hxy
    subst hd_eq; subst hxy; rfl
  have hP_card : 2 * y ^ 3 ≤ P.card := by
    rw [Finset.card_image_of_injOn hproj_inj]
    exact hFib1_lb
  have hP_props : ∀ p ∈ P, Nat.Prime p ∧ p ≤ X ∧
      ∃ A ∈ F4, p - 1 = k0 * ∏ q ∈ A, q := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨hmul, hd, hprime, hleX⟩ := hFib1_eq x hx
    rw [Finset.mem_image] at hd
    obtain ⟨A, hA, hAeq⟩ := hd
    exact ⟨hprime, hleX, A, hA, by rw [hmul, ← hAeq]⟩
  -- Choose A_p ∈ F4 for each p ∈ P
  have hA_exists : ∀ p : ℕ, ∃ A : Finset ℕ,
      (p ∈ P → A ∈ F4 ∧ p - 1 = k0 * ∏ q ∈ A, q) := by
    intro p
    by_cases hp : p ∈ P
    · obtain ⟨_, _, A, hA, heq⟩ := hP_props p hp
      exact ⟨A, fun _ => ⟨hA, heq⟩⟩
    · exact ⟨∅, fun h => False.elim (hp h)⟩
  choose Ap hAp using hA_exists
  exact step5_pigeonhole y M0 k0 Q P Ap hy_ge_M0 hy100 hk0_pos hQ_card_le hP_card (fun p hp => by
    obtain ⟨hprime, hleX, _, _, _⟩ := hP_props p hp
    obtain ⟨hA_mem, heq⟩ := hAp p hp
    have hsub : Ap p ⊆ Q := (Finset.mem_powersetCard.mp hA_mem).1
    have hd_in : ∏ q ∈ Ap p, q ∈ D := Finset.mem_image.mpr ⟨Ap p, hA_mem, rfl⟩
    have hd2 : 2 ≤ ∏ q ∈ Ap p, q := (hD_bounds _ hd_in).2.2
    exact ⟨hprime, hleX, hsub, hd2, heq⟩)


end Erdos1935Proof


theorem Conjectures.Goldbach.Erdos1935TotientPreimagePowerMultiplicity : (letI := Classical.propDecidable;
∃ c : ℝ, 0 < c ∧
  ∀ M0 : ℕ, ∃ m : ℕ, M0 ≤ m ∧ 1 ≤ m ∧
    ((m : ℝ) ^ c) ≤ (Nat.card {n : ℕ // Nat.totient n = m} : ℝ)) :=
  Erdos1935Proof.erdos1935_of_grh_ap (Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re)
