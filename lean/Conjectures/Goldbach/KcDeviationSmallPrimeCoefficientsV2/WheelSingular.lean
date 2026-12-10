import Mathlib
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.SingularWheel

/-!
# Coprime-to-AB Wheel, Singular Series Factorization, Fourth Moment, and Step 1

Establishes for odd coprime `A, B ≥ 1`:
- `uAB A B = (A * B) / φ(A * B)` and `S (A * B * n) = uAB A B * SAB A B n`
- `VMod z B = ∏_{p ≤ z, p ∤ B} p` and `VAB z A B = ∏_{p ≤ z, p ∤ A * B} p`
- `abs_SAB_sub_SqVAB_le`: `|SAB A B n - Sq (VAB z A B) n| ≤ SAB A B n * (4 * sigmaZ z n + 8 / z)`
- `singular_mul_le`: `singular (M * k) ≤ C2⁻¹ * (M / φ(M)) * singular k` for odd `M`
- `sum_Icc_singular_pow_four_le`: `∑_{k=1}^K (singular k)^4 ≤ exp 90 * K`
- `card_Icc_coprime_le`: Selberg sieve bound `#{m ∈ [1, M] : gcd(m, K) = 1} ≤ C * M / (K / φ(K))`
- Step 1: `sum_NS_S_sq_le` (`≤ C * N * u`) and `sum_NS_S_sub_uSq_sq_le` (`≤ C * N * u / z^2`).
-/

namespace KcDeviationSpcV2

open scoped BigOperators
open Finset KcDev.SingularWheel

noncomputable section

lemma odd_not_two_dvd {n : ℕ} (h : Odd n) : ¬ 2 ∣ n := by
  intro hd
  have h1 := Nat.odd_iff.mp h
  have h0 := Nat.dvd_iff_mod_eq_zero.mp hd
  omega

lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

lemma prod_le_one_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a t)
    have ha1 := h1 a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have ht1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- The multiplicative factor `u = (A * B) / φ(A * B)`. -/
def uAB (A B : ℕ) : ℝ := ((A * B : ℕ) : ℝ) / ((A * B).totient : ℝ)

/-- Wheel modulus omitting primes dividing `B`: `V_B = ∏_{p ≤ z, p ∤ B} p`. -/
def VMod (z B : ℕ) : ℕ := ∏ p ∈ z.primesLE.filter (fun p => ¬ p ∣ B), p

/-- Wheel modulus omitting primes dividing `A * B`: `V_{AB} = ∏_{p ≤ z, p ∤ A * B} p`. -/
def VAB (z A B : ℕ) : ℕ := ∏ p ∈ z.primesLE.filter (fun p => ¬ p ∣ A * B), p

/-- The target set of even integers `n ∈ (N, 2N]` coprime to `A * B`. -/
def NSset (A B : ℕ) (N : ℝ) : Finset ℕ :=
  (Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter
    (fun n : ℕ => Even n ∧ Nat.Coprime n (A * B))

/-- Normalized singular series `S(A * B * n) / u(A, B)`. -/
def SAB (A B n : ℕ) : ℝ := S (A * B * n) / uAB A B

lemma uAB_pos {A B : ℕ} (hA : 0 < A) (hB : 0 < B) : 0 < uAB A B := by
  unfold uAB
  have hAB : 0 < A * B := Nat.mul_pos hA hB
  exact div_pos (by exact_mod_cast hAB) (by exact_mod_cast Nat.totient_pos.mpr hAB)

lemma one_le_uAB {A B : ℕ} (hA : 0 < A) (hB : 0 < B) : 1 ≤ uAB A B := by
  unfold uAB
  have hAB : 0 < A * B := Nat.mul_pos hA hB
  rw [one_le_div (by exact_mod_cast Nat.totient_pos.mpr hAB)]
  exact_mod_cast Nat.totient_le (A * B)

lemma uAB_eq_mul {A B : ℕ} (hcop : Nat.Coprime A B) :
    uAB A B = ((A : ℝ) / (A.totient : ℝ)) * ((B : ℝ) / (B.totient : ℝ)) := by
  unfold uAB
  rw [Nat.totient_mul hcop, Nat.cast_mul, Nat.cast_mul]
  ring

/-- Totient ratio product formula: `M / φ(M) = ∏_{p ∈ M.primeFactors} p / (p - 1)`. -/
lemma nat_div_totient_eq_prod {M : ℕ} (hM : 0 < M) :
    (M : ℝ) / (M.totient : ℝ) =
      ∏ p ∈ M.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  have htot := Nat.totient_eq_mul_prod_factors M
  have htotR : (M.totient : ℝ) = (M : ℝ) * ∏ p ∈ M.primeFactors, (1 - ((p : ℝ))⁻¹) := by
    have hq : ((M.totient : ℚ) : ℝ) = ((M : ℚ) : ℝ) *
        ((∏ p ∈ M.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by
      exact_mod_cast htot
    simpa only [Rat.cast_natCast, Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_inv] using hq
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have htot0 : (M.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hM).ne'
  have hprod_eq : (∏ p ∈ M.primeFactors, (1 - ((p : ℝ))⁻¹)) *
      (∏ p ∈ M.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hp0, hp1]
  rw [htotR] at htot0 ⊢
  have hne : (∏ p ∈ M.primeFactors, (1 - ((p : ℝ))⁻¹)) ≠ 0 := right_ne_zero_of_mul htot0
  rw [div_eq_iff (mul_ne_zero hM0 hne)]
  calc (M : ℝ) = (M : ℝ) * 1 := (mul_one _).symm
    _ = (M : ℝ) * ((∏ p ∈ M.primeFactors, (1 - ((p : ℝ))⁻¹)) *
          (∏ p ∈ M.primeFactors, (p : ℝ) / ((p : ℝ) - 1))) := by rw [hprod_eq]
    _ = (∏ p ∈ M.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) *
          ((M : ℝ) * ∏ p ∈ M.primeFactors, (1 - ((p : ℝ))⁻¹)) := by ring

/-- Algebraic identity for odd prime `p > 2`:
`twin p * ((p - 1) / (p - 2)) = p / (p - 1)`. -/
lemma twin_mul_singular_atom {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) :
    twin p * (((p : ℝ) - 1) / ((p : ℝ) - 2)) = (p : ℝ) / ((p : ℝ) - 1) := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
  unfold twin
  rw [if_pos ⟨hp, hp2⟩]
  field_simp [h1, h2]
  ring

/-- For odd `M > 0` and `k > 0`: `singular (M * k) ≤ C2⁻¹ * (M / φ(M)) * singular k`. -/
lemma singular_mul_le {M k : ℕ} (hM : 0 < M) (hModd : Odd M) (hk : 0 < k) :
    CentralSelberg.singular (M * k) ≤
      C2⁻¹ * ((M : ℝ) / (M.totient : ℝ)) * CentralSelberg.singular k := by
  have hM2 : ∀ p ∈ M.primeFactors, 2 < p := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    rcases eq_or_lt_of_le hpr.two_le with rfl | hgt
    · exact absurd hdvd (odd_not_two_dvd hModd)
    · exact hgt
  -- Prime factors of M * k are union of prime factors of M and k
  have hsub : (M * k).primeFactors.filter (fun p => 2 < p) ⊆
      M.primeFactors ∪ k.primeFactors.filter (fun p => 2 < p) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_union, Nat.mem_primeFactors] at hp ⊢
    rcases hp.1.1.dvd_mul.mp hp.1.2.1 with h1 | h2
    · left; exact ⟨hp.1.1, h1, hM.ne'⟩
    · right; exact ⟨⟨hp.1.1, h2, hk.ne'⟩, hp.2⟩
  have hatom_ge1 (p : ℕ) (hp : 2 < p) : (1 : ℝ) ≤ 1 + 1 / ((p : ℝ) - 2) := by
    have : (0 : ℝ) < (p : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      linarith
    linarith [div_nonneg zero_le_one this.le]
  have hstep1 : CentralSelberg.singular (M * k) ≤
      (∏ p ∈ M.primeFactors, (1 + 1 / ((p : ℝ) - 2))) * CentralSelberg.singular k := by
    unfold CentralSelberg.singular
    have hprod_sub : ∏ p ∈ (M * k).primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2)) ≤
        ∏ p ∈ M.primeFactors ∪ k.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2)) := by
      rw [← Finset.prod_sdiff hsub]
      have hge : 1 ≤ ∏ p ∈ (M.primeFactors ∪ k.primeFactors.filter (fun p => 2 < p)) \
          (M * k).primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2)) := by
        refine one_le_prod_real _ _ fun p hp => ?_
        rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hp).1 with hm | hk'
        · exact hatom_ge1 p (hM2 p hm)
        · exact hatom_ge1 p (Finset.mem_filter.mp hk').2
      have hnn : 0 ≤ ∏ p ∈ (M * k).primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2)) :=
        Finset.prod_nonneg fun p hp => by linarith [hatom_ge1 p (Finset.mem_filter.mp hp).2]
      nlinarith
    have hunion : ∏ p ∈ M.primeFactors ∪ k.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2)) ≤
        (∏ p ∈ M.primeFactors, (1 + 1 / ((p : ℝ) - 2))) *
        (∏ p ∈ k.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2))) := by
      have hmul := Finset.prod_union_inter (s₁ := M.primeFactors)
        (s₂ := k.primeFactors.filter (fun p => 2 < p)) (f := fun p => 1 + 1 / ((p : ℝ) - 2))
      have hinter : 1 ≤ ∏ p ∈ M.primeFactors ∩ k.primeFactors.filter (fun p => 2 < p),
          (1 + 1 / ((p : ℝ) - 2)) :=
        one_le_prod_real _ _ fun p hp => hatom_ge1 p (hM2 p (Finset.mem_inter.mp hp).1)
      have hnn : 0 ≤ ∏ p ∈ M.primeFactors ∪ k.primeFactors.filter (fun p => 2 < p),
          (1 + 1 / ((p : ℝ) - 2)) :=
        Finset.prod_nonneg fun p hp => by
          rcases Finset.mem_union.mp hp with hm | hk'
          · linarith [hatom_ge1 p (hM2 p hm)]
          · linarith [hatom_ge1 p (Finset.mem_filter.mp hk').2]
      nlinarith
    exact hprod_sub.trans hunion
  -- Express ∏_{p | M} (1 + 1/(p-2)) = (M/φ(M)) * (∏_{p | M} twin p)⁻¹ ≤ C2⁻¹ * (M/φ(M))
  have hMprod : ∏ p ∈ M.primeFactors, (1 + 1 / ((p : ℝ) - 2)) =
      ((M : ℝ) / (M.totient : ℝ)) * (∏ p ∈ M.primeFactors, twin p)⁻¹ := by
    rw [nat_div_totient_eq_prod hM, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hp2 := hM2 p hp
    have htw := twin_mul_singular_atom hpr hp2
    have htw_pos : 0 < twin p := twin_pos p
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
    have heq : (1 : ℝ) + 1 / ((p : ℝ) - 2) = ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      field_simp [h2]; ring
    rw [heq, ← htw]
    field_simp [htw_pos.ne']
  have hC2_le : C2 ≤ ∏ p ∈ M.primeFactors, twin p := by
    -- C2 = ∏' p, twin p and 0 < twin p ≤ 1
    rw [C2_eq_exp_tsum]
    have hlog_eq : ∏ p ∈ M.primeFactors, twin p = Real.exp (∑ p ∈ M.primeFactors, Real.log (twin p)) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun p _ => (Real.exp_log (twin_pos p)).symm
    rw [hlog_eq]
    apply Real.exp_le_exp.mpr
    have hneg : ∀ p : ℕ, Real.log (twin p) ≤ 0 := fun p =>
      Real.log_nonpos (twin_pos p).le (twin_le_one p)
    have hsum_neg : ∑' p : ℕ, (-Real.log (twin p)) ≥ ∑ p ∈ M.primeFactors, (-Real.log (twin p)) :=
      summable_log_twin.neg.sum_le_tsum M.primeFactors (fun p _ => by linarith [hneg p])
    rw [tsum_neg, Finset.sum_neg_distrib] at hsum_neg
    linarith
  have hinv_le : (∏ p ∈ M.primeFactors, twin p)⁻¹ ≤ C2⁻¹ :=
    inv_anti₀ C2_pos hC2_le
  have hMfac : ∏ p ∈ M.primeFactors, (1 + 1 / ((p : ℝ) - 2)) ≤
      C2⁻¹ * ((M : ℝ) / (M.totient : ℝ)) := by
    rw [hMprod, mul_comm C2⁻¹]
    exact mul_le_mul_of_nonneg_left hinv_le (by positivity)
  have hsing_nn : 0 ≤ CentralSelberg.singular k := by linarith [CentralSelberg.singular_one_le k]
  exact hstep1.trans (mul_le_mul_of_nonneg_right hMfac hsing_nn)

/-- Exact factorization of `S (A * B * n)` for odd coprime `A, B` and `gcd(n, A * B) = 1`. -/
lemma S_mul_coprime_eq {A B n : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hAodd : Odd A) (hBodd : Odd B) (hn : 0 < n) (hcop : Nat.Coprime n (A * B)) :
    S (A * B * n) = uAB A B *
      (2 * (C2 * (∏ p ∈ (A * B).primeFactors, twin p)⁻¹) * CentralSelberg.singular n) := by
  have hAB_pos : 0 < A * B := Nat.mul_pos hA hB
  have hAB_odd : Odd (A * B) := hAodd.mul hBodd
  have hAB2 : ∀ p ∈ (A * B).primeFactors, 2 < p := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    rcases eq_or_lt_of_le hpr.two_le with rfl | hgt
    · exact absurd hdvd (odd_not_two_dvd hAB_odd)
    · exact hgt
  have hdisj : Disjoint (A * B).primeFactors (n.primeFactors.filter (fun p => 2 < p)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hd1 := Nat.dvd_of_mem_primeFactors hp1
    have hd2 := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp2).1
    have hpr := Nat.prime_of_mem_primeFactors hp1
    exact hpr.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd2 hd1))
  have hpf_eq : (A * B * n).primeFactors.filter (fun p => 2 < p) =
      (A * B).primeFactors ∪ n.primeFactors.filter (fun p => 2 < p) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hpr, hdvd, _⟩, hp2⟩
      rcases hpr.dvd_mul.mp hdvd with h1 | h2
      · left; exact ⟨hpr, h1, hAB_pos.ne'⟩
      · right; exact ⟨⟨hpr, h2, hn.ne'⟩, hp2⟩
    · rintro (⟨hpr, h1, _⟩ | ⟨⟨hpr, h2, _⟩, hp2⟩)
      · exact ⟨⟨hpr, h1.trans (dvd_mul_right _ _), (Nat.mul_pos hAB_pos hn).ne'⟩,
          hAB2 p (Nat.mem_primeFactors.mpr ⟨hpr, h1, hAB_pos.ne'⟩)⟩
      · exact ⟨⟨hpr, h2.trans (dvd_mul_left _ _), (Nat.mul_pos hAB_pos hn).ne'⟩, hp2⟩
  rw [S_eq_two_C2_singular]
  unfold CentralSelberg.singular
  rw [hpf_eq, Finset.prod_union hdisj]
  have hABprod : ∏ p ∈ (A * B).primeFactors, (1 + 1 / ((p : ℝ) - 2)) =
      uAB A B * (∏ p ∈ (A * B).primeFactors, twin p)⁻¹ := by
    unfold uAB
    rw [nat_div_totient_eq_prod hAB_pos, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hp2 := hAB2 p hp
    have htw := twin_mul_singular_atom hpr hp2
    have htw_pos : 0 < twin p := twin_pos p
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
    have heq : (1 : ℝ) + 1 / ((p : ℝ) - 2) = ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      field_simp [h2]; ring
    rw [heq, ← htw]
    field_simp [htw_pos.ne']
  rw [hABprod]
  ring

/-- Lower bound `2 * C2 * uAB A B ≤ S (A * B * n)` (used for Part (ii) from Part (i)). -/
lemma two_C2_mul_uAB_le_S {A B n : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hAodd : Odd A) (hBodd : Odd B) (hn : 0 < n) (hcop : Nat.Coprime n (A * B)) :
    2 * C2 * uAB A B ≤ S (A * B * n) := by
  rw [S_mul_coprime_eq hA hB hAodd hBodd hn hcop]
  have hinv_ge1 : (1 : ℝ) ≤ (∏ p ∈ (A * B).primeFactors, twin p)⁻¹ := by
    have hpos : 0 < ∏ p ∈ (A * B).primeFactors, twin p :=
      Finset.prod_pos fun p _ => twin_pos p
    have hle1 : ∏ p ∈ (A * B).primeFactors, twin p ≤ 1 :=
      prod_le_one_real _ _ (fun p _ => (twin_pos p).le) (fun p _ => twin_le_one p)
    exact (one_le_inv₀ hpos).mpr hle1
  have hsing_ge1 : 1 ≤ CentralSelberg.singular n := CentralSelberg.singular_one_le n
  have hu_pos := uAB_pos hA hB
  have hC2_pos := C2_pos
  have hmid : C2 ≤ C2 * (∏ p ∈ (A * B).primeFactors, twin p)⁻¹ := by nlinarith
  have hmid2 : 2 * C2 ≤ 2 * (C2 * (∏ p ∈ (A * B).primeFactors, twin p)⁻¹) * CentralSelberg.singular n := by
    nlinarith
  nlinarith

/-- Upper bound `SAB A B n ≤ 2 * CentralSelberg.singular n`. -/
lemma SAB_le_two_singular {A B n : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hAodd : Odd A) (hBodd : Odd B) (hn : 0 < n) (hcop : Nat.Coprime n (A * B)) :
    SAB A B n ≤ 2 * CentralSelberg.singular n := by
  unfold SAB
  rw [S_mul_coprime_eq hA hB hAodd hBodd hn hcop, mul_div_cancel_left₀ _ (uAB_pos hA hB).ne']
  have hC2_le : C2 ≤ ∏ p ∈ (A * B).primeFactors, twin p := by
    rw [C2_eq_exp_tsum]
    have hlog_eq : ∏ p ∈ (A * B).primeFactors, twin p =
        Real.exp (∑ p ∈ (A * B).primeFactors, Real.log (twin p)) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun p _ => (Real.exp_log (twin_pos p)).symm
    rw [hlog_eq]
    apply Real.exp_le_exp.mpr
    have hneg : ∀ p : ℕ, Real.log (twin p) ≤ 0 := fun p =>
      Real.log_nonpos (twin_pos p).le (twin_le_one p)
    have hsum_neg : ∑' p : ℕ, (-Real.log (twin p)) ≥ ∑ p ∈ (A * B).primeFactors, (-Real.log (twin p)) :=
      summable_log_twin.neg.sum_le_tsum (A * B).primeFactors (fun p _ => by linarith [hneg p])
    rw [tsum_neg, Finset.sum_neg_distrib] at hsum_neg
    linarith
  have hprod_pos : 0 < ∏ p ∈ (A * B).primeFactors, twin p :=
    Finset.prod_pos fun p _ => twin_pos p
  have hrat_le1 : C2 * (∏ p ∈ (A * B).primeFactors, twin p)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hprod_pos]; exact hC2_le
  have hsing_nn : 0 ≤ CentralSelberg.singular n := by linarith [CentralSelberg.singular_one_le n]
  nlinarith

/-- Basic properties of `VMod` and `VAB`. -/
lemma VMod_pos (z B : ℕ) : 0 < VMod z B :=
  Finset.prod_pos fun p hp => (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).pos

lemma VAB_pos (z A B : ℕ) : 0 < VAB z A B :=
  Finset.prod_pos fun p hp => (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).pos

lemma VMod_squarefree (z B : ℕ) : Squarefree (VMod z B) := by
  have h1 : VMod z B ∣ V z := by
    unfold VMod; rw [V_eq_prod_primesLE]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  exact (V_squarefree z).squarefree_of_dvd h1

lemma VAB_squarefree (z A B : ℕ) : Squarefree (VAB z A B) := by
  have h1 : VAB z A B ∣ V z := by
    unfold VAB; rw [V_eq_prod_primesLE]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  exact (V_squarefree z).squarefree_of_dvd h1

lemma VMod_le_V (z B : ℕ) : VMod z B ≤ V z := by
  have h1 : VMod z B ∣ V z := by
    unfold VMod; rw [V_eq_prod_primesLE]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  exact Nat.le_of_dvd (V_pos z) h1

lemma VAB_le_V (z A B : ℕ) : VAB z A B ≤ V z := by
  have h1 : VAB z A B ∣ V z := by
    unfold VAB; rw [V_eq_prod_primesLE]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  exact Nat.le_of_dvd (V_pos z) h1

lemma VMod_coprime_B (z B : ℕ) : Nat.Coprime (VMod z B) B := by
  unfold VMod
  refine Nat.Coprime.prod_left fun p hp => ?_
  have hpr := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
  have hndvd := (Finset.mem_filter.mp hp).2
  exact hpr.coprime_iff_not_dvd.mpr hndvd

lemma VAB_coprime_AB (z A B : ℕ) : Nat.Coprime (VAB z A B) (A * B) := by
  unfold VAB
  refine Nat.Coprime.prod_left fun p hp => ?_
  have hpr := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
  have hndvd := (Finset.mem_filter.mp hp).2
  exact hpr.coprime_iff_not_dvd.mpr hndvd

lemma two_dvd_VMod {z B : ℕ} (hz : 2 ≤ z) (hBodd : Odd B) : 2 ∣ VMod z B := by
  unfold VMod
  refine Finset.dvd_prod_of_mem _ ?_
  rw [Finset.mem_filter, Nat.mem_primesLE]
  exact ⟨⟨hz, Nat.prime_two⟩, odd_not_two_dvd hBodd⟩

lemma two_dvd_VAB {z A B : ℕ} (hz : 2 ≤ z) (hAodd : Odd A) (hBodd : Odd B) : 2 ∣ VAB z A B := by
  unfold VAB
  refine Finset.dvd_prod_of_mem _ ?_
  rw [Finset.mem_filter, Nat.mem_primesLE]
  exact ⟨⟨hz, Nat.prime_two⟩, odd_not_two_dvd (hAodd.mul hBodd)⟩

/-- Euler product formula for `Sq (VAB z A B) n` when `Even n`, `0 < n`, `2 ≤ z`, `A, B` odd. -/
lemma Sq_VAB_euler {z A B n : ℕ} (hz : 2 ≤ z) (hAodd : Odd A) (hBodd : Odd B)
    (heven : Even n) (hn : 0 < n) :
    Sq (VAB z A B) n =
      2 * (∏ p ∈ (z.primesLE.filter (fun p => 2 < p ∧ ¬ p ∣ A * B)), twin p) *
      (∏ p ∈ (z.primesLE.filter (fun p => 2 < p ∧ ¬ p ∣ A * B ∧ p ∣ n)),
        (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
  set S_all := z.primesLE.filter (fun p => ¬ p ∣ A * B)
  set S_odd := z.primesLE.filter (fun p => 2 < p ∧ ¬ p ∣ A * B)
  have hABodd : Odd (A * B) := hAodd.mul hBodd
  have h2_mem : 2 ∈ S_all := by
    rw [Finset.mem_filter, Nat.mem_primesLE]
    exact ⟨⟨hz, Nat.prime_two⟩, odd_not_two_dvd hABodd⟩
  have hS_split : S_all = insert 2 S_odd := by
    ext p
    simp only [S_all, S_odd, Finset.mem_insert, Finset.mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hle, hpr⟩, hnd⟩
      rcases eq_or_lt_of_le hpr.two_le with rfl | hgt
      · left; rfl
      · right; exact ⟨⟨hle, hpr⟩, hgt, hnd⟩
    · rintro (rfl | ⟨⟨hle, hpr⟩, _, hnd⟩)
      · exact ⟨⟨hz, Nat.prime_two⟩, odd_not_two_dvd hABodd⟩
      · exact ⟨⟨hle, hpr⟩, hnd⟩
  have h2_not_odd : 2 ∉ S_odd := by simp [S_odd]
  have hs_pr : ∀ p ∈ S_all, Nat.Prime p := fun p hp =>
    Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
  unfold Sq VAB
  rw [div_mul_eq_mul_div]
  change ((∏ p ∈ S_all, p : ℕ) : ℝ) * (goldbachCoprimeCount n (∏ p ∈ S_all, p) : ℝ) /
      (((∏ p ∈ S_all, p).totient : ℕ) : ℝ) ^ 2 = _
  rw [goldbachCoprimeCount_prod_primes n S_all hs_pr, totient_prod_primes S_all hs_pr]
  rw [Nat.cast_prod, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
    ← Finset.prod_div_distrib]
  rw [hS_split, Finset.prod_insert h2_not_odd]
  have h2_val : ((2 : ℕ) : ℝ) * (goldbachCoprimeCount n 2 : ℝ) / ((2 - 1 : ℕ) : ℝ) ^ 2 = 2 := by
    rw [goldbachCoprimeCount_prime n 2 Nat.prime_two, if_pos (even_iff_two_dvd.mp heven)]
    norm_num
  rw [h2_val, mul_assoc]
  congr 1
  -- Split S_odd by p ∣ n
  have h_atom (p : ℕ) (hp : p ∈ S_odd) :
      (p : ℝ) * (goldbachCoprimeCount n p : ℝ) / ((p - 1 : ℕ) : ℝ) ^ 2 =
      twin p * (if p ∣ n then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
    have hpr := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
    have hp2 : 2 < p := (Finset.mem_filter.mp hp).2.1
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
    have hsub1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [goldbachCoprimeCount_prime n p hpr, hsub1]
    by_cases hpn : p ∣ n
    · rw [if_pos hpn, if_pos hpn, hsub1, twin_mul_singular_atom hpr hp2]
      field_simp [h1]
    · rw [if_neg hpn, if_neg hpn, mul_one]
      have hsub2 : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [hsub2]
      unfold twin; rw [if_pos ⟨hpr, hp2⟩]
      field_simp [h1]; ring
  rw [Finset.prod_congr rfl h_atom, Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_filter]
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [S_odd, Finset.mem_filter, Nat.mem_primesLE]
  tauto

set_option maxHeartbeats 600000 in
/-- Truncation bound `|SAB A B n - Sq (VAB z A B) n| ≤ SAB A B n * (4 * sigmaZ z n + 8 / z)`
for `8 ≤ z`, odd coprime `A, B > 0`, `Even n`, `0 < n`, `Nat.Coprime n (A * B)`. -/
theorem abs_SAB_sub_SqVAB_le {z A B n : ℕ} (hz : 8 ≤ z) (hA : 0 < A) (hB : 0 < B)
    (hAodd : Odd A) (hBodd : Odd B) (heven : Even n) (hn : 0 < n)
    (hcop : Nat.Coprime n (A * B)) :
    |SAB A B n - Sq (VAB z A B) n| ≤ SAB A B n * (4 * sigmaZ z n + 8 / (z : ℝ)) := by
  have hz2 : 2 ≤ z := by omega
  have hu_pos := uAB_pos hA hB
  have hSAB_eq : SAB A B n =
      2 * (C2 * (∏ p ∈ (A * B).primeFactors, twin p)⁻¹) * CentralSelberg.singular n := by
    unfold SAB
    rw [S_mul_coprime_eq hA hB hAodd hBodd hn hcop, mul_div_cancel_left₀ _ hu_pos.ne']
  have hSq_eq := Sq_VAB_euler (z := z) (A := A) (B := B) hz2 hAodd hBodd heven hn
  -- Relate Sq (VAB z A B) n to SAB A B n via ratios R1 (twin tail) and R2 (prime factor tail)
  set Pz_twin := ∏ p ∈ z.primesLE.filter (fun p => 2 < p ∧ ¬ p ∣ A * B), twin p
  set Pz_div := ∏ p ∈ z.primesLE.filter (fun p => 2 < p ∧ ¬ p ∣ A * B ∧ p ∣ n),
    (((p : ℝ) - 1) / ((p : ℝ) - 2))
  set C_AB := C2 * (∏ p ∈ (A * B).primeFactors, twin p)⁻¹
  -- Note: C_AB / Pz_twin = ∏'_{p > z, p ∤ AB} twin p, and 1 - 2/z ≤ C_AB / Pz_twin ≤ 1
  -- Even simpler: C2 / (∏_{p ≤ z, p > 2} twin p) ≤ C_AB / Pz_twin ≤ 1!
  -- Because C_AB / Pz_twin = (C2 / ∏_{p ≤ z, p > 2} twin p) * (∏_{p > z, p | AB} twin p)⁻¹
  -- Wait: ∏_{p | AB} twin p = (∏_{p ≤ z, p | AB} twin p) * (∏_{p > z, p | AB} twin p)
  -- So C_AB / Pz_twin = (C2 / ∏_{p ≤ z} twin p) / (∏_{p > z, p | AB} twin p)
  -- Since each twin p ∈ (0, 1], dividing by ∏_{p > z, p | AB} twin p INCREASES C2/∏_{p ≤ z} twin p
  -- while staying ≤ 1 (since C2 = (∏_{p ≤ z} twin p) * (∏_{p > z} twin p) ≤ (∏_{p ≤ z} twin p) * (∏_{p > z, p | AB} twin p))!
  set P_all_z := ∏ p ∈ z.primesLE.filter (fun p => 2 < p), twin p
  have hPz_pos : 0 < Pz_twin := Finset.prod_pos fun p _ => twin_pos p
  have hPall_pos : 0 < P_all_z := Finset.prod_pos fun p _ => twin_pos p
  have hAB_pos_p : 0 < ∏ p ∈ (A * B).primeFactors, twin p := Finset.prod_pos fun p _ => twin_pos p
  have hC_AB_pos : 0 < C_AB := mul_pos C2_pos (inv_pos.mpr hAB_pos_p)
  have hsplit_z : P_all_z = Pz_twin *
      ∏ p ∈ z.primesLE.filter (fun p => 2 < p ∧ p ∣ A * B), twin p := by
    dsimp only [P_all_z, Pz_twin]
    have hdisj : Disjoint (z.primesLE.filter (fun p => 2 < p ∧ ¬ p ∣ A * B))
        (z.primesLE.filter (fun p => 2 < p ∧ p ∣ A * B)) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      exact (Finset.mem_filter.mp hp1).2.2 (Finset.mem_filter.mp hp2).2.2
    rw [← Finset.prod_union hdisj]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hsplit_AB : ∏ p ∈ (A * B).primeFactors, twin p =
      (∏ p ∈ z.primesLE.filter (fun p => 2 < p ∧ p ∣ A * B), twin p) *
      (∏ p ∈ (A * B).primeFactors.filter (fun p => z < p), twin p) := by
    have hAB_odd : Odd (A * B) := hAodd.mul hBodd
    have hdisj : Disjoint (z.primesLE.filter (fun p => 2 < p ∧ p ∣ A * B))
        ((A * B).primeFactors.filter (fun p => z < p)) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      have h1 := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp1).1).1
      have h2 := (Finset.mem_filter.mp hp2).2
      omega
    rw [← Finset.prod_union hdisj]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hpr, hdvd, _⟩
      have hp2 : 2 < p := by
        rcases eq_or_lt_of_le hpr.two_le with rfl | hgt
        · exact absurd hdvd (odd_not_two_dvd hAB_odd)
        · exact hgt
      by_cases hpz : p ≤ z
      · left; exact ⟨⟨hpz, hpr⟩, hp2, hdvd⟩
      · right; exact ⟨⟨hpr, hdvd, (Nat.mul_pos hA hB).ne'⟩, by omega⟩
    · rintro (⟨⟨_, hpr⟩, _, hdvd⟩ | ⟨⟨hpr, hdvd, _⟩, _⟩)
      · exact ⟨hpr, hdvd, (Nat.mul_pos hA hB).ne'⟩
      · exact ⟨hpr, hdvd, (Nat.mul_pos hA hB).ne'⟩
  -- Hence C_AB / Pz_twin = (C2 / P_all_z) / (∏_{p | AB, p > z} twin p)
  have hratio_twin : C_AB / Pz_twin =
      (C2 / P_all_z) / (∏ p ∈ (A * B).primeFactors.filter (fun p => z < p), twin p) := by
    dsimp only [C_AB]
    rw [hsplit_z, hsplit_AB]
    have h1 : 0 < ∏ p ∈ z.primesLE.filter (fun p => 2 < p ∧ p ∣ A * B), twin p :=
      Finset.prod_pos fun p _ => twin_pos p
    have h2 : 0 < ∏ p ∈ (A * B).primeFactors.filter (fun p => z < p), twin p :=
      Finset.prod_pos fun p _ => twin_pos p
    field_simp [hPz_pos.ne', h1.ne', h2.ne']
  have hC_AB_le_Pz : C_AB ≤ Pz_twin := by
    -- C2 ≤ P_all_z * ∏_{p | AB, p > z} twin p because those two sets are disjoint subsets of ℕ
    have hdisj : Disjoint (z.primesLE.filter (fun p => 2 < p))
        ((A * B).primeFactors.filter (fun p => z < p)) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      have h1 := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp1).1).1
      have h2 := (Finset.mem_filter.mp hp2).2
      omega
    have hC2_le_union : C2 ≤ P_all_z * ∏ p ∈ (A * B).primeFactors.filter (fun p => z < p), twin p := by
      dsimp only [P_all_z]
      rw [← Finset.prod_union hdisj, C2_eq_exp_tsum]
      have hlog : ∏ p ∈ (z.primesLE.filter (fun p => 2 < p) ∪
          (A * B).primeFactors.filter (fun p => z < p)), twin p =
          Real.exp (∑ p ∈ (z.primesLE.filter (fun p => 2 < p) ∪
            (A * B).primeFactors.filter (fun p => z < p)), Real.log (twin p)) := by
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun p _ => (Real.exp_log (twin_pos p)).symm
      rw [hlog]
      apply Real.exp_le_exp.mpr
      have hneg : ∀ p : ℕ, Real.log (twin p) ≤ 0 := fun p =>
        Real.log_nonpos (twin_pos p).le (twin_le_one p)
      have hsum_neg := summable_log_twin.neg.sum_le_tsum
        (z.primesLE.filter (fun p => 2 < p) ∪ (A * B).primeFactors.filter (fun p => z < p))
        (fun p _ => by linarith [hneg p])
      rw [tsum_neg, Finset.sum_neg_distrib] at hsum_neg
      linarith
    have h2 : 0 < ∏ p ∈ (A * B).primeFactors.filter (fun p => z < p), twin p :=
      Finset.prod_pos fun p _ => twin_pos p
    have hrat1 : C_AB / Pz_twin ≤ 1 := by
      rw [hratio_twin, div_le_one h2, div_le_iff₀ hPall_pos]
      linarith
    exact (div_le_one hPz_pos).mp hrat1
  have hC2_tail := C2_tail_bound hz2
  -- C2_tail_bound says: 1 - 4/z ≤ C2 / (∏_{p ∈ z.primesLE, 2 < p} twin p) ≤ 1 (let's check exact statement)
  have hC_AB_ge : (1 - 4 / (z : ℝ)) * Pz_twin ≤ C_AB := by
    have h2 : 0 < ∏ p ∈ (A * B).primeFactors.filter (fun p => z < p), twin p :=
      Finset.prod_pos fun p _ => twin_pos p
    have h2_le1 : ∏ p ∈ (A * B).primeFactors.filter (fun p => z < p), twin p ≤ 1 :=
      prod_le_one_real _ _ (fun p _ => (twin_pos p).le) (fun p _ => twin_le_one p)
    have hlow : 1 - 4 / (z : ℝ) ≤ C2 / P_all_z := by
      have htb : P_all_z / C2 ≤ Real.exp (4 / (z : ℝ)) := hC2_tail.2
      have hle_exp : 1 - 4 / (z : ℝ) ≤ Real.exp (-(4 / (z : ℝ))) := by
        linarith [Real.add_one_le_exp (-(4 / (z : ℝ)))]
      have hdiv_ge : Real.exp (-(4 / (z : ℝ))) ≤ C2 / P_all_z := by
        rw [Real.exp_neg, ← inv_div P_all_z C2]
        exact inv_anti₀ (div_pos hPall_pos C2_pos) htb
      linarith
    have hrat_ge : 1 - 4 / (z : ℝ) ≤ C_AB / Pz_twin := by
      rw [hratio_twin]
      calc 1 - 4 / (z : ℝ) ≤ C2 / P_all_z := hlow
        _ = (C2 / P_all_z) / 1 := (div_one _).symm
        _ ≤ (C2 / P_all_z) / ∏ p ∈ (A * B).primeFactors.filter (fun p => z < p), twin p :=
            div_le_div_of_nonneg_left (div_nonneg C2_pos.le hPall_pos.le) h2 h2_le1
    exact (le_div_iff₀ hPz_pos).mp hrat_ge
  -- Now compare Pz_div with CentralSelberg.singular n
  -- Since gcd(n, A * B) = 1, every prime p | n automatically has ¬ p | A * B!
  have hPz_div_eq : Pz_div =
      ∏ p ∈ n.primeFactors.filter (fun p => 2 < p ∧ p ≤ z), (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    dsimp only [Pz_div]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hpz, hpr⟩, hp2, _, hpn⟩
      exact ⟨⟨hpr, hpn, hn.ne'⟩, hp2, hpz⟩
    · rintro ⟨⟨hpr, hpn, _⟩, hp2, hpz⟩
      refine ⟨⟨hpz, hpr⟩, hp2, ?_, hpn⟩
      intro hpAB
      exact hpr.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpn hpAB))
  have hsing_split : CentralSelberg.singular n =
      Pz_div * ∏ p ∈ n.primeFactors.filter (fun p => z < p), (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    unfold CentralSelberg.singular
    rw [hPz_div_eq]
    have hdisj : Disjoint (n.primeFactors.filter (fun p => 2 < p ∧ p ≤ z))
        (n.primeFactors.filter (fun p => z < p)) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2.2
      have h2 := (Finset.mem_filter.mp hp2).2
      omega
    have hunion : n.primeFactors.filter (fun p => 2 < p) =
        n.primeFactors.filter (fun p => 2 < p ∧ p ≤ z) ∪ n.primeFactors.filter (fun p => z < p) := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter]; constructor
      · rintro ⟨hp, hp2⟩; by_cases h : p ≤ z
        · left; exact ⟨hp, hp2, h⟩
        · right; exact ⟨hp, by omega⟩
      · rintro (⟨hp, hp2, _⟩ | ⟨hp, hpz⟩)
        · exact ⟨hp, hp2⟩
        · exact ⟨hp, by omega⟩
    rw [hunion, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by
        have := (Finset.mem_filter.mp hp).2.1; omega)
      have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
      field_simp [h2]; ring
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by
        have := (Finset.mem_filter.mp hp).2; omega)
      have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
      field_simp [h2]; ring
  set Qtail := ∏ p ∈ n.primeFactors.filter (fun p => z < p), (((p : ℝ) - 1) / ((p : ℝ) - 2))
  have hQtail_ge1 : 1 ≤ Qtail := by
    refine one_le_prod_real _ _ fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by
      have := (Finset.mem_filter.mp hp).2; omega)
    rw [one_le_div (by linarith)]; linarith
  have hQtail_inv : 1 - 2 * sigmaZ z n ≤ Qtail⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    have hinv_eq : ∏ p ∈ n.primeFactors.filter (fun p => z < p), (((p : ℝ) - 1) / ((p : ℝ) - 2))⁻¹ =
        ∏ p ∈ n.primeFactors.filter (fun p => z < p), (1 - 1 / ((p : ℝ) - 1)) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by
        have := (Finset.mem_filter.mp hp).2; omega)
      have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
      field_simp [h1, h2]; ring
    rw [hinv_eq]
    have hone := one_sub_prod_one_sub_le_sum (n.primeFactors.filter (fun p => z < p))
      (fun p => 1 / ((p : ℝ) - 1))
      (fun p hp => by
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by
          have := (Finset.mem_filter.mp hp).2; omega)
        exact div_nonneg zero_le_one (by linarith))
      (fun p hp => by
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by
          have := (Finset.mem_filter.mp hp).2; omega)
        rw [div_le_one (by linarith)]; linarith)
    have hsum_le : ∑ p ∈ n.primeFactors.filter (fun p => z < p), (1 : ℝ) / ((p : ℝ) - 1) ≤
        2 * sigmaZ z n := by
      unfold sigmaZ
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by
        have := (Finset.mem_filter.mp hp).2; omega)
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
      rw [show 2 * ((1 : ℝ) / (p : ℝ)) = 2 / (p : ℝ) by ring, div_le_div_iff₀ hp1 hp0]
      nlinarith
    linarith
  -- Now combine: Sq (VAB z A B) n / SAB A B n = (Pz_twin / C_AB) * Qtail⁻¹
  have hPz_div_pos : 0 < Pz_div := by
    rw [hPz_div_eq]
    refine Finset.prod_pos fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by
      have := (Finset.mem_filter.mp hp).2.1; omega)
    exact div_pos (by linarith) (by linarith)
  have hSAB_pos : 0 < SAB A B n := by
    rw [hSAB_eq, hsing_split]
    have hQpos : 0 < Qtail := by linarith
    positivity
  have hSq_le_over : Sq (VAB z A B) n ≤ SAB A B n * (1 + 8 / (z : ℝ)) := by
    have hz8 : (8 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    have h4z : 4 / (z : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hPz_le : Pz_twin ≤ C_AB * (1 + 8 / (z : ℝ)) := by
      have h1 : (1 - 4 / (z : ℝ)) * (1 + 8 / (z : ℝ)) ≥ 1 := by
        have hsq : 1 + 4 / (z : ℝ) - 32 / ((z : ℝ) ^ 2) ≥ 1 := by
          have : 32 / ((z : ℝ) ^ 2) ≤ 4 / (z : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) (by linarith)]
            nlinarith
          linarith
        have hid : (1 - 4 / (z : ℝ)) * (1 + 8 / (z : ℝ)) = 1 + 4 / (z : ℝ) - 32 / ((z : ℝ) ^ 2) := by
          field_simp [(show (z : ℝ) ≠ 0 by linarith)]; ring
        linarith
      have h2 := mul_le_mul_of_nonneg_right hC_AB_ge (show 0 ≤ 1 + 8 / (z : ℝ) by positivity)
      nlinarith
    have hPz_div_le : Pz_div ≤ CentralSelberg.singular n := by
      rw [hsing_split]; nlinarith
    rw [hSq_eq, hSAB_eq]
    calc 2 * Pz_twin * Pz_div ≤ 2 * (C_AB * (1 + 8 / (z : ℝ))) * CentralSelberg.singular n := by
          have h1 : 2 * Pz_twin ≤ 2 * (C_AB * (1 + 8 / (z : ℝ))) := by linarith
          exact mul_le_mul h1 hPz_div_le hPz_div_pos.le (by positivity)
      _ = 2 * C_AB * CentralSelberg.singular n * (1 + 8 / (z : ℝ)) := by ring
  have hSq_ge_under : SAB A B n * (1 - 2 * sigmaZ z n) ≤ Sq (VAB z A B) n := by
    rw [hSq_eq, hSAB_eq, hsing_split]
    have h1 : 2 * C_AB * (Pz_div * Qtail) * (1 - 2 * sigmaZ z n) ≤
        2 * C_AB * (Pz_div * Qtail) * Qtail⁻¹ :=
      mul_le_mul_of_nonneg_left hQtail_inv (by positivity)
    have h2 : 2 * C_AB * (Pz_div * Qtail) * Qtail⁻¹ = 2 * C_AB * Pz_div := by
      have hQ0 : Qtail ≠ 0 := by linarith
      field_simp [hQ0]
    have h3 : 2 * C_AB * Pz_div ≤ 2 * Pz_twin * Pz_div := by nlinarith
    linarith
  have hsig_nn : 0 ≤ sigmaZ z n := by
    unfold sigmaZ
    exact Finset.sum_nonneg fun _ _ => by positivity
  rw [abs_le]
  constructor <;> nlinarith [show 0 ≤ SAB A B n * sigmaZ z n by positivity,
    show 0 ≤ SAB A B n * (8 / (z : ℝ)) by positivity]

/-- Fourth power of `CentralSelberg.singular n` bounded by a squarefree divisor sum. -/
lemma singular_pow_four_le_sum_divisors {n : ℕ} (hn : 0 < n) :
    (CentralSelberg.singular n) ^ 4 ≤
      ∑ e ∈ n.divisors.filter Squarefree, (45 : ℝ) ^ e.primeFactors.card / (e : ℝ) := by
  have hn0 : n ≠ 0 := hn.ne'
  have hstep : (CentralSelberg.singular n) ^ 4 ≤
      ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), (1 + 45 / (p : ℝ)) := by
    unfold CentralSelberg.singular
    rw [← Finset.prod_pow]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    set t : ℝ := 1 / ((p : ℝ) - 2)
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 := by dsimp only [t]; rw [div_le_one hp2]; linarith
    have hpow4 : (1 + t) ^ 4 ≤ 1 + 15 * t := by
      have ht2 : t ^ 2 ≤ t := by nlinarith
      have ht3 : t ^ 3 ≤ t := by nlinarith
      have ht4 : t ^ 4 ≤ t := by nlinarith
      nlinarith [show (1 + t) ^ 4 = 1 + 4 * t + 6 * t ^ 2 + 4 * t ^ 3 + t ^ 4 by ring]
    have h15t : 15 * t ≤ 45 / (p : ℝ) := by
      dsimp only [t]
      rw [show 15 * (1 / ((p : ℝ) - 2)) = 15 / ((p : ℝ) - 2) by ring, div_le_div_iff₀ hp2 hp0]
      nlinarith
    linarith
  have hexpand : ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), (1 + (45 : ℝ) / (p : ℝ)) =
      ∑ t ∈ (n.primeFactors.filter (fun p => 2 < p)).powerset,
        ∏ p ∈ t, (45 : ℝ) / (p : ℝ) := Finset.prod_one_add _
  refine hstep.trans ?_
  rw [hexpand]
  let Sodd := n.primeFactors.filter (fun p => 2 < p)
  have hprime (t : Finset ℕ) (ht : t ∈ Sodd.powerset) : ∀ p ∈ t, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_powerset.mp ht hp)).1
  have hfac (t : Finset ℕ) (ht : t ∈ Sodd.powerset) : (∏ p ∈ t, p).primeFactors = t :=
    Nat.primeFactors_prod (hprime t ht)
  have hinj : Set.InjOn (fun t : Finset ℕ => ∏ p ∈ t, p) (Sodd.powerset : Set (Finset ℕ)) := by
    intro t1 ht1 t2 ht2 h
    exact (hfac t1 ht1).symm.trans ((congrArg Nat.primeFactors h).trans (hfac t2 ht2))
  have hsub : Sodd.powerset.image (fun t => ∏ p ∈ t, p) ⊆ n.divisors.filter Squarefree := by
    intro e he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
    have ht_sub : t ⊆ n.primeFactors := (Finset.mem_powerset.mp ht).trans (Finset.filter_subset _ _)
    have hdvd : (∏ p ∈ t, p) ∣ n :=
      (Finset.prod_dvd_prod_of_subset _ _ _ ht_sub).trans (Nat.prod_primeFactors_dvd n)
    have hsq : Squarefree (∏ p ∈ t, p) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hpr hpp
      have hmem : p ∈ (∏ q ∈ t, q).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpr, (dvd_mul_left p p).trans hpp,
          (Finset.prod_pos fun q hq => (hprime t ht q hq).pos).ne'⟩
      rw [hfac t ht] at hmem
      have hsplit : p * ∏ q ∈ t.erase p, q = ∏ q ∈ t, q := Finset.mul_prod_erase t (fun q => q) hmem
      rw [← hsplit] at hpp
      have hdvd_rest : p ∣ ∏ q ∈ t.erase p, q :=
        (Nat.mul_dvd_mul_iff_left hpr.pos).mp (by simpa [mul_comm] using hpp)
      have hcop : Nat.Coprime p (∏ q ∈ t.erase p, q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        obtain ⟨hne, hqt⟩ := Finset.mem_erase.mp hq
        exact (Nat.coprime_primes hpr (hprime t ht q hqt)).mpr (Ne.symm hne)
      exact hpr.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hdvd_rest))
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn0⟩, hsq⟩
  calc ∑ t ∈ Sodd.powerset, ∏ p ∈ t, (45 : ℝ) / (p : ℝ)
      = ∑ t ∈ Sodd.powerset, (45 : ℝ) ^ (∏ p ∈ t, p).primeFactors.card / ((∏ p ∈ t, p : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [hfac t ht, Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]
    _ = ∑ e ∈ Sodd.powerset.image (fun t => ∏ p ∈ t, p),
          (45 : ℝ) ^ e.primeFactors.card / (e : ℝ) :=
        (Finset.sum_image (f := fun e : ℕ => (45 : ℝ) ^ e.primeFactors.card / (e : ℝ)) hinj).symm
    _ ≤ ∑ e ∈ n.divisors.filter Squarefree, (45 : ℝ) ^ e.primeFactors.card / (e : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

/-- Fourth moment of `CentralSelberg.singular`: `∑_{k=1}^K (singular k)^4 ≤ exp 90 * K`. -/
theorem sum_Icc_singular_pow_four_le (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, (CentralSelberg.singular k) ^ 4) ≤ Real.exp 90 * (K : ℝ) := by
  calc ∑ k ∈ Finset.Icc 1 K, (CentralSelberg.singular k) ^ 4
      ≤ ∑ k ∈ Finset.Icc 1 K,
          ∑ e ∈ k.divisors.filter Squarefree, (45 : ℝ) ^ e.primeFactors.card / (e : ℝ) :=
        Finset.sum_le_sum fun k hk => singular_pow_four_le_sum_divisors (Finset.mem_Icc.mp hk).1
    _ = ∑ k ∈ Finset.Icc 1 K,
          ∑ e ∈ (Finset.Icc 1 K).filter Squarefree,
            if e ∣ k then (45 : ℝ) ^ e.primeFactors.card / (e : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext e; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hek, _⟩, hsq⟩
          exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hek hk1, (Nat.le_of_dvd hk1 hek).trans hkK⟩, hsq⟩, hek⟩
        · rintro ⟨⟨⟨_, _⟩, hsq⟩, hek⟩
          exact ⟨⟨hek, by omega⟩, hsq⟩
    _ = ∑ e ∈ (Finset.Icc 1 K).filter Squarefree,
          ((45 : ℝ) ^ e.primeFactors.card / (e : ℝ)) *
            (((Finset.Icc 1 K).filter (fun k => e ∣ k)).card : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ e ∈ (Finset.Icc 1 K).filter Squarefree,
          ((45 : ℝ) ^ e.primeFactors.card / (e : ℝ)) * ((K : ℝ) / (e : ℝ)) := by
        refine Finset.sum_le_sum fun e _ => ?_
        have hcnt : ((Finset.Icc 1 K).filter (fun k => e ∣ k)).card = K / e := by
          have hI : Finset.Icc 1 K = Finset.Ioc 0 K := by ext x; simp; omega
          rw [hI]; exact Nat.Ioc_filter_dvd_card_eq_div K e
        have hle : (((Finset.Icc 1 K).filter (fun k => e ∣ k)).card : ℝ) ≤ (K : ℝ) / (e : ℝ) := by
          rw [hcnt]; exact Nat.cast_div_le
        exact mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (K : ℝ) * ∑ e ∈ (Finset.Icc 1 K).filter Squarefree,
          (45 : ℝ) ^ e.primeFactors.card / ((e : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => by ring
    _ ≤ (K : ℝ) * Real.exp (2 * 45) := by
        gcongr; exact sum_sqfree_pow_div_sq_le 45 (by norm_num) K
    _ = Real.exp 90 * (K : ℝ) := by ring_nf

/-- Elementary telescoping bound: `∑_{k=1}^B 1 / (k * √k) ≤ 3`. -/
lemma sum_inv_mul_sqrt_Icc_le (B : ℕ) :
    (∑ k ∈ Finset.Icc 1 B, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ))) ≤ 3 := by
  by_cases hB : B = 0
  · subst hB; simp
  · have hsplit : Finset.Icc 1 B = insert 1 (Finset.Icc 2 B) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h1 : (1 : ℝ) / (((1 : ℕ) : ℝ) * Real.sqrt ((1 : ℕ) : ℝ)) = 1 := by simp
    rw [h1]
    have hterm (k : ℕ) (hk : 2 ≤ k) :
        (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
        2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ) := by
      have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hs1 : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
      have hs2 : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
      have hle : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le k 1)
      have hdiff : (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
          (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) = 1 := by
        have hsq1 := Real.sq_sqrt hk_pos.le
        have hsq2 := Real.sq_sqrt hk1_pos.le
        have hsub : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        nlinarith
      have hrew : 2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ) =
          2 / (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
            (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ))) := by
        have hsum_pos : 0 < Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) := by positivity
        field_simp [hs1.ne', hs2.ne', hsum_pos.ne']
        nlinarith [hdiff]
      rw [hrew]
      have hden_le : Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
          (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) ≤ 2 * ((k : ℝ) * Real.sqrt (k : ℝ)) := by
        have hksq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
        have h1' : Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
          calc Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)
              ≤ Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) := mul_le_mul_of_nonneg_right hle hs2.le
            _ = (k : ℝ) := hksq
        have h2' : Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
          linarith
        nlinarith [mul_le_mul h1' h2' (by positivity) hk_pos.le]
      have hden_pos : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
          (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) := by positivity
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      linarith
    have htele : ∑ k ∈ Finset.Icc 2 B, (2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ)) ≤ 2 := by
      have hbij : ∑ k ∈ Finset.Icc 2 B, (2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ)) =
          ∑ j ∈ Finset.range (B - 1),
            (2 / Real.sqrt ((j + 1 : ℕ) : ℝ) - 2 / Real.sqrt ((j + 2 : ℕ) : ℝ)) := by
        refine Finset.sum_nbij' (fun k => k - 2) (fun j => j + 2) ?_ ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
        · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
        · intro k hk; rw [Finset.mem_Icc] at hk; omega
        · intro j _; omega
        · intro k hk
          rw [Finset.mem_Icc] at hk
          have h1 : k - 1 = k - 2 + 1 := by omega
          have h2 : k = k - 2 + 2 := by omega
          conv_lhs => rw [h1]; arg 2; rw [h2]
      rw [hbij]
      have hsub := Finset.sum_range_sub' (fun j : ℕ => 2 / Real.sqrt ((j + 1 : ℕ) : ℝ)) (B - 1)
      have heq : ∑ j ∈ Finset.range (B - 1),
          (2 / Real.sqrt ((j + 1 : ℕ) : ℝ) - 2 / Real.sqrt ((j + 2 : ℕ) : ℝ)) =
          2 / Real.sqrt ((0 + 1 : ℕ) : ℝ) - 2 / Real.sqrt (((B - 1) + 1 : ℕ) : ℝ) := by
        have h1 : ∀ j, 2 / Real.sqrt ((j + 2 : ℕ) : ℝ) = 2 / Real.sqrt (((j + 1) + 1 : ℕ) : ℝ) :=
          fun j => by congr 2
        simp_rw [h1]; exact hsub
      rw [heq]
      have h0 : 2 / Real.sqrt ((0 + 1 : ℕ) : ℝ) = 2 := by simp
      rw [h0]
      linarith [show (0 : ℝ) ≤ 2 / Real.sqrt (((B - 1) + 1 : ℕ) : ℝ) by positivity]
    have hsum_le : ∑ k ∈ Finset.Icc 2 B, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ 2 :=
      (Finset.sum_le_sum fun k hk => hterm k (Finset.mem_Icc.mp hk).1).trans htele
    linarith

/-- Squarefree `3/2`-moment bound: `∑_{e ≤ B} μ^2(e) * c^{ω(e)} / (e * √e) ≤ exp (3 * c)`. -/
lemma sum_sqfree_pow_div_mul_sqrt_le (c : ℝ) (hc : 0 ≤ c) (B : ℕ) :
    (∑ e ∈ (Finset.Icc 1 B).filter Squarefree, c ^ e.primeFactors.card / ((e : ℝ) * Real.sqrt (e : ℝ))) ≤
      Real.exp (3 * c) := by
  let P := B.primesLE
  have hprime (t : Finset ℕ) (ht : t ∈ P.powerset) : ∀ p ∈ t, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primesLE (Finset.mem_powerset.mp ht hp)
  have hfac (t : Finset ℕ) (ht : t ∈ P.powerset) : (∏ p ∈ t, p).primeFactors = t :=
    Nat.primeFactors_prod (hprime t ht)
  have hinj : Set.InjOn (fun t : Finset ℕ => ∏ p ∈ t, p) (P.powerset : Set (Finset ℕ)) := by
    intro t1 ht1 t2 ht2 h
    exact (hfac t1 ht1).symm.trans ((congrArg Nat.primeFactors h).trans (hfac t2 ht2))
  have hsub : (Finset.Icc 1 B).filter Squarefree ⊆ P.powerset.image (fun t => ∏ p ∈ t, p) := by
    intro e he
    obtain ⟨heI, hsq⟩ := Finset.mem_filter.mp he
    obtain ⟨_, heB⟩ := Finset.mem_Icc.mp heI
    refine Finset.mem_image.mpr ⟨e.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hsq⟩
    refine Finset.mem_powerset.mpr fun p hp =>
      Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans heB, Nat.prime_of_mem_primeFactors hp⟩
  have hsqrt_prod (t : Finset ℕ) :
      Real.sqrt ((∏ p ∈ t, p : ℕ) : ℝ) = ∏ p ∈ t, Real.sqrt (p : ℝ) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul,
        Real.sqrt_mul (Nat.cast_nonneg a), ih]
  calc ∑ e ∈ (Finset.Icc 1 B).filter Squarefree, c ^ e.primeFactors.card / ((e : ℝ) * Real.sqrt (e : ℝ))
      ≤ ∑ e ∈ P.powerset.image (fun t => ∏ p ∈ t, p),
          c ^ e.primeFactors.card / ((e : ℝ) * Real.sqrt (e : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ t ∈ P.powerset,
          c ^ (∏ p ∈ t, p).primeFactors.card / (((∏ p ∈ t, p : ℕ) : ℝ) * Real.sqrt ((∏ p ∈ t, p : ℕ) : ℝ)) :=
        Finset.sum_image (f := fun e : ℕ => c ^ e.primeFactors.card / ((e : ℝ) * Real.sqrt (e : ℝ))) hinj
    _ = ∑ t ∈ P.powerset, ∏ p ∈ t, c / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [hfac t ht, hsqrt_prod t, Finset.prod_div_distrib, Finset.prod_const,
          Finset.prod_mul_distrib, Nat.cast_prod]
    _ = ∏ p ∈ P, (1 + c / ((p : ℝ) * Real.sqrt (p : ℝ))) := (Finset.prod_one_add _).symm
    _ ≤ ∏ p ∈ P, Real.exp (c / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p _ => ?_
        linarith [Real.add_one_le_exp (c / ((p : ℝ) * Real.sqrt (p : ℝ)))]
    _ = Real.exp (c * ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
        rw [← Real.exp_sum]; congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
    _ ≤ Real.exp (c * 3) := by
        apply Real.exp_le_exp.mpr
        refine mul_le_mul_of_nonneg_left ?_ hc
        have hPsub : P ⊆ Finset.Icc 1 B := fun p hp => by
          obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
          exact Finset.mem_Icc.mpr ⟨hpr.one_le, hle⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hPsub (fun _ _ _ => by positivity)).trans
          (sum_inv_mul_sqrt_Icc_le B)
    _ = Real.exp (3 * c) := by ring_nf

/-- Elementary bound `(K / φ(K)) ^ 16 ≤ (2 ^ 16) ^ 16 * K` for `K ≥ 1`.
Gives `K / φ(K) ≤ 2^16 * K^{1/16}`, hence `≤ 2^16 * N^{1/32}` when `K ≤ √N`. -/
lemma totient_ratio_pow_16_le {K : ℕ} (hK : 1 ≤ K) :
    ((K : ℝ) / (K.totient : ℝ)) ^ 16 ≤ ((2 : ℝ) ^ 16) ^ 16 * (K : ℝ) := by
  have hK0 : 0 < K := by omega
  rw [nat_div_totient_eq_prod hK0, ← Finset.prod_pow]
  have hsplit : K.primeFactors =
      K.primeFactors.filter (fun p => p ≤ 16) ∪ K.primeFactors.filter (fun p => 16 < p) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter]; constructor
    · intro hp; by_cases h : p ≤ 16
      · left; exact ⟨hp, h⟩
      · right; exact ⟨hp, by omega⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint (K.primeFactors.filter (fun p => p ≤ 16))
      (K.primeFactors.filter (fun p => 16 < p)) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    omega
  rw [hsplit, Finset.prod_union hdisj]
  have hsmall : ∏ p ∈ K.primeFactors.filter (fun p => p ≤ 16), ((p : ℝ) / ((p : ℝ) - 1)) ^ 16 ≤
      ((2 : ℝ) ^ 16) ^ 16 := by
    have hcard : (K.primeFactors.filter (fun p => p ≤ 16)).card ≤ 16 := by
      have hsub : K.primeFactors.filter (fun p => p ≤ 16) ⊆ Finset.Icc 1 16 := fun p hp => by
        have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        exact Finset.mem_Icc.mpr ⟨hpr.one_le, (Finset.mem_filter.mp hp).2⟩
      exact (Finset.card_le_card hsub).trans (by decide)
    calc ∏ p ∈ K.primeFactors.filter (fun p => p ≤ 16), ((p : ℝ) / ((p : ℝ) - 1)) ^ 16
        ≤ ∏ _p ∈ K.primeFactors.filter (fun p => p ≤ 16), ((2 : ℝ) ^ 16) := by
          refine Finset.prod_le_prod₀ (fun p hp => by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
            exact pow_nonneg (div_nonneg (by linarith) (by linarith)) 16) fun p hp => ?_
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
          refine pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) ?_ 16
          rw [div_le_iff₀ (by linarith)]; linarith
      _ = ((2 : ℝ) ^ 16) ^ (K.primeFactors.filter (fun p => p ≤ 16)).card := Finset.prod_const _
      _ ≤ ((2 : ℝ) ^ 16) ^ 16 := pow_le_pow_right₀ (by norm_num) hcard
  have hlarge : ∏ p ∈ K.primeFactors.filter (fun p => 16 < p), ((p : ℝ) / ((p : ℝ) - 1)) ^ 16 ≤
      (K : ℝ) := by
    have hpt : ∀ p ∈ K.primeFactors.filter (fun p => 16 < p),
        ((p : ℝ) / ((p : ℝ) - 1)) ^ 16 ≤ (p : ℝ) := fun p hp => by
      have hp17 : (17 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (show 17 ≤ p by have := (Finset.mem_filter.mp hp).2; omega)
      have hrat : (p : ℝ) / ((p : ℝ) - 1) = 1 + 1 / ((p : ℝ) - 1) := by
        field_simp [(show (p : ℝ) - 1 ≠ 0 by linarith)]; ring
      rw [hrat]
      have hexp1 : 1 + 1 / ((p : ℝ) - 1) ≤ Real.exp (1 / ((p : ℝ) - 1)) := by
        linarith [Real.add_one_le_exp (1 / ((p : ℝ) - 1))]
      have hpow : (1 + 1 / ((p : ℝ) - 1)) ^ 16 ≤ Real.exp (16 / ((p : ℝ) - 1)) := by
        calc (1 + 1 / ((p : ℝ) - 1)) ^ 16 ≤ (Real.exp (1 / ((p : ℝ) - 1))) ^ 16 :=
              pow_le_pow_left₀ (by linarith [div_nonneg zero_le_one (show (0 : ℝ) ≤ (p : ℝ) - 1 by linarith)]) hexp1 16
          _ = Real.exp (16 / ((p : ℝ) - 1)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have h16 : 16 / ((p : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hexp_le3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      exact hpow.trans ((Real.exp_le_exp.mpr h16).trans (by linarith))
    calc ∏ p ∈ K.primeFactors.filter (fun p => 16 < p), ((p : ℝ) / ((p : ℝ) - 1)) ^ 16
        ≤ ∏ p ∈ K.primeFactors.filter (fun p => 16 < p), (p : ℝ) :=
          Finset.prod_le_prod₀ (fun p hp => by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
            exact pow_nonneg (div_nonneg (by linarith) (by linarith)) 16) hpt
      _ = ((∏ p ∈ K.primeFactors.filter (fun p => 16 < p), p : ℕ) : ℝ) := by rw [Nat.cast_prod]
      _ ≤ (K : ℝ) := by
          exact_mod_cast Nat.le_of_dvd hK0
            ((Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
              (Nat.prod_primeFactors_dvd K))
  exact mul_le_mul hsmall hlarge (Finset.prod_nonneg fun p hp => by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
    exact pow_nonneg (div_nonneg (by linarith) (by linarith)) 16) (by positivity)

/-- Elementary `log(3 N)` vs `32`-nd root bound without `rpow`: `(log(3 N))^32 ≤ 32^32 * 3 * N`. -/
lemma log_three_mul_pow_32_le {N : ℝ} (hN : 3 ≤ N) :
    (Real.log (3 * N)) ^ 32 ≤ (32 : ℝ) ^ 32 * (3 * N) := by
  have h1 : Real.log ((3 * N) ^ (1 / 32 : ℝ)) ≤ (3 * N) ^ (1 / 32 : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < 3 * N) (1 / 32 : ℝ))]
  rw [Real.log_rpow (by linarith)] at h1
  have h2 : Real.log (3 * N) ≤ 32 * (3 * N) ^ (1 / 32 : ℝ) := by linarith
  have h3 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h2 32
  rw [mul_pow, ← Real.rpow_natCast ((3 * N) ^ (1 / 32 : ℝ)) 32, ← Real.rpow_mul (by linarith)] at h3
  have h32 : (1 / 32 : ℝ) * ((32 : ℕ) : ℝ) = 1 := by norm_num
  rw [h32, Real.rpow_one] at h3
  exact h3

/-- Helper: fourth root via nested `Real.sqrt`. -/
def sqrt2 (x : ℝ) : ℝ := Real.sqrt (Real.sqrt x)
def sqrt4 (x : ℝ) : ℝ := Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt x)))
def sqrt5 (x : ℝ) : ℝ := Real.sqrt (sqrt4 x)

lemma sqrt2_pow_four {x : ℝ} (hx : 0 ≤ x) : (sqrt2 x) ^ 4 = x := by
  unfold sqrt2
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg x), Real.sq_sqrt hx]

lemma sqrt4_pow_16 {x : ℝ} (hx : 0 ≤ x) : (sqrt4 x) ^ 16 = x := by
  unfold sqrt4
  have h1 : (Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt x)))) ^ 2 =
      Real.sqrt (Real.sqrt (Real.sqrt x)) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have h2 : (Real.sqrt (Real.sqrt (Real.sqrt x))) ^ 2 =
      Real.sqrt (Real.sqrt x) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have h3 : (Real.sqrt (Real.sqrt x)) ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg _)
  have h4 : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx
  calc (Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt x)))) ^ 16
      = (((((Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt x)))) ^ 2) ^ 2) ^ 2) ^ 2) := by ring
    _ = x := by rw [h1, h2, h3, h4]

lemma sqrt5_pow_32 {x : ℝ} (hx : 0 ≤ x) : (sqrt5 x) ^ 32 = x := by
  unfold sqrt5
  rw [show (32 : ℕ) = 2 * 16 by rfl, pow_mul, Real.sq_sqrt (by unfold sqrt4; positivity), sqrt4_pow_16 hx]

/-- Multiplicative arithmetic function `d ↦ (d : ℝ)⁻¹` (with `0 ↦ 0`) for the 1-dim Selberg sieve. -/
def invDensity : ArithmeticFunction ℝ where
  toFun d := if d = 0 then 0 else ((d : ℝ))⁻¹
  map_zero' := by simp

lemma invDensity_isMultiplicative : invDensity.IsMultiplicative := by
  constructor
  · simp [invDensity]
  · intro m n _
    unfold invDensity
    dsimp only [ArithmeticFunction.coe_mk]
    by_cases hm : m = 0
    · simp [hm]
    · by_cases hn : n = 0
      · simp [hn]
      · have hmn : m * n ≠ 0 := mul_ne_zero hm hn
        rw [if_neg hmn, if_neg hm, if_neg hn, Nat.cast_mul, mul_inv]

/-- Divisor sum of `1 / φ(d)` over divisors of a squarefree `Q` equals `Q / φ(Q)`. -/
lemma sum_divisors_inv_totient {Q : ℕ} (hQ : Squarefree Q) :
    (∑ d ∈ Q.divisors, ((d.totient : ℝ))⁻¹) = (Q : ℝ) / (Q.totient : ℝ) := by
  have hQ0 : 0 < Q := Nat.pos_of_ne_zero hQ.ne_zero
  rw [nat_div_totient_eq_prod hQ0]
  have hprod_eq : ∏ p ∈ Q.primeFactors, (p : ℝ) / ((p : ℝ) - 1) =
      ∏ p ∈ Q.primeFactors, (1 + ((p - 1 : ℕ) : ℝ)⁻¹) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    field_simp [(show (p : ℝ) - 1 ≠ 0 by linarith)]; ring
  rw [hprod_eq, Finset.prod_one_add]
  have hprime (t : Finset ℕ) (ht : t ∈ Q.primeFactors.powerset) : ∀ p ∈ t, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp ht hp)
  have hfac (t : Finset ℕ) (ht : t ∈ Q.primeFactors.powerset) : (∏ p ∈ t, p).primeFactors = t :=
    Nat.primeFactors_prod (hprime t ht)
  have hinj : Set.InjOn (fun t : Finset ℕ => ∏ p ∈ t, p) (Q.primeFactors.powerset : Set (Finset ℕ)) := by
    intro t1 ht1 t2 ht2 h
    exact (hfac t1 ht1).symm.trans ((congrArg Nat.primeFactors h).trans (hfac t2 ht2))
  have himg : Q.primeFactors.powerset.image (fun t => ∏ p ∈ t, p) = Q.divisors := by
    ext d
    simp only [Finset.mem_image, Finset.mem_powerset, Nat.mem_divisors]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(Finset.prod_dvd_prod_of_subset _ _ _ ht).trans (Nat.prod_primeFactors_dvd Q), hQ.ne_zero⟩
    · rintro ⟨hdQ, _⟩
      have hdsq : Squarefree d := hQ.squarefree_of_dvd hdQ
      refine ⟨d.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hdsq⟩
      intro p hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        (Nat.dvd_of_mem_primeFactors hp).trans hdQ, hQ.ne_zero⟩
  rw [← himg, Finset.sum_image (f := fun d : ℕ => ((d.totient : ℝ))⁻¹) hinj]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [totient_prod_primes t (hprime t ht), Nat.cast_prod, Finset.prod_inv_distrib]


end
end KcDeviationSpcV2
