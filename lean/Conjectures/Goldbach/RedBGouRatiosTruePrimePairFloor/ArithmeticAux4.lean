import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.ArithmeticAux2
import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.ArithmeticAux3

/-!
Helpers for the family ARITHMETIC, part 4: the pairs with `(mn, N) > 1` (`discrepancy_bound`).

Plan: a pair `(m, n)` with `Λ(m) Λ(n) ≠ 0` and `(mn, N) > 1` has `m` or `n` a power of a prime
dividing `N`. The sum `B` of `Λ(m) exp(-20 m / N)` over such `m` is `≪ N^ε` (`tsum_gbad_le`).
If both are of this kind the detector is at most `φ(N)`; if only `m` is, the detector is
`φ(Q) [Q ∣ m + n]` with `Q = N / p^v` and `n` runs over a progression modulo `Q`
(`sum_progression_le`). Everything is done on finite boxes `range K × range K`.
-/

namespace GouB2

open ArithmeticFunction

/-- The terms with `(m, N) > 1`. -/
noncomputable def gbad (N m : ℕ) : ℝ := if Nat.Coprime m N then 0 else uterm N m

theorem gbad_nonneg (N m : ℕ) : 0 ≤ gbad N m := by
  unfold gbad
  split_ifs
  exacts [le_rfl, uterm_nonneg N m]

theorem gbad_le_uterm (N m : ℕ) : gbad N m ≤ uterm N m := by
  unfold gbad
  split_ifs
  exacts [uterm_nonneg N m, le_rfl]

theorem summable_gbad (N : ℕ) (hN : 1 ≤ N) : Summable (gbad N) :=
  Summable.of_nonneg_of_le (gbad_nonneg N) (gbad_le_uterm N) (summable_uterm N hN)

theorem exists_prime_pow_of_gbad_ne_zero {N m : ℕ} (h : gbad N m ≠ 0) :
    ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ p ^ k = m ∧ p ∣ N := by
  unfold gbad at h
  split_ifs at h with hc
  · exact absurd rfl h
  · have hΛ : vonMangoldt m ≠ 0 := by
      intro h0
      apply h
      unfold uterm
      rw [h0, zero_mul]
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff m).mp (vonMangoldt_ne_zero_iff.mp hΛ)
    refine ⟨p, k, hp, hk, rfl, ?_⟩
    by_contra hpN
    exact hc (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpN))

theorem exp_neg_le_rpow_neg {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Real.exp (-x) ≤ x ^ (-ε) := by
  have h1 : x ^ ε ≤ Real.exp x := by
    rcases le_total x 1 with h | h
    · calc x ^ ε ≤ 1 := Real.rpow_le_one hx.le h hε.le
        _ ≤ x + 1 := by linarith
        _ ≤ Real.exp x := Real.add_one_le_exp x
    · calc x ^ ε ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h hε1
        _ = x := Real.rpow_one x
        _ ≤ x + 1 := by linarith
        _ ≤ Real.exp x := Real.add_one_le_exp x
  rw [Real.exp_neg, Real.rpow_neg hx.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx ε) h1

theorem pow_rpow_eq {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (ε : ℝ) : (x ^ k) ^ ε = (x ^ ε) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_comm, Real.rpow_mul hx, Real.rpow_natCast]

theorem gbad_prime_pow_le {N p a : ℕ} (hN : 1 ≤ N) (hp : p.Prime) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    gbad N (p ^ (a + 1)) ≤ Real.log p * ((N : ℝ) ^ ε * (((2 : ℝ) ^ ε)⁻¹) ^ a) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have hpa : (2 : ℝ) ^ a ≤ ((p ^ (a + 1) : ℕ) : ℝ) := by
    push_cast
    calc (2 : ℝ) ^ a ≤ (p : ℝ) ^ a := pow_le_pow_left₀ (by norm_num) hp2 a
      _ ≤ (p : ℝ) ^ (a + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ a)
  have h2a : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  have hX0 : (0 : ℝ) < ((p ^ (a + 1) : ℕ) : ℝ) := lt_of_lt_of_le h2a hpa
  have hx : 0 < ((p ^ (a + 1) : ℕ) : ℝ) / N := div_pos hX0 hNpos
  have hΛ : vonMangoldt (p ^ (a + 1)) = Real.log p := by
    rw [vonMangoldt_apply_pow (Nat.succ_ne_zero a), vonMangoldt_apply_prime hp]
  have hexp : Real.exp (20 * (-(((p ^ (a + 1) : ℕ) : ℝ) / N))) ≤
      (N : ℝ) ^ ε * (((2 : ℝ) ^ ε)⁻¹) ^ a := by
    calc Real.exp (20 * (-(((p ^ (a + 1) : ℕ) : ℝ) / N)))
        ≤ Real.exp (-(((p ^ (a + 1) : ℕ) : ℝ) / N)) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ (((p ^ (a + 1) : ℕ) : ℝ) / N) ^ (-ε) := exp_neg_le_rpow_neg hx hε hε1
      _ = (N : ℝ) ^ ε * ((((p ^ (a + 1) : ℕ) : ℝ)) ^ ε)⁻¹ := by
          rw [Real.rpow_neg hx.le, Real.div_rpow hX0.le hNpos.le, inv_div, div_eq_mul_inv]
      _ ≤ (N : ℝ) ^ ε * (((2 : ℝ) ^ a) ^ ε)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hNpos.le ε)
          exact inv_anti₀ (Real.rpow_pos_of_pos h2a ε) (Real.rpow_le_rpow h2a.le hpa hε.le)
      _ = (N : ℝ) ^ ε * (((2 : ℝ) ^ ε)⁻¹) ^ a := by
          rw [pow_rpow_eq (by norm_num) a ε, inv_pow]
  calc gbad N (p ^ (a + 1)) ≤ uterm N (p ^ (a + 1)) := gbad_le_uterm N _
    _ = Real.log p * Real.exp (20 * (-(((p ^ (a + 1) : ℕ) : ℝ) / N))) := by
        unfold uterm
        rw [hΛ]
    _ ≤ Real.log p * ((N : ℝ) ^ ε * (((2 : ℝ) ^ ε)⁻¹) ^ a) :=
        mul_le_mul_of_nonneg_left hexp hlogp

theorem sum_range_gbad_le (N : ℕ) (hN : 1 ≤ N) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (K : ℕ) :
    ∑ m ∈ Finset.range K, gbad N m ≤
      Real.log N * ((N : ℝ) ^ ε * (1 - ((2 : ℝ) ^ ε)⁻¹)⁻¹) := by
  classical
  have hN0 : N ≠ 0 := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = ((2 : ℝ) ^ ε)⁻¹ := ⟨_, rfl⟩
  have h2ε : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have hρ0 : 0 ≤ ρ := by
    rw [hρ]
    exact inv_nonneg.mpr (by linarith)
  have hρ1 : ρ < 1 := by
    rw [hρ]
    exact inv_lt_one_of_one_lt₀ h2ε
  rw [← hρ]
  have hgeo : ∑ a ∈ Finset.range K, ρ ^ a ≤ (1 - ρ)⁻¹ :=
    ((summable_geometric_of_lt_one hρ0 hρ1).sum_le_tsum _ (fun _ _ => pow_nonneg hρ0 _)).trans
      (tsum_geometric_of_lt_one hρ0 hρ1).le
  have hlog : ∑ p ∈ N.primeFactors, Real.log (p : ℝ) ≤ Real.log N := by
    have h1 : ∑ p ∈ N.primeFactors, Real.log (p : ℝ) =
        Real.log ((∏ p ∈ N.primeFactors, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      intro p hp
      exact_mod_cast (Nat.pos_of_mem_primeFactors hp).ne'
    rw [h1]
    have hpos : 0 < ∏ p ∈ N.primeFactors, p :=
      Finset.prod_pos fun p hp => Nat.pos_of_mem_primeFactors hp
    exact Real.log_le_log (by exact_mod_cast hpos)
      (by exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N))
  have hlog0 : ∀ p ∈ N.primeFactors, 0 ≤ Real.log (p : ℝ) := fun p hp =>
    Real.log_nonneg (by exact_mod_cast (Nat.pos_of_mem_primeFactors hp))
  have hsub : (Finset.range K).filter (fun m => gbad N m ≠ 0) ⊆
      (N.primeFactors ×ˢ Finset.range K).image (fun x : ℕ × ℕ => x.1 ^ (x.2 + 1)) := by
    intro m hm
    obtain ⟨hmK, hg⟩ := Finset.mem_filter.mp hm
    obtain ⟨p, k, hp, hk, rfl, hpN⟩ := exists_prime_pow_of_gbad_ne_zero hg
    refine Finset.mem_image.mpr ⟨(p, k - 1), Finset.mem_product.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp, hpN, hN0⟩, ?_⟩, ?_⟩
    · have h1 : k < p ^ k := Nat.lt_pow_self hp.one_lt
      have h2 : p ^ k < K := Finset.mem_range.mp hmK
      exact Finset.mem_range.mpr (by omega)
    · show p ^ (k - 1 + 1) = p ^ k
      rw [Nat.sub_add_cancel hk]
  have h1ρ : 0 < 1 - ρ := by linarith
  calc ∑ m ∈ Finset.range K, gbad N m
      = ∑ m ∈ (Finset.range K).filter (fun m => gbad N m ≠ 0), gbad N m :=
        (Finset.sum_filter_ne_zero _).symm
    _ ≤ ∑ m ∈ (N.primeFactors ×ˢ Finset.range K).image
          (fun x : ℕ × ℕ => x.1 ^ (x.2 + 1)), gbad N m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => gbad_nonneg N m)
    _ ≤ ∑ x ∈ N.primeFactors ×ˢ Finset.range K, gbad N (x.1 ^ (x.2 + 1)) :=
        Finset.sum_image_le_of_nonneg (fun m _ => gbad_nonneg N m)
    _ = ∑ p ∈ N.primeFactors, ∑ a ∈ Finset.range K, gbad N (p ^ (a + 1)) :=
        Finset.sum_product _ _ _
    _ ≤ ∑ p ∈ N.primeFactors, ∑ a ∈ Finset.range K,
          Real.log p * ((N : ℝ) ^ ε * ρ ^ a) := by
        refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun a _ => ?_
        rw [hρ]
        exact gbad_prime_pow_le hN (Nat.prime_of_mem_primeFactors hp) hε hε1
    _ = ∑ p ∈ N.primeFactors,
          Real.log p * ((N : ℝ) ^ ε * ∑ a ∈ Finset.range K, ρ ^ a) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ ∑ p ∈ N.primeFactors, Real.log p * ((N : ℝ) ^ ε * (1 - ρ)⁻¹) := by
        refine Finset.sum_le_sum fun p hp => ?_
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hgeo (Real.rpow_nonneg hNpos.le ε)) (hlog0 p hp)
    _ = (∑ p ∈ N.primeFactors, Real.log p) * ((N : ℝ) ^ ε * (1 - ρ)⁻¹) := by
        rw [Finset.sum_mul]
    _ ≤ Real.log N * ((N : ℝ) ^ ε * (1 - ρ)⁻¹) :=
        mul_le_mul_of_nonneg_right hlog
          (mul_nonneg (Real.rpow_nonneg hNpos.le ε) (inv_nonneg.mpr h1ρ.le))

theorem tsum_gbad_le (N : ℕ) (hN : 1 ≤ N) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∑' m, gbad N m ≤ Real.log N * ((N : ℝ) ^ ε * (1 - ((2 : ℝ) ^ ε)⁻¹)⁻¹) :=
  Real.tsum_le_of_sum_range_le (gbad_nonneg N) (sum_range_gbad_le N hN ε hε hε1)

/-! ### The totient of the coprime part -/

theorem totient_coprimePart_mul_le {N m : ℕ} (hN : 1 ≤ N) (h : gbad N m ≠ 0) :
    Nat.totient (coprimePart N m) * N ≤ 2 * Nat.totient N * coprimePart N m := by
  obtain ⟨p, k, hp, hk, rfl, hpN⟩ := exists_prime_pow_of_gbad_ne_zero h
  have hN0 : N ≠ 0 := by omega
  have hvpos : 0 < N.factorization p := hp.factorization_pos_of_dvd hN0 hpN
  have hfilter : N.primeFactors.filter (fun l => l ∣ p ^ k) = {p} := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_singleton, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hl, _, _⟩, hlp⟩
      exact (Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow hlp)
    · rintro rfl
      exact ⟨⟨hp, hpN, hN0⟩, dvd_pow_self _ hk.ne'⟩
  have hmul := coprimePart_mul_compl N (p ^ k) hN0
  rw [hfilter, Finset.prod_singleton] at hmul
  have hcop : Nat.Coprime (coprimePart N (p ^ k)) (p ^ N.factorization p) :=
    Nat.Coprime.pow_right _
      (Nat.Coprime.coprime_dvd_right (dvd_pow_self p hk.ne') (coprimePart_coprime N (p ^ k)))
  have hφ : Nat.totient N = Nat.totient (coprimePart N (p ^ k)) *
      (p ^ (N.factorization p - 1) * (p - 1)) := by
    have h1 : Nat.totient (coprimePart N (p ^ k) * p ^ N.factorization p) =
        Nat.totient (coprimePart N (p ^ k)) * (p ^ (N.factorization p - 1) * (p - 1)) := by
      rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp hvpos]
    rw [hmul] at h1
    exact h1
  have hpv : p ^ N.factorization p ≤ 2 * (p ^ (N.factorization p - 1) * (p - 1)) := by
    have h2 : p ≤ 2 * (p - 1) := by
      have := hp.two_le
      omega
    calc p ^ N.factorization p = p ^ (N.factorization p - 1) * p := by
          rw [← pow_succ, Nat.sub_add_cancel hvpos]
      _ ≤ p ^ (N.factorization p - 1) * (2 * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = 2 * (p ^ (N.factorization p - 1) * (p - 1)) := by ring
  calc Nat.totient (coprimePart N (p ^ k)) * N
      = Nat.totient (coprimePart N (p ^ k)) *
          (coprimePart N (p ^ k) * p ^ N.factorization p) := by rw [hmul]
    _ ≤ Nat.totient (coprimePart N (p ^ k)) *
          (coprimePart N (p ^ k) * (2 * (p ^ (N.factorization p - 1) * (p - 1)))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpv)
    _ = 2 * Nat.totient N * coprimePart N (p ^ k) := by
        rw [hφ]
        ring

theorem coprimePart_mul_of_coprime {N m n : ℕ} (hn : Nat.Coprime n N) :
    coprimePart N (m * n) = coprimePart N m := by
  unfold coprimePart
  have hfilt : N.primeFactors.filter (fun p => ¬ p ∣ m * n) =
      N.primeFactors.filter (fun p => ¬ p ∣ m) := by
    refine Finset.filter_congr fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpN := Nat.dvd_of_mem_primeFactors hp
    have hpn : ¬ p ∣ n := by
      intro h
      have h1 : p ∣ Nat.gcd n N := Nat.dvd_gcd h hpN
      rw [Nat.Coprime.gcd_eq_one hn] at h1
      exact hpp.not_dvd_one h1
    rw [Nat.Prime.dvd_mul hpp]
    exact not_congr (or_iff_left hpn)
  rw [hfilt]

/-! ### Counting in a progression -/

theorem uterm_le (N : ℕ) (hN : 1 ≤ N) (n : ℕ) :
    uterm N n ≤ (Real.log N + 1) * Real.exp (-(10 / (N : ℝ))) ^ n := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have key : ∀ x : ℝ, 0 < x → ∀ l : ℝ, l ≤ Real.log N + x →
      l * Real.exp (20 * -x) ≤ (Real.log N + 1) * Real.exp (-(10 * x)) := by
    intro x hx l hl
    obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-(10 * x)) := ⟨_, rfl⟩
    have hE0 : 0 < E := by
      rw [hE]
      exact Real.exp_pos _
    have hE1 : E ≤ 1 := by
      rw [hE, Real.exp_le_one_iff]
      linarith
    have hEE : Real.exp (20 * -x) = E * E := by
      rw [hE, ← Real.exp_add]
      congr 1
      ring
    have hxE : x * E ≤ 1 := by
      have h1 : x ≤ Real.exp (10 * x) := by
        have := Real.add_one_le_exp (10 * x)
        linarith
      have h2 : Real.exp (10 * x) * E = 1 := by
        rw [hE, ← Real.exp_add]
        simp
      calc x * E ≤ Real.exp (10 * x) * E := mul_le_mul_of_nonneg_right h1 hE0.le
        _ = 1 := h2
    rw [hEE, ← hE]
    have a1 : l * (E * E) ≤ (Real.log N + x) * (E * E) :=
      mul_le_mul_of_nonneg_right hl (mul_nonneg hE0.le hE0.le)
    have a2 : Real.log N * (E * E) ≤ Real.log N * E :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hE0.le hE1) hlogN
    have a3 : x * E * E ≤ 1 * E := mul_le_mul_of_nonneg_right hxE hE0.le
    linarith
  rw [← Real.exp_nat_mul]
  unfold uterm
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ArithmeticFunction.map_zero, zero_mul]
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  · have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hxpos : 0 < (n : ℝ) / N := div_pos hnpos hNpos
    have h1 : vonMangoldt n ≤ Real.log N + (n : ℝ) / N := by
      have h2 : Real.log n = Real.log N + Real.log ((n : ℝ) / N) := by
        rw [Real.log_div hnpos.ne' hNpos.ne']
        ring
      calc vonMangoldt n ≤ Real.log n := vonMangoldt_le_log
        _ = Real.log N + Real.log ((n : ℝ) / N) := h2
        _ ≤ Real.log N + (n : ℝ) / N := by linarith [Real.log_le_self hxpos.le]
    have h3 := key ((n : ℝ) / N) hxpos (vonMangoldt n) h1
    have h4 : (n : ℝ) * -(10 / (N : ℝ)) = -(10 * ((n : ℝ) / N)) := by ring
    rw [h4]
    exact h3

theorem sum_progression_le (N : ℕ) (hN : 1 ≤ N) (Q : ℕ) (hQ : Q ∣ N) (c K : ℕ) :
    ∑ n ∈ Finset.range K, (if Q ∣ c + n then uterm N n else 0) ≤
      (Real.log N + 1) * (2 * (N : ℝ) / Q) := by
  classical
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hQpos : 0 < Q := Nat.pos_of_dvd_of_pos hQ (by omega)
  have hQle : Q ≤ N := Nat.le_of_dvd (by omega) hQ
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQpos
  have hQleR : (Q : ℝ) ≤ N := by exact_mod_cast hQle
  have hL : 0 ≤ Real.log N + 1 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN)
    linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.exp (-(10 / (N : ℝ))) := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact Real.exp_pos _
  have hr1 : r ≤ 1 := by
    rw [hr, Real.exp_le_one_iff]
    have : 0 < 10 / (N : ℝ) := by positivity
    linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (Q : ℝ) / N := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    exact div_pos hQR hNpos
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one hNpos]
    exact hQleR
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = r ^ Q := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by
    rw [hρ]
    exact pow_nonneg hr0.le _
  have hρexp : ρ = Real.exp (-(10 * t)) := by
    rw [hρ, hr, ht, ← Real.exp_nat_mul]
    congr 1
    ring
  have hρle : ρ ≤ 1 - t / 2 := by
    have h1 : 10 * t + 1 ≤ Real.exp (10 * t) := Real.add_one_le_exp (10 * t)
    have h2 : ρ ≤ (10 * t + 1)⁻¹ := by
      rw [hρexp, Real.exp_neg]
      exact inv_anti₀ (by linarith) h1
    have h3 : (10 * t + 1)⁻¹ ≤ 1 - t / 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hρ1 : ρ < 1 := by linarith
  have hgeo : (1 - ρ)⁻¹ ≤ 2 * (N : ℝ) / Q := by
    have h1 : t / 2 ≤ 1 - ρ := by linarith
    have h2 : (1 - ρ)⁻¹ ≤ (t / 2)⁻¹ := inv_anti₀ (by linarith) h1
    have h3 : (t / 2)⁻¹ = 2 * (N : ℝ) / Q := by
      rw [ht]
      field_simp
    linarith
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = (Finset.range K).filter (fun n => Q ∣ c + n) := ⟨_, rfl⟩
  have hstep1 : ∑ n ∈ Finset.range K, (if Q ∣ c + n then uterm N n else 0) =
      ∑ n ∈ S, uterm N n := by
    rw [hS, Finset.sum_filter]
  have hstep2 : ∑ n ∈ S, uterm N n ≤ ∑ n ∈ S, (Real.log N + 1) * ρ ^ (n / Q) := by
    refine Finset.sum_le_sum fun n _ => ?_
    have h1 := uterm_le N hN n
    rw [← hr] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hL)
    rw [hρ, ← pow_mul]
    exact pow_le_pow_of_le_one hr0.le hr1 (Nat.mul_div_le n Q)
  have hinj : Set.InjOn (fun n : ℕ => n / Q) (S : Set ℕ) := by
    intro n hn n' hn' hdiv
    rw [hS] at hn hn'
    have hn2 : Q ∣ c + n := (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2
    have hn2' : Q ∣ c + n' := (Finset.mem_filter.mp (Finset.mem_coe.mp hn')).2
    have hmod : n % Q = n' % Q := by
      have h3 : (c + n) % Q = (c + n') % Q := by
        rw [Nat.mod_eq_zero_of_dvd hn2, Nat.mod_eq_zero_of_dvd hn2']
      exact Nat.ModEq.add_left_cancel' c h3
    have hdiv' : n / Q = n' / Q := hdiv
    calc n = Q * (n / Q) + n % Q := (Nat.div_add_mod n Q).symm
      _ = Q * (n' / Q) + n' % Q := by rw [hdiv', hmod]
      _ = n' := Nat.div_add_mod n' Q
  have hsub : S.image (fun n : ℕ => n / Q) ⊆ Finset.range K := by
    intro j hj
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
    rw [hS] at hn
    have hnK : n < K := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.div_le_self n Q) hnK)
  have hstep3 : ∑ n ∈ S, ρ ^ (n / Q) ≤ (1 - ρ)⁻¹ := by
    calc ∑ n ∈ S, ρ ^ (n / Q) = ∑ j ∈ S.image (fun n : ℕ => n / Q), ρ ^ j :=
          (Finset.sum_image hinj).symm
      _ ≤ ∑ j ∈ Finset.range K, ρ ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hρ0 _)
      _ ≤ ∑' j : ℕ, ρ ^ j :=
          (summable_geometric_of_lt_one hρ0 hρ1).sum_le_tsum _ (fun _ _ => pow_nonneg hρ0 _)
      _ = (1 - ρ)⁻¹ := tsum_geometric_of_lt_one hρ0 hρ1
  calc ∑ n ∈ Finset.range K, (if Q ∣ c + n then uterm N n else 0)
      = ∑ n ∈ S, uterm N n := hstep1
    _ ≤ ∑ n ∈ S, (Real.log N + 1) * ρ ^ (n / Q) := hstep2
    _ = (Real.log N + 1) * ∑ n ∈ S, ρ ^ (n / Q) := by rw [Finset.mul_sum]
    _ ≤ (Real.log N + 1) * (2 * (N : ℝ) / Q) :=
        mul_le_mul_of_nonneg_left (hstep3.trans hgeo) hL

/-! ### The pointwise majorant and the box sums -/

/-- The majorant for pairs where `m` shares a prime with `N` and `n` does not. -/
noncomputable def D1 (N m n : ℕ) : ℝ :=
  gbad N m * (if Nat.Coprime n N then
    (if coprimePart N m ∣ m + n then uterm N n * (Nat.totient (coprimePart N m) : ℝ) else 0)
    else 0)

theorem D1_nonneg (N m n : ℕ) : 0 ≤ D1 N m n := by
  unfold D1
  refine mul_nonneg (gbad_nonneg N m) ?_
  split_ifs
  · exact mul_nonneg (uterm_nonneg N n) (Nat.cast_nonneg _)
  · exact le_rfl
  · exact le_rfl

theorem discTerm_nonneg (N m n : ℕ) : 0 ≤ discTerm N m n := by
  unfold discTerm
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)
      (Real.exp_pos _).le) (Nat.cast_nonneg _)
  · rw [mul_zero]

theorem discTerm_le (N m n : ℕ) (hN : 1 ≤ N) :
    discTerm N m n ≤ Real.exp 20 *
      (D1 N m n + D1 N n m + (Nat.totient N : ℝ) * (gbad N m * gbad N n)) := by
  have hN0 : N ≠ 0 := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hD1 := D1_nonneg N m n
  have hD1' := D1_nonneg N n m
  have hD2 : 0 ≤ (Nat.totient N : ℝ) * (gbad N m * gbad N n) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (gbad_nonneg N m) (gbad_nonneg N n))
  have he : 0 < Real.exp 20 := Real.exp_pos _
  have hum := uterm_nonneg N m
  have hun := uterm_nonneg N n
  have hE : vonMangoldt m * vonMangoldt n *
      Real.exp (20 * (1 - ((m + n : ℕ) : ℝ) / (N : ℝ))) =
        Real.exp 20 * (uterm N m * uterm N n) := by
    have h1 : 20 * (1 - ((m + n : ℕ) : ℝ) / (N : ℝ)) =
        20 + (20 * (-((m : ℝ) / (N : ℝ))) + 20 * (-((n : ℝ) / (N : ℝ)))) := by
      push_cast
      ring
    unfold uterm
    rw [h1, Real.exp_add, Real.exp_add]
    ring
  unfold discTerm
  split_ifs with hc hdvd
  · exact mul_nonneg he.le (by linarith)
  · rw [hE]
    by_cases hm : Nat.Coprime m N
    · by_cases hn : Nat.Coprime n N
      · exact absurd (Nat.Coprime.mul_right hm.symm hn.symm).symm hc
      · have hM : coprimePart N (m * n) = coprimePart N n := by
          rw [mul_comm]
          exact coprimePart_mul_of_coprime hm
        rw [hM] at hdvd ⊢
        have hdvd' : coprimePart N n ∣ n + m := by
          rw [add_comm]
          exact hdvd
        have hD : D1 N n m = uterm N n *
            (uterm N m * (Nat.totient (coprimePart N n) : ℝ)) := by
          unfold D1 gbad
          rw [if_neg hn, if_pos hm, if_pos hdvd']
        rw [hD]
        calc Real.exp 20 * (uterm N m * uterm N n) * (Nat.totient (coprimePart N n) : ℝ)
            = Real.exp 20 * (uterm N n * (uterm N m * (Nat.totient (coprimePart N n) : ℝ))) := by
              ring
          _ ≤ Real.exp 20 * (D1 N m n + uterm N n *
                (uterm N m * (Nat.totient (coprimePart N n) : ℝ)) +
                (Nat.totient N : ℝ) * (gbad N m * gbad N n)) :=
              mul_le_mul_of_nonneg_left (by linarith) he.le
    · by_cases hn : Nat.Coprime n N
      · have hM : coprimePart N (m * n) = coprimePart N m := coprimePart_mul_of_coprime hn
        rw [hM] at hdvd ⊢
        have hD : D1 N m n = uterm N m *
            (uterm N n * (Nat.totient (coprimePart N m) : ℝ)) := by
          unfold D1 gbad
          rw [if_neg hm, if_pos hn, if_pos hdvd]
        rw [hD]
        calc Real.exp 20 * (uterm N m * uterm N n) * (Nat.totient (coprimePart N m) : ℝ)
            = Real.exp 20 * (uterm N m * (uterm N n * (Nat.totient (coprimePart N m) : ℝ))) := by
              ring
          _ ≤ Real.exp 20 * (uterm N m *
                (uterm N n * (Nat.totient (coprimePart N m) : ℝ)) + D1 N n m +
                (Nat.totient N : ℝ) * (gbad N m * gbad N n)) :=
              mul_le_mul_of_nonneg_left (by linarith) he.le
      · have hgm : gbad N m = uterm N m := if_neg hm
        have hgn : gbad N n = uterm N n := if_neg hn
        have hφ : (Nat.totient (coprimePart N (m * n)) : ℝ) ≤ (Nat.totient N : ℝ) := by
          exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr (by omega))
            (Nat.totient_dvd_of_dvd (coprimePart_dvd N (m * n) hN0))
        rw [hgm, hgn]
        have huu : 0 ≤ uterm N m * uterm N n := mul_nonneg hum hun
        have h2 : uterm N m * uterm N n * (Nat.totient (coprimePart N (m * n)) : ℝ) ≤
            (Nat.totient N : ℝ) * (uterm N m * uterm N n) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hφ huu
        calc Real.exp 20 * (uterm N m * uterm N n) *
              (Nat.totient (coprimePart N (m * n)) : ℝ)
            = Real.exp 20 * (uterm N m * uterm N n *
                (Nat.totient (coprimePart N (m * n)) : ℝ)) := by ring
          _ ≤ Real.exp 20 * (D1 N m n + D1 N n m +
                (Nat.totient N : ℝ) * (uterm N m * uterm N n)) :=
              mul_le_mul_of_nonneg_left (by linarith) he.le
  · rw [mul_zero]
    exact mul_nonneg he.le (by linarith)

theorem sum_box_discTerm_le (N : ℕ) (hN : 1 ≤ N) (K : ℕ) :
    ∑ m ∈ Finset.range K, ∑ n ∈ Finset.range K, discTerm N m n ≤
      Real.exp 20 * (Nat.totient N : ℝ) *
        (8 * (Real.log N + 1) * (∑' m, gbad N m) + (∑' m, gbad N m) ^ 2) := by
  have hN0 : N ≠ 0 := by omega
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑' m, gbad N m := ⟨_, rfl⟩
  rw [← hB]
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log N + 1 := ⟨_, rfl⟩
  rw [← hLdef]
  have hsumK : ∑ m ∈ Finset.range K, gbad N m ≤ B := by
    rw [hB]
    exact (summable_gbad N hN).sum_le_tsum _ (fun m _ => gbad_nonneg N m)
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact tsum_nonneg (gbad_nonneg N)
  have hsK0 : 0 ≤ ∑ m ∈ Finset.range K, gbad N m :=
    Finset.sum_nonneg fun m _ => gbad_nonneg N m
  have hφ0 : (0 : ℝ) ≤ Nat.totient N := Nat.cast_nonneg _
  have hL : 0 ≤ L := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN)
    linarith
  have he : 0 < Real.exp 20 := Real.exp_pos _
  have hinner : ∀ m, ∑ n ∈ Finset.range K, D1 N m n ≤
      gbad N m * (4 * L * (Nat.totient N : ℝ)) := by
    intro m
    by_cases hg : gbad N m = 0
    · have h0 : ∀ n, D1 N m n = 0 := fun n => by
        unfold D1
        rw [hg, zero_mul]
      simp only [h0, Finset.sum_const_zero, hg, zero_mul, le_refl]
    · have hQdvd := coprimePart_dvd N m hN0
      have hQpos := coprimePart_pos N m
      have hprog := sum_progression_le N hN (coprimePart N m) hQdvd m K
      rw [← hLdef] at hprog
      have htot := totient_coprimePart_mul_le hN hg
      have hD : ∀ n, D1 N m n ≤ gbad N m * ((Nat.totient (coprimePart N m) : ℝ) *
          (if coprimePart N m ∣ m + n then uterm N n else 0)) := by
        intro n
        unfold D1
        refine mul_le_mul_of_nonneg_left ?_ (gbad_nonneg N m)
        split_ifs <;>
          first
            | exact le_of_eq (mul_comm _ _)
            | exact mul_nonneg (Nat.cast_nonneg _) (uterm_nonneg N n)
            | simp
      have h1 : (Nat.totient (coprimePart N m) : ℝ) * (N : ℝ) ≤
          2 * (Nat.totient N : ℝ) * (coprimePart N m : ℝ) := by exact_mod_cast htot
      have hQR : (0 : ℝ) < (coprimePart N m : ℝ) := by exact_mod_cast hQpos
      have h2 : (Nat.totient (coprimePart N m) : ℝ) * (2 * (N : ℝ) / (coprimePart N m : ℝ)) ≤
          4 * (Nat.totient N : ℝ) := by
        rw [← mul_div_assoc, div_le_iff₀ hQR]
        linarith
      calc ∑ n ∈ Finset.range K, D1 N m n
          ≤ ∑ n ∈ Finset.range K, gbad N m * ((Nat.totient (coprimePart N m) : ℝ) *
              (if coprimePart N m ∣ m + n then uterm N n else 0)) :=
            Finset.sum_le_sum fun n _ => hD n
        _ = gbad N m * ((Nat.totient (coprimePart N m) : ℝ) *
              ∑ n ∈ Finset.range K, (if coprimePart N m ∣ m + n then uterm N n else 0)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
        _ ≤ gbad N m * ((Nat.totient (coprimePart N m) : ℝ) *
              (L * (2 * (N : ℝ) / (coprimePart N m : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hprog (Nat.cast_nonneg _)) (gbad_nonneg N m)
        _ = gbad N m * (L * ((Nat.totient (coprimePart N m) : ℝ) *
              (2 * (N : ℝ) / (coprimePart N m : ℝ)))) := by ring
        _ ≤ gbad N m * (L * (4 * (Nat.totient N : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hL) (gbad_nonneg N m)
        _ = gbad N m * (4 * L * (Nat.totient N : ℝ)) := by ring
  have hA : ∑ m ∈ Finset.range K, ∑ n ∈ Finset.range K, D1 N m n ≤
      B * (4 * L * (Nat.totient N : ℝ)) := by
    calc ∑ m ∈ Finset.range K, ∑ n ∈ Finset.range K, D1 N m n
        ≤ ∑ m ∈ Finset.range K, gbad N m * (4 * L * (Nat.totient N : ℝ)) :=
          Finset.sum_le_sum fun m _ => hinner m
      _ = (∑ m ∈ Finset.range K, gbad N m) * (4 * L * (Nat.totient N : ℝ)) := by
          rw [Finset.sum_mul]
      _ ≤ B * (4 * L * (Nat.totient N : ℝ)) :=
          mul_le_mul_of_nonneg_right hsumK (mul_nonneg (mul_nonneg (by norm_num) hL) hφ0)
  have hA' : ∑ m ∈ Finset.range K, ∑ n ∈ Finset.range K, D1 N n m ≤
      B * (4 * L * (Nat.totient N : ℝ)) := by
    rw [Finset.sum_comm]
    exact hA
  have hC : ∑ m ∈ Finset.range K, ∑ n ∈ Finset.range K,
      (Nat.totient N : ℝ) * (gbad N m * gbad N n) ≤ (Nat.totient N : ℝ) * (B * B) := by
    have h1 : ∑ m ∈ Finset.range K, ∑ n ∈ Finset.range K,
        (Nat.totient N : ℝ) * (gbad N m * gbad N n) =
          (Nat.totient N : ℝ) * ((∑ m ∈ Finset.range K, gbad N m) *
            (∑ n ∈ Finset.range K, gbad N n)) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
    rw [h1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hsumK hsumK hsK0 hB0) hφ0
  have hsplit : ∑ m ∈ Finset.range K, ∑ n ∈ Finset.range K, Real.exp 20 *
      (D1 N m n + D1 N n m + (Nat.totient N : ℝ) * (gbad N m * gbad N n)) =
        Real.exp 20 * (∑ m ∈ Finset.range K, ∑ n ∈ Finset.range K, D1 N m n +
          ∑ m ∈ Finset.range K, ∑ n ∈ Finset.range K, D1 N n m +
          ∑ m ∈ Finset.range K, ∑ n ∈ Finset.range K,
            (Nat.totient N : ℝ) * (gbad N m * gbad N n)) := by
    simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  calc ∑ m ∈ Finset.range K, ∑ n ∈ Finset.range K, discTerm N m n
      ≤ ∑ m ∈ Finset.range K, ∑ n ∈ Finset.range K, Real.exp 20 *
          (D1 N m n + D1 N n m + (Nat.totient N : ℝ) * (gbad N m * gbad N n)) :=
        Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => discTerm_le N m n hN
    _ = Real.exp 20 * (∑ m ∈ Finset.range K, ∑ n ∈ Finset.range K, D1 N m n +
          ∑ m ∈ Finset.range K, ∑ n ∈ Finset.range K, D1 N n m +
          ∑ m ∈ Finset.range K, ∑ n ∈ Finset.range K,
            (Nat.totient N : ℝ) * (gbad N m * gbad N n)) := hsplit
    _ ≤ Real.exp 20 * (B * (4 * L * (Nat.totient N : ℝ)) +
          B * (4 * L * (Nat.totient N : ℝ)) + (Nat.totient N : ℝ) * (B * B)) :=
        mul_le_mul_of_nonneg_left (by linarith) he.le
    _ = Real.exp 20 * (Nat.totient N : ℝ) * (8 * L * B + B ^ 2) := by ring

theorem summable_and_tsum_le_of_box {f : ℕ × ℕ → ℝ} {c : ℝ} (hf : ∀ x, 0 ≤ f x)
    (h : ∀ K : ℕ, ∑ m ∈ Finset.range K, ∑ n ∈ Finset.range K, f (m, n) ≤ c) :
    Summable f ∧ ∑' x, f x ≤ c := by
  classical
  have hu : ∀ u : Finset (ℕ × ℕ), ∑ x ∈ u, f x ≤ c := by
    intro u
    obtain ⟨K1, hK1⟩ := (u.image Prod.fst).exists_nat_subset_range
    obtain ⟨K2, hK2⟩ := (u.image Prod.snd).exists_nat_subset_range
    have hsub : u ⊆ Finset.range (max K1 K2) ×ˢ Finset.range (max K1 K2) := by
      intro x hx
      have h1 := Finset.mem_range.mp (hK1 (Finset.mem_image_of_mem Prod.fst hx))
      have h2 := Finset.mem_range.mp (hK2 (Finset.mem_image_of_mem Prod.snd hx))
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (lt_of_lt_of_le h1 (le_max_left _ _)),
          Finset.mem_range.mpr (lt_of_lt_of_le h2 (le_max_right _ _))⟩
    calc ∑ x ∈ u, f x
        ≤ ∑ x ∈ Finset.range (max K1 K2) ×ˢ Finset.range (max K1 K2), f x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hf x)
      _ = ∑ m ∈ Finset.range (max K1 K2), ∑ n ∈ Finset.range (max K1 K2), f (m, n) :=
          Finset.sum_product _ _ _
      _ ≤ c := h _
  exact ⟨summable_of_sum_le hf hu, Real.tsum_le_of_sum_le hf hu⟩

/-- The size of `B = Σ gbad` and of `log N + 1` in terms of `X = N^δ`. -/
theorem gbad_size (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (N : ℕ) (hN : 1 ≤ N) :
    Real.log N + 1 ≤ (1 / δ + 1) * (N : ℝ) ^ δ ∧
      ∑' m, gbad N m ≤ ((1 - ((2 : ℝ) ^ δ)⁻¹)⁻¹ / δ) * ((N : ℝ) ^ δ * (N : ℝ) ^ δ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hX1 : 1 ≤ (N : ℝ) ^ δ := Real.one_le_rpow hN1 hδ.le
  have hlog : Real.log N ≤ (N : ℝ) ^ δ / δ := Real.log_le_rpow_div (by linarith) hδ
  have h2δ : 1 < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
  have hc2 : 0 ≤ (1 - ((2 : ℝ) ^ δ)⁻¹)⁻¹ := by
    have : ((2 : ℝ) ^ δ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2δ
    exact inv_nonneg.mpr (by linarith)
  constructor
  · calc Real.log N + 1 ≤ (N : ℝ) ^ δ / δ + (N : ℝ) ^ δ := add_le_add hlog hX1
      _ = (1 / δ + 1) * (N : ℝ) ^ δ := by ring
  · calc ∑' m, gbad N m
        ≤ Real.log N * ((N : ℝ) ^ δ * (1 - ((2 : ℝ) ^ δ)⁻¹)⁻¹) := tsum_gbad_le N hN δ hδ hδ1
      _ ≤ (N : ℝ) ^ δ / δ * ((N : ℝ) ^ δ * (1 - ((2 : ℝ) ^ δ)⁻¹)⁻¹) :=
          mul_le_mul_of_nonneg_right hlog (mul_nonneg (by linarith) hc2)
      _ = ((1 - ((2 : ℝ) ^ δ)⁻¹)⁻¹ / δ) * ((N : ℝ) ^ δ * (N : ℝ) ^ δ) := by ring

theorem discrepancy_bound_aux :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      Summable (fun p : ℕ × ℕ => discTerm N p.1 p.2) ∧
        ∑' p : ℕ × ℕ, discTerm N p.1 p.2 ≤ C * (Nat.totient N : ℝ) * (N : ℝ) ^ ε := by
  intro ε hε
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (ε / 4) 1 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδdef]
    exact lt_min (by linarith) one_pos
  have hδ1 : δ ≤ 1 := by
    rw [hδdef]
    exact min_le_right _ _
  have hδε : 4 * δ ≤ ε := by
    have : δ ≤ ε / 4 := by
      rw [hδdef]
      exact min_le_left _ _
    linarith
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = 1 / δ + 1 := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ c3 : ℝ, c3 = (1 - ((2 : ℝ) ^ δ)⁻¹)⁻¹ / δ := ⟨_, rfl⟩
  have hc1pos : 0 < c1 := by
    rw [hc1]
    positivity
  have hc3pos : 0 < c3 := by
    have h2δ : 1 < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ0
    have : ((2 : ℝ) ^ δ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2δ
    rw [hc3]
    exact div_pos (inv_pos.mpr (by linarith)) hδ0
  refine ⟨Real.exp 20 * (8 * c1 * c3 + c3 ^ 2), by positivity, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨hLle, hBle⟩ := gbad_size δ hδ0 hδ1 N hN
  rw [← hc1] at hLle
  rw [← hc3] at hBle
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (N : ℝ) ^ δ := ⟨_, rfl⟩
  rw [← hX] at hLle hBle
  have hX1 : 1 ≤ X := by
    rw [hX]
    exact Real.one_le_rpow hN1 hδ0.le
  have hX4 : X ^ 4 ≤ (N : ℝ) ^ ε := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑' m, gbad N m := ⟨_, rfl⟩
  rw [← hB] at hBle
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact tsum_nonneg (gbad_nonneg N)
  have hL0 : 0 ≤ Real.log N + 1 := by
    have := Real.log_nonneg hN1
    linarith
  have hφ0 : (0 : ℝ) ≤ Nat.totient N := Nat.cast_nonneg _
  have hX0 : 0 ≤ X := by linarith
  have hmain : 8 * (Real.log N + 1) * B + B ^ 2 ≤ (8 * c1 * c3 + c3 ^ 2) * (N : ℝ) ^ ε := by
    have h1 : (Real.log N + 1) * B ≤ c1 * X * (c3 * (X * X)) :=
      mul_le_mul hLle hBle hB0 (mul_nonneg hc1pos.le hX0)
    have h2 : B * B ≤ c3 * (X * X) * (c3 * (X * X)) :=
      mul_le_mul hBle hBle hB0 (mul_nonneg hc3pos.le (mul_nonneg hX0 hX0))
    have h3 : X ^ 3 ≤ X ^ 4 := pow_le_pow_right₀ hX1 (by norm_num)
    have h4 : 0 ≤ c1 * c3 := mul_nonneg hc1pos.le hc3pos.le
    have h5 : c1 * c3 * X ^ 3 ≤ c1 * c3 * X ^ 4 := mul_le_mul_of_nonneg_left h3 h4
    have h6 : 0 ≤ 8 * c1 * c3 + c3 ^ 2 := by positivity
    calc 8 * (Real.log N + 1) * B + B ^ 2
        = 8 * ((Real.log N + 1) * B) + B * B := by ring
      _ ≤ 8 * (c1 * X * (c3 * (X * X))) + c3 * (X * X) * (c3 * (X * X)) := by linarith
      _ = 8 * (c1 * c3 * X ^ 3) + c3 ^ 2 * X ^ 4 := by ring
      _ ≤ 8 * (c1 * c3 * X ^ 4) + c3 ^ 2 * X ^ 4 := by linarith
      _ = (8 * c1 * c3 + c3 ^ 2) * X ^ 4 := by ring
      _ ≤ (8 * c1 * c3 + c3 ^ 2) * (N : ℝ) ^ ε := mul_le_mul_of_nonneg_left hX4 h6
  have hbox : ∀ K : ℕ, ∑ m ∈ Finset.range K, ∑ n ∈ Finset.range K,
      (fun p : ℕ × ℕ => discTerm N p.1 p.2) (m, n) ≤
        Real.exp 20 * (8 * c1 * c3 + c3 ^ 2) * (Nat.totient N : ℝ) * (N : ℝ) ^ ε := by
    intro K
    have h1 := sum_box_discTerm_le N hN K
    rw [← hB] at h1
    calc ∑ m ∈ Finset.range K, ∑ n ∈ Finset.range K, discTerm N m n
        ≤ Real.exp 20 * (Nat.totient N : ℝ) * (8 * (Real.log N + 1) * B + B ^ 2) := h1
      _ ≤ Real.exp 20 * (Nat.totient N : ℝ) * ((8 * c1 * c3 + c3 ^ 2) * (N : ℝ) ^ ε) :=
          mul_le_mul_of_nonneg_left hmain (mul_nonneg (Real.exp_pos _).le hφ0)
      _ = Real.exp 20 * (8 * c1 * c3 + c3 ^ 2) * (Nat.totient N : ℝ) * (N : ℝ) ^ ε := by ring
  exact summable_and_tsum_le_of_box (fun p => discTerm_nonneg N p.1 p.2) hbox

end GouB2
