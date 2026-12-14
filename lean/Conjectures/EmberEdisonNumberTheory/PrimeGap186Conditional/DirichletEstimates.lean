import Conjectures.EmberEdisonNumberTheory.PrimeGap186Conditional.Preliminaries

/-
SPDX-License-Identifier: Apache-2.0
Copyright OpenAI and contributors.
Adapted from https://github.com/openai/PrimeGaps186/blob/61340d0b74163003b32756bb16e91d9209a5e330/PrimeGaps186.lean.
-/

private alias gap186AddLeAdd := add_le_add
private alias gap186AddPow := add_pow
private alias gap186IntegralComplexOfReal := integral_complex_ofReal
private alias gap186IntegralOneDivOfPos := integral_one_div_of_pos
private alias gap186MapNeZero := map_ne_zero
private alias gap186MulInvRev := mul_inv_rev
private alias gap186NeZeroOfDvdNeZero := ne_zero_of_dvd_ne_zero
private alias gap186NegApply := neg_apply
private alias gap186PermOfProdEqProd := perm_of_prod_eq_prod
private abbrev gap186Primorial := primorial
private alias gap186SumApply := sum_apply
private alias gap186TendstoRpowAtTop := tendsto_rpow_atTop
private alias gap186TsumSubtype := tsum_subtype

open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise

open MeasureTheory AddChar Filter Metric

namespace PrimeGap186

section

open Set

theorem dickmanRho_unique (f : ℝ → ℝ)
    (hcont : ContinuousOn f (Set.Ici 0))
    (hinit : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = 1)
    (hdelay : ∀ x : ℝ, 1 < x →
      HasDerivAt f (-(f (x - 1) / x)) x) :
    Set.EqOn f dickmanRho (Set.Ici 0) := by
  obtain ⟨_, hrinit, hrcont, _, hrdelay, _, _, _⟩ := dickmanRho_analytic
  have step (n : ℕ) : ∀ x ∈ Icc (0 : ℝ) ((n : ℝ) + 1), f x = dickmanRho x := by
    induction n with
    | zero =>
        intro x hx
        have hx' : x ∈ Icc (0 : ℝ) 1 := by simpa only [Nat.cast_zero, zero_add] using hx
        exact (hinit x hx').trans (hrinit x hx').symm
    | succ n ih =>
        intro x hx
        by_cases hx1 : x ≤ 1
        · exact (hinit x ⟨hx.1, hx1⟩).trans (hrinit x ⟨hx.1, hx1⟩).symm
        have h1x : 1 ≤ x := (lt_of_not_ge hx1).le
        have hc : ContinuousOn (fun t => f t - dickmanRho t) (Icc 1 x) :=
          (hcont.sub hrcont).mono (fun t ht => zero_le_one.trans ht.1)
        have hd : ∀ t ∈ Ioo 1 x, HasDerivAt (fun u => f u - dickmanRho u) 0 t := by
          intro t ht
          have htarg : t - 1 ∈ Icc (0 : ℝ) ((n : ℝ) + 1) := by
            constructor
            · linarith [ht.1]
            · push_cast at hx
              linarith [ht.2, hx.2]
          have h := (hdelay t ht.1).sub (hrdelay t ht.1)
          rw [ih (t - 1) htarg] at h
          simpa only [Pi.sub_apply, sub_self] using! h
        have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h1x hc hd
          (intervalIntegrable_const (c := (0 : ℝ)))
        have he : f 1 - dickmanRho 1 = 0 := by
          rw [hinit 1 ⟨zero_le_one, le_rfl⟩, hrinit 1 ⟨zero_le_one, le_rfl⟩, sub_self]
        simp only [intervalIntegral.integral_zero, he, sub_zero] at hi
        exact sub_eq_zero.mp hi.symm
  intro x hx
  exact step ⌈x⌉₊ x ⟨hx, by linarith [Nat.le_ceil x]⟩

theorem dickmanDirectedGrid_eq_replicate_of_initial (p : ℤ) (M J : ℕ) (h : M = 0 ∨ J ≤ M) :
    dickmanDirectedGrid p M J = Array.replicate (J + 1) (1, 1) := by
  induction J with
  | zero => rfl
  | succ J ih =>
      change (if M = 0 ∨ J < M then (dickmanDirectedGrid p M J).push (1, 1)
        else (dickmanDirectedGrid p M J).push _) = _
      rw [ite_eq_left (show M = 0 ∨ J < M by omega),
        ih (by omega), ← Array.replicate_succ]

theorem dickmanDirectedGrid_getD_initial (p : ℤ) (M J i : ℕ) (hi : i ≤ J) (hiM : i ≤ M) :
    (dickmanDirectedGrid p M J).getD i (1, 1) = (1, 1) := by
  rw [directedGrid_get_prefix p M i J hi,
    dickmanDirectedGrid_eq_replicate_of_initial p M i (Or.inr hiM),
    Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  simp

theorem dickmanDirectedGrid_getD_default_independent (p : ℤ) (M J i : ℕ) (hi : i ≤ J)
    (d e : ℚ × ℚ) :
    (dickmanDirectedGrid p M J).getD i d =
      (dickmanDirectedGrid p M J).getD i e := by
  have hb : i < (dickmanDirectedGrid p M J).size := by rw [directedGrid_size]; omega
  exact (Array.getElem_eq_getD (h := hb) d).symm.trans
    (Array.getElem_eq_getD (h := hb) e)

theorem dickmanDirectedGrid_recurrence_indices_lt_size (p : ℤ) (M j : ℕ) (hM : 0 < M) (hj : M ≤ j) :
    j < (dickmanDirectedGrid p M j).size ∧
      j - M < (dickmanDirectedGrid p M j).size ∧
      j + 1 - M < (dickmanDirectedGrid p M j).size ∧
      (M = 1 → j + 1 - M = j) ∧
      (j = M → j - M = 0 ∧ j + 1 - M = 1) := by
  rw [directedGrid_size]
  omega

theorem dickmanDirectedGrid_succ_of_active (p : ℤ) (M j : ℕ) (hM : 0 < M) (hj : M ≤ j) :
    let G := dickmanDirectedGrid p M j
    let lower : ℚ :=
      (G.getD j (1, 1)).1 - (G.getD (j - M) (1, 1)).2 / (2 * (j : ℚ)) -
        (G.getD (j + 1 - M) (1, 1)).2 / (2 * ((j : ℚ) + 1))
    let upper : ℚ :=
      (G.getD j (1, 1)).2 - (G.getD (j - M) (1, 1)).1 / (2 * (j : ℚ)) -
        (G.getD (j + 1 - M) (1, 1)).1 / (2 * ((j : ℚ) + 1)) +
        1 / (2 * (M : ℚ) ^ 3)
    dickmanDirectedGrid p M (j + 1) =
      G.push (max 0 (lower.toDyadic p).toRat,
        min 1 (-(((-upper).toDyadic p).toRat))) := by
  intro G lower upper
  change (if M = 0 ∨ j < M then G.push (1, 1) else
    G.push (max 0 (lower.toDyadic p).toRat,
      min 1 (-(((-upper).toDyadic p).toRat)))) = _
  rw [ite_eq_right (show ¬ (M = 0 ∨ j < M) by omega)]

theorem toDyadic_toRat_eq_floor_div_and_neg (q : ℚ) (p : ℤ) :
    (q.toDyadic p).toRat = (⌊q * 2 ^ p⌋ : ℚ) / 2 ^ p ∧
      -(((-q).toDyadic p).toRat) = -((⌊(-q) * 2 ^ p⌋ : ℚ) / 2 ^ p) :=
  ⟨Rat.toRat_toDyadic q p, congrArg Neg.neg (Rat.toRat_toDyadic (-q) p)⟩

theorem toDyadic_outward_rounding_error_bounds (q : ℚ) (p : ℤ) :
    0 ≤ q - (q.toDyadic p).toRat ∧
      q - (q.toDyadic p).toRat < (2 : ℚ) ^ (-p) ∧
      0 ≤ -(((-q).toDyadic p).toRat) - q ∧
      -(((-q).toDyadic p).toRat) - q < (2 : ℚ) ^ (-p) := by
  have h (x : ℚ) : 0 ≤ x - (x.toDyadic p).toRat ∧
      x - (x.toDyadic p).toRat < (2 : ℚ) ^ (-p) := by
    have hlo := Rat.toRat_toDyadic_le (x := x) (prec := p)
    have hhi := Rat.lt_toRat_toDyadic_add (x := x) (prec := p)
    rw [Dyadic.toRat_add, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow] at hhi
    norm_num only [Int.cast_one, one_mul] at hhi
    constructor <;> linarith
  obtain ⟨hl0, hl1⟩ := h q
  obtain ⟨hu0, hu1⟩ := h (-q)
  exact ⟨hl0, hl1, by linarith, by linarith⟩

theorem dickman_grid_physical_scaling (M : ℕ) (hM : 0 < M) (h : ℚ) (hh : 0 < h) (t : ℝ) :
    (((M : ℚ) * h : ℚ) : ℝ) = (M : ℝ) * (h : ℝ) ∧
      (t * (h : ℝ)) / (((M : ℚ) * h : ℚ) : ℝ) = t / (M : ℝ) ∧
      ((h ^ 3 / (12 * ((M : ℚ) * h) ^ 2) : ℚ) : ℝ) =
        (h : ℝ) / (12 * (M : ℝ) ^ 2) := by
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hM
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hh
  push_cast
  refine ⟨rfl, mul_div_mul_right _ _ hhR, ?_⟩
  field_simp

end

section
open scoped ArithmeticFunction.vonMangoldt

noncomputable def twistedChebyshevSum
    (x q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 x,
    χ n * (ArithmeticFunction.vonMangoldt n : ℂ)

noncomputable def coprimeTwistedChebyshevSum
    (x q r : ℕ) (χ : DirichletCharacter ℂ r) : ℂ :=
  ∑ n ∈ Finset.Icc 1 x with Nat.Coprime n q,
    χ n * (ArithmeticFunction.vonMangoldt n : ℂ)

theorem dirichletCharacter_eq_primitiveCharacter_of_coprime
    {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ}
    (hn : Nat.Coprime n q) :
    χ n = χ.primitiveCharacter n := by
  have hi : IsCoprime (n : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr hn
  have h := χ.primitiveCharacter_apply_of_isCoprime hi
  simpa using h.symm

theorem twistedChebyshevSum_eq_coprime_add_nonCoprime
    (x q r : ℕ) (χ : DirichletCharacter ℂ r) :
    twistedChebyshevSum x r χ =
      coprimeTwistedChebyshevSum x q r χ +
        ∑ n ∈ Finset.Icc 1 x with ¬Nat.Coprime n q,
          χ n * (ArithmeticFunction.vonMangoldt n : ℂ) := by
  rw [twistedChebyshevSum, coprimeTwistedChebyshevSum]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

theorem nonCoprimeTwistedChebyshevSum_eq_zero
    (x q : ℕ) (χ : DirichletCharacter ℂ q) :
    (∑ n ∈ Finset.Icc 1 x with ¬Nat.Coprime n q,
      χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) = 0 := by
  apply Finset.sum_eq_zero
  intro n hn
  have hn_not_coprime : ¬Nat.Coprime n q := (Finset.mem_filter.mp hn).2
  have hn_nonunit : ¬IsUnit (n : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]
    exact hn_not_coprime
  rw [MulChar.map_nonunit χ hn_nonunit, zero_mul]

theorem twistedChebyshevSum_eq_coprime
    (x q : ℕ) (χ : DirichletCharacter ℂ q) :
    twistedChebyshevSum x q χ = coprimeTwistedChebyshevSum x q q χ := by
  rw [twistedChebyshevSum_eq_coprime_add_nonCoprime,
    nonCoprimeTwistedChebyshevSum_eq_zero, add_zero]

theorem coprimeTwistedChebyshevSum_eq_primitive
    {x q : ℕ} (χ : DirichletCharacter ℂ q) :
    coprimeTwistedChebyshevSum x q q χ =
      coprimeTwistedChebyshevSum x q χ.conductor χ.primitiveCharacter := by
  unfold coprimeTwistedChebyshevSum
  apply Finset.sum_congr rfl
  intro n hn
  have hn_coprime : Nat.Coprime n q := (Finset.mem_filter.mp hn).2
  rw [dirichletCharacter_eq_primitiveCharacter_of_coprime χ hn_coprime]

theorem primitiveTwistedChebyshevSum_eq_add_correction
    (x q : ℕ) (χ : DirichletCharacter ℂ q) :
    twistedChebyshevSum x χ.conductor χ.primitiveCharacter =
      twistedChebyshevSum x q χ +
        ∑ n ∈ Finset.Icc 1 x with ¬Nat.Coprime n q,
          χ.primitiveCharacter n *
            (ArithmeticFunction.vonMangoldt n : ℂ) := by
  rw [twistedChebyshevSum_eq_coprime_add_nonCoprime]
  rw [← coprimeTwistedChebyshevSum_eq_primitive χ]
  rw [← twistedChebyshevSum_eq_coprime]

noncomputable def primePowerCorrectionSum
    (x q r : ℕ) (χ : DirichletCharacter ℂ r) : ℂ :=
  ∑ n ∈ Finset.Icc 1 x with IsPrimePow n ∧ ¬Nat.Coprime n q,
    χ n * (Real.log (n.minFac : ℝ) : ℂ)

theorem nonCoprimeTwistedChebyshevSum_eq_primePowerCorrectionSum
    (x q r : ℕ) (χ : DirichletCharacter ℂ r) :
    (∑ n ∈ Finset.Icc 1 x with ¬Nat.Coprime n q,
      χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) =
      primePowerCorrectionSum x q r χ := by
  unfold primePowerCorrectionSum
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hpp : IsPrimePow n
  · simp only [ArithmeticFunction.vonMangoldt_apply, ite_eq_left hpp]
    by_cases hcop : Nat.Coprime n q
    · simp [hcop, hpp]
    · simp [hcop, hpp]
  · simp only [ArithmeticFunction.vonMangoldt_apply, ite_eq_right hpp]
    simp [hpp]

theorem minFac_dvd_of_isPrimePow_not_coprime
    {n q : ℕ} (hn : IsPrimePow n) (hnot : ¬Nat.Coprime n q) :
    n.minFac ∣ q := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hn
  have hnotp : ¬Nat.Coprime p q := by
    intro hcp
    apply hnot
    exact (Nat.coprime_pow_left_iff hk p q).2 hcp
  have hpdvd : p ∣ q := by
    by_contra hpdvd
    exact hnotp (hp.coprime_iff_not_dvd.mpr hpdvd)
  rw [hp.pow_minFac hk.ne']
  exact hpdvd

theorem not_coprime_iff_minFac_dvd_of_isPrimePow
    {n q : ℕ} (hn : IsPrimePow n) :
    ¬Nat.Coprime n q ↔ n.minFac ∣ q := by
  constructor
  · exact minFac_dvd_of_isPrimePow_not_coprime hn
  · intro hdiv hcop
    have hmin_coprime : Nat.Coprime n.minFac q :=
      hcop.coprime_dvd_left (Nat.minFac_dvd n)
    exact (Nat.minFac_prime hn.ne_one).coprime_iff_not_dvd.mp hmin_coprime hdiv

theorem primitiveTwistedChebyshevSum_eq_add_primePowerCorrection
    (x q : ℕ) (χ : DirichletCharacter ℂ q) :
    twistedChebyshevSum x χ.conductor χ.primitiveCharacter =
      twistedChebyshevSum x q χ +
        primePowerCorrectionSum x q χ.conductor χ.primitiveCharacter := by
  rw [primitiveTwistedChebyshevSum_eq_add_correction]
  rw [nonCoprimeTwistedChebyshevSum_eq_primePowerCorrectionSum]

noncomputable def centeredTwistedChebyshevSum
    (x q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  letI : DecidableEq (DirichletCharacter ℂ q) := Classical.decEq _
  twistedChebyshevSum x q χ -
    if χ = 1 then (Chebyshev.psi (x : ℝ) : ℂ) else 0

theorem centeredTwistedChebyshevSum_one (x : ℕ) :
    centeredTwistedChebyshevSum x 1
      (1 : DirichletCharacter ℂ 1) = 0 := by
  rw [centeredTwistedChebyshevSum, ite_eq_left rfl, sub_eq_zero]
  rw [twistedChebyshevSum, Chebyshev.psi, Nat.floor_natCast]
  have hinterval : Finset.Icc 1 x = Finset.Ioc 0 x := by
    simpa using Finset.Icc_succ_left_eq_Ioc 0 x
  rw [hinterval]
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hu : IsUnit (n : ZMod 1) :=
    ⟨1, Subsingleton.elim _ _⟩
  rw [MulChar.one_apply hu]
  simp

end

noncomputable def primePowerCorrectionMass (x q : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 x with IsPrimePow n ∧ ¬Nat.Coprime n q,
    Real.log (n.minFac : ℝ)

def primePowerCorrectionPairs (x q : ℕ) : Finset (ℕ × ℕ) :=
  (q.primeFactors ×ˢ Finset.Icc 1 x).filter fun pk => pk.1 ^ pk.2 ≤ x

theorem primePowerCorrectionMass_eq_pair_sum
    {x q : ℕ} (hq : q ≠ 0) :
    primePowerCorrectionMass x q =
      ∑ pk ∈ primePowerCorrectionPairs x q,
        Real.log (pk.1 : ℝ) := by
  rw [primePowerCorrectionMass, primePowerCorrectionPairs]
  apply Finset.sum_bij
      (fun n _ => (n.minFac, n.factorization n.minFac))
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnx, hpp, hncop⟩
    have hnx_bounds : 1 ≤ n ∧ n ≤ x := Finset.mem_Icc.mp hnx
    have hp : Nat.Prime n.minFac := Nat.minFac_prime hpp.ne_one
    have hk : 0 < n.factorization n.minFac := by
      rw [pos_iff_ne_zero]
      intro hkzero
      apply hpp.ne_one
      simpa [hkzero] using hpp.minFac_pow_factorization_eq.symm
    have hpow := hpp.minFac_pow_factorization_eq
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨Nat.mem_primeFactors.mpr
        ⟨hp, minFac_dvd_of_isPrimePow_not_coprime hpp hncop, hq⟩,
      Finset.mem_Icc.mpr
        ⟨hk, (Nat.lt_pow_self hp.one_lt).le.trans
          (hpow.trans_le hnx_bounds.2)⟩⟩,
      hpow.trans_le hnx_bounds.2⟩
  · intro n₁ hn₁ n₂ hn₂ hpair
    have hpp₁ : IsPrimePow n₁ := (Finset.mem_filter.mp hn₁).2.1
    have hpp₂ : IsPrimePow n₂ := (Finset.mem_filter.mp hn₂).2.1
    have hpow₁ := hpp₁.minFac_pow_factorization_eq
    have hpow₂ := hpp₂.minFac_pow_factorization_eq
    calc
      n₁ = n₁.minFac ^ n₁.factorization n₁.minFac := hpow₁.symm
      _ = n₂.minFac ^ n₂.factorization n₂.minFac :=
        congrArg (fun z : ℕ × ℕ => z.1 ^ z.2) hpair
      _ = n₂ := hpow₂
  · rintro ⟨p, k⟩ hpk
    rcases Finset.mem_filter.mp hpk with ⟨hprod, hpow⟩
    rcases Finset.mem_product.mp hprod with ⟨hpq, hkx⟩
    have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hpq
    have hpdvd : p ∣ q := Nat.dvd_of_mem_primeFactors hpq
    have hk : 0 < k := (Finset.mem_Icc.mp hkx).1
    have hpp : IsPrimePow (p ^ k) :=
      (isPrimePow_nat_iff (p ^ k)).mpr ⟨p, k, hp, hk, rfl⟩
    have hncop : ¬Nat.Coprime (p ^ k) q := by
      rw [not_coprime_iff_minFac_dvd_of_isPrimePow hpp,
        hp.pow_minFac hk.ne']
      exact hpdvd
    have hone : 1 ≤ p ^ k := one_le_pow₀ hp.one_le
    have hnmem : p ^ k ∈
        (Finset.Icc 1 x).filter
          (fun n => IsPrimePow n ∧ ¬Nat.Coprime n q) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hone, hpow⟩, hpp, hncop⟩
    refine ⟨p ^ k, hnmem, ?_⟩
    simp [hp.pow_minFac hk.ne', hp.factorization_pow]
  · intro n hn
    rfl

theorem sum_prime_powers_log_le_log
    {x p : ℕ} (hx : 2 ≤ x) (hp : Nat.Prime p) :
    (∑ k ∈ Finset.Icc 1 x with p ^ k ≤ x,
      Real.log (p : ℝ)) ≤ Real.log (x : ℝ) := by
  have hx0 : x ≠ 0 := by omega
  have hfilter :
      (Finset.Icc 1 x).filter (fun k => p ^ k ≤ x) =
        Finset.Icc 1 (p.log x) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk1, _⟩, hpow⟩
      exact ⟨hk1, Nat.le_log_of_pow_le hp.one_lt hpow⟩
    · rintro ⟨hk1, hklog⟩
      have hpow : p ^ k ≤ x :=
        (Nat.le_log_iff_pow_le hp.one_lt hx0).mp hklog
      have hkx : k ≤ x :=
        (Nat.lt_pow_self hp.one_lt).le.trans hpow
      exact ⟨⟨hk1, hkx⟩, hpow⟩
  rw [hfilter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hlogp : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast hp.one_lt)
  have hnatlog : (p.log x : ℝ) ≤ Real.log (x : ℝ) / Real.log (p : ℝ) := by
    simpa [Real.logb] using Real.natLog_le_logb x p
  have hmul := mul_le_mul_of_nonneg_right hnatlog hlogp.le
  field_simp [hlogp.ne'] at hmul
  simpa [Nat.cast_ofNat] using hmul

theorem primePowerCorrectionMass_le_log_mul_card_primeFactors
    {x q : ℕ} (hx : 2 ≤ x) (hq : 1 ≤ q) :
    primePowerCorrectionMass x q ≤
      Real.log (x : ℝ) * (q.primeFactors.card : ℝ) := by
  have hq0 : q ≠ 0 := by omega
  rw [primePowerCorrectionMass_eq_pair_sum hq0]
  calc
    (∑ pk ∈ primePowerCorrectionPairs x q,
        Real.log (pk.1 : ℝ)) =
        ∑ p ∈ q.primeFactors,
          ∑ k ∈ Finset.Icc 1 x with p ^ k ≤ x,
            Real.log (p : ℝ) := by
      simp only [primePowerCorrectionPairs, Finset.sum_filter,
        Finset.sum_product]
    _ ≤ ∑ p ∈ q.primeFactors, Real.log (x : ℝ) := by
      apply Finset.sum_le_sum
      intro p hpq
      exact sum_prime_powers_log_le_log hx
        (Nat.prime_of_mem_primeFactors hpq)
    _ = Real.log (x : ℝ) * (q.primeFactors.card : ℝ) := by
      simp [Finset.sum_const, mul_comm]

theorem card_primeFactors_le_two_mul_log
    {q : ℕ} (hq : 1 ≤ q) :
    (q.primeFactors.card : ℝ) ≤ 2 * Real.log (q : ℝ) := by
  have hq0 : q ≠ 0 := by omega
  have htwo_prod : 2 ^ q.primeFactors.card ≤
      ∏ p ∈ q.primeFactors, p := by
    apply Finset.pow_card_le_prod
    intro p hpq
    exact (Nat.prime_of_mem_primeFactors hpq).two_le
  have hprod_q : (∏ p ∈ q.primeFactors, p) ≤ q :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
  have hpow_q : 2 ^ q.primeFactors.card ≤ q := htwo_prod.trans hprod_q
  have hlog_le : Real.log ((2 ^ q.primeFactors.card : ℕ) : ℝ) ≤
      Real.log (q : ℝ) := by
    apply Real.log_le_log
    · positivity
    · exact_mod_cast hpow_q
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog_le
  have hhalf_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢
    exact h
  have hcard_half : (q.primeFactors.card : ℝ) * (1 / 2) ≤
      (q.primeFactors.card : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hhalf_log_two (by positivity)
  nlinarith

theorem norm_primePowerCorrectionSum_le_mass
    (x q r : ℕ) (χ : DirichletCharacter ℂ r) :
    ‖primePowerCorrectionSum x q r χ‖ ≤
      primePowerCorrectionMass x q := by
  unfold primePowerCorrectionSum primePowerCorrectionMass
  refine norm_sum_le_of_le _ fun n _ => ?_
  rw [norm_mul, Complex.norm_of_nonneg (Real.log_natCast_nonneg _)]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (χ.norm_le_one (n : ZMod r))
      (Real.log_natCast_nonneg n.minFac)

theorem norm_primePowerCorrectionSum_le_log_mul_sq
    {x q r : ℕ} (χ : DirichletCharacter ℂ r)
    (hx : 2 ≤ x) (hq : 1 ≤ q) :
    ‖primePowerCorrectionSum x q r χ‖ ≤
      (Real.log ((q * x : ℕ) : ℝ)) ^ 2 := by
  have hlogx : 0 ≤ Real.log (x : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
  have hcard := card_primeFactors_le_two_mul_log hq
  have hcard_mul :
      Real.log (x : ℝ) * (q.primeFactors.card : ℝ) ≤
        Real.log (x : ℝ) * (2 * Real.log (q : ℝ)) :=
    mul_le_mul_of_nonneg_left hcard hlogx
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hx0 : (x : ℝ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
  calc
    ‖primePowerCorrectionSum x q r χ‖ ≤
        primePowerCorrectionMass x q :=
      norm_primePowerCorrectionSum_le_mass x q r χ
    _ ≤ Real.log (x : ℝ) * (q.primeFactors.card : ℝ) :=
      primePowerCorrectionMass_le_log_mul_card_primeFactors hx hq
    _ ≤ Real.log (x : ℝ) * (2 * Real.log (q : ℝ)) := hcard_mul
    _ ≤ (Real.log (q : ℝ) + Real.log (x : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg (Real.log (q : ℝ) - Real.log (x : ℝ))]
    _ = (Real.log ((q * x : ℕ) : ℝ)) ^ 2 := by
      rw [Nat.cast_mul, Real.log_mul hq0 hx0]

theorem norm_primitiveTwistedChebyshevSum_sub_le_log_mul_sq
    {x q : ℕ} (χ : DirichletCharacter ℂ q)
    (hx : 2 ≤ x) (hq : 1 ≤ q) :
    ‖twistedChebyshevSum x χ.conductor χ.primitiveCharacter -
        twistedChebyshevSum x q χ‖ ≤
      (Real.log ((q * x : ℕ) : ℝ)) ^ 2 := by
  rw [primitiveTwistedChebyshevSum_eq_add_primePowerCorrection]
  simpa using
    norm_primePowerCorrectionSum_le_log_mul_sq χ.primitiveCharacter hx hq

section
open Complex

section DirichletLZeroDivisor
theorem analyticOnNhd_LFunction_of_nontrivial
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) Set.univ :=
  fun z _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt z

theorem LFunction_ne_zero_function_of_nontrivial
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    DirichletCharacter.LFunction χ ≠ 0 :=
  fun hzero => (χ.LFunction_ne_zero_of_one_le_re (.inl hχ)
    (s := 2) (by norm_num)) (congrFun hzero 2)

theorem analyticOrderAt_LFunction_ne_top
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (s : ℂ) :
    analyticOrderAt (DirichletCharacter.LFunction χ) s ≠ ⊤ := by
  rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s
    (fun z => analyticOnNhd_LFunction_of_nontrivial hχ z (Set.mem_univ z))]
  exact LFunction_ne_zero_function_of_nontrivial hχ

end DirichletLZeroDivisor

theorem divisor_LFunction_apply_eq_analyticOrderNatAt
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {U : Set ℂ} {s : ℂ} (hsU : s ∈ U) :
    MeromorphicOn.divisor (DirichletCharacter.LFunction χ) U s =
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) s : ℤ) := by
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply
    ((analyticOnNhd_LFunction_of_nontrivial hχ).mono (Set.subset_univ U)) hsU]
  have hfinite := analyticOrderAt_LFunction_ne_top hχ s
  rw [← Nat.cast_analyticOrderNatAt hfinite, ENat.map_natCast,
    WithTop.untop₀_coe]

theorem mem_support_divisor_LFunction_iff
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {U : Set ℂ} {s : ℂ} (hsU : s ∈ U) :
    s ∈ (MeromorphicOn.divisor (DirichletCharacter.LFunction χ) U).support ↔
      DirichletCharacter.LFunction χ s = 0 := by
  rw [Function.mem_support,
    MeromorphicOn.AnalyticOnNhd.divisor_apply
      ((analyticOnNhd_LFunction_of_nontrivial hχ).mono (Set.subset_univ U)) hsU]
  have htop := analyticOrderAt_LFunction_ne_top hχ s
  lift analyticOrderAt (DirichletCharacter.LFunction χ) s to ℕ using htop
    with n hn
  simp only [ENat.map_natCast, WithTop.untop₀_coe]
  constructor
  · intro hnInt
    have hnNat : n ≠ 0 := by exact_mod_cast hnInt
    have horder : analyticOrderAt (DirichletCharacter.LFunction χ) s ≠ 0 := by
      rw [← hn]
      exact_mod_cast hnNat
    exact ((DirichletCharacter.differentiable_LFunction hχ).analyticAt s
      |>.analyticOrderAt_ne_zero).mp horder
  · intro hzero
    have horder : analyticOrderAt (DirichletCharacter.LFunction χ) s ≠ 0 :=
      ((DirichletCharacter.differentiable_LFunction hχ).analyticAt s
        |>.analyticOrderAt_ne_zero).mpr hzero
    rw [← hn] at horder
    exact_mod_cast horder

theorem divisor_LFunction_nonneg
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (U : Set ℂ) :
    0 ≤ MeromorphicOn.divisor (DirichletCharacter.LFunction χ) U :=
  MeromorphicOn.AnalyticOnNhd.divisor_nonneg
    ((analyticOnNhd_LFunction_of_nontrivial hχ).mono (Set.subset_univ U))

theorem divisor_LFunction_closedBall_support_finite
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (c : ℂ) (R : ℝ) :
    (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
      (Metric.closedBall c R)).support.Finite :=
  ((analyticOnNhd_LFunction_of_nontrivial hχ).mono
    (Set.subset_univ (Metric.closedBall c R))).meromorphicOn
      |>.divisor_support_finite_of_subset (isCompact_closedBall c R)
        Set.Subset.rfl

theorem one_le_divisor_LFunction_of_zero
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {U : Set ℂ} {s : ℂ}
    (hsU : s ∈ U) (hsZero : DirichletCharacter.LFunction χ s = 0) :
    1 ≤ MeromorphicOn.divisor (DirichletCharacter.LFunction χ) U s := by
  have hne : MeromorphicOn.divisor
      (DirichletCharacter.LFunction χ) U s ≠ 0 :=
    Function.mem_support.mp
      ((mem_support_divisor_LFunction_iff hχ hsU).2 hsZero)
  have hnonneg : 0 ≤ MeromorphicOn.divisor
      (DirichletCharacter.LFunction χ) U s :=
    (divisor_LFunction_nonneg hχ U) s
  omega

end

section
open Complex Set

theorem mem_dirichletExplicitFormulaCandidateSingularities_iff
    {N : ℕ} [NeZero N] {chi : DirichletCharacter ℂ N}
    {z w rho : ℂ} :
    rho ∈ ({pntCandidate | pntCandidate ∈ Complex.Rectangle (z) (w) ∧
             (((chi) = 1 ∧ pntCandidate = 1) ∨
               ((pntCandidate ≠ 1 ∨ (chi) ≠ 1) ∧
                 DirichletCharacter.LFunction (chi) pntCandidate = 0))}) ↔
      rho ∈ Complex.Rectangle z w ∧
        ((chi = 1 ∧ rho = 1) ∨
          ((rho ≠ 1 ∨ chi ≠ 1) ∧
            DirichletCharacter.LFunction chi rho = 0)) :=
  Iff.rfl

theorem dirichletExplicitFormulaCandidateSingularities_finite
    {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N)
    (z w : ℂ) :
    (({pntCandidate | pntCandidate ∈ Complex.Rectangle (z) (w) ∧
        (((chi) = 1 ∧ pntCandidate = 1) ∨
          ((pntCandidate ≠ 1 ∨ (chi) ≠ 1) ∧
            DirichletCharacter.LFunction (chi) pntCandidate = 0))})).Finite := by
  have finiteZeros : ∀ (f : ℂ → ℂ),
      Differentiable ℂ f → f ≠ 0 →
      {s | s ∈ Complex.Rectangle z w ∧ f s = 0}.Finite := by
    intro f hf hne
    let U := Complex.Rectangle z w
    have hA : AnalyticOnNhd ℂ f U := fun s _ => hf.analyticAt s
    have hfiniteSupport :
        (MeromorphicOn.divisor f U).support.Finite :=
      hA.meromorphicOn.divisor_support_finite_of_subset
        (isCompact_uIcc.reProdIm isCompact_uIcc) Set.Subset.rfl
    apply hfiniteSupport.subset
    rintro s ⟨hsU, hfs⟩
    have htop : analyticOrderAt f s ≠ ⊤ := by
      rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s
        (fun u => hf.analyticAt u)]
      exact hne
    have horder : analyticOrderAt f s ≠ 0 :=
      (hf.analyticAt s).analyticOrderAt_ne_zero.mpr hfs
    rw [Function.mem_support,
      MeromorphicOn.AnalyticOnNhd.divisor_apply hA hsU]
    lift analyticOrderAt f s to ℕ using htop with n hn
    simp only [ENat.map_natCast, WithTop.untop₀_coe]
    exact_mod_cast horder
  by_cases hchi : chi = 1
  · subst chi
    let G : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar₁ N
    have hGne : G ≠ 0 := by
      intro hzero
      have hGone : G 1 = 0 := by rw [hzero]; rfl
      exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero N hGone
    have hGfinite := finiteZeros G
      (by simpa [G] using
        DirichletCharacter.differentiable_LFunctionTrivChar₁ N)
      hGne
    apply (hGfinite.union (Set.finite_singleton (1 : ℂ))).subset
    rintro rho ⟨hrhoRect, hpole | hzero⟩
    · exact Set.mem_union_right _ hpole.2
    · have hrhoOne : rho ≠ 1 := hzero.1.resolve_right (by simp)
      have htrivZero :
          DirichletCharacter.LFunctionTrivChar N rho = 0 :=
        hzero.2
      apply Set.mem_union_left
      refine ⟨hrhoRect, ?_⟩
      dsimp only [G]
      rw [DirichletCharacter.LFunctionTrivChar₁,
        Function.update_of_ne hrhoOne, htrivZero, mul_zero]
  · have hLne : DirichletCharacter.LFunction chi ≠ 0 := by
      intro hzero
      have htwo : DirichletCharacter.LFunction chi (2 : ℂ) = 0 := by
        rw [hzero]
        rfl
      exact (chi.LFunction_ne_zero_of_one_le_re
        (.inl hchi) (by norm_num)) htwo
    apply (finiteZeros (DirichletCharacter.LFunction chi)
      (DirichletCharacter.differentiable_LFunction hchi) hLne).subset
    rintro rho ⟨hrhoRect, hpole | hzero⟩
    · exact (hchi hpole.1).elim
    · exact ⟨hrhoRect, hzero.2⟩

end

section
open Complex

section InducingEulerProduct
local instance inducingEulerProductConductorNeZero
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) :
    NeZero chi.conductor :=
  ⟨chi.conductor_ne_zero⟩

end InducingEulerProduct
end

section
open Complex

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi

noncomputable def inducingEulerProduct
    {q : ℕ}
    (chi : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∏ p ∈ q.primeFactors,
    (1 - chi.primitiveCharacter p * (p : ℂ) ^ (-s))

end

section
open Complex

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi

section InducingEulerProduct
theorem primitiveCharacter_ne_one_of_ne_one
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (hchi : chi ≠ 1) :
    chi.primitiveCharacter ≠ 1 := by
  rwa [ne_eq, ← DirichletCharacter.changeLevel_eq_one_iff
    (χ := chi.primitiveCharacter) chi.conductor_dvd_level, chi.changeLevel_primitiveCharacter]

theorem norm_character_mul_cpow_lt_one
    {d : ℕ} (psi : DirichletCharacter ℂ d)
    (p : ℕ) (hp : p.Prime) (s : ℂ) (hs : 0 < s.re) :
    ‖psi p * (p : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, neg_re]
  exact (mul_le_of_le_one_left (by positivity) (psi.norm_le_one _)).trans_lt
    (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith))

theorem inducingEulerFactor_ne_zero_of_re_pos
    {d : ℕ} (psi : DirichletCharacter ℂ d)
    (p : ℕ) (hp : p.Prime) (s : ℂ) (hs : 0 < s.re) :
    (1 : ℂ) - psi p * (p : ℂ) ^ (-s) ≠ 0 := by
  intro hzero
  have hw : psi p * (p : ℂ) ^ (-s) = 1 :=
    (sub_eq_zero.mp hzero).symm
  have hnorm := norm_character_mul_cpow_lt_one psi p hp s hs
  rw [hw, norm_one] at hnorm
  exact (lt_irrefl 1) hnorm

theorem differentiableAt_inducingEulerFactor
    {d : ℕ} (psi : DirichletCharacter ℂ d)
    (p : ℕ) (hp : p.Prime) (s : ℂ) :
    DifferentiableAt ℂ
      (fun z : ℂ => 1 - psi p * (p : ℂ) ^ (-z)) s :=
  ((hasDerivAt_const s (1 : ℂ)).sub
    (((hasDerivAt_neg' s).const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr hp.ne_zero))).const_mul
        (psi p))).differentiableAt

end InducingEulerProduct
end

section
open Complex

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
theorem LFunction_eq_inducingPrimitive_mul_inducingEulerProduct
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    {s : ℂ} (hguard : chi ≠ 1 ∨ s ≠ 1) :
    DirichletCharacter.LFunction chi s =
      DirichletCharacter.LFunction chi.primitiveCharacter s *
        inducingEulerProduct chi s := by
  have hprimitiveGuard : chi.primitiveCharacter ≠ 1 ∨ s ≠ 1 :=
    hguard.imp (primitiveCharacter_ne_one_of_ne_one chi) id
  calc
    DirichletCharacter.LFunction chi s =
        DirichletCharacter.LFunction
          (DirichletCharacter.changeLevel chi.conductor_dvd_level
            chi.primitiveCharacter) s := by
      rw [chi.changeLevel_primitiveCharacter]
    _ = DirichletCharacter.LFunction chi.primitiveCharacter s *
        ∏ p ∈ q.primeFactors,
          (1 - chi.primitiveCharacter p * (p : ℂ) ^ (-s)) :=
      DirichletCharacter.LFunction_changeLevel chi.conductor_dvd_level
        chi.primitiveCharacter hprimitiveGuard
    _ = _ := rfl

theorem inducingEulerProduct_ne_zero_of_re_pos
    {q : ℕ} (chi : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) :
    inducingEulerProduct chi s ≠ 0 := by
  rw [inducingEulerProduct, Finset.prod_ne_zero_iff]
  intro p hp
  exact inducingEulerFactor_ne_zero_of_re_pos chi.primitiveCharacter p
    (Nat.prime_of_mem_primeFactors hp) s hs

theorem differentiable_inducingEulerProduct
    {q : ℕ} (chi : DirichletCharacter ℂ q) :
    Differentiable ℂ (inducingEulerProduct chi) := by
  intro s
  unfold inducingEulerProduct
  exact .fun_finsetProd fun p hp =>
    differentiableAt_inducingEulerFactor chi.primitiveCharacter p
      (Nat.prime_of_mem_primeFactors hp) s

end

section
open Complex

section InducingEulerProductZeroGeometry
theorem re_eq_zero_of_inducingEulerFactor_eq_zero
    {d : ℕ} (psi : DirichletCharacter ℂ d)
    (p : ℕ) (hp : p.Prime) (s : ℂ)
    (hzero : (1 : ℂ) - psi p * (p : ℂ) ^ (-s) = 0) :
    s.re = 0 := by
  have hprod : psi p * (p : ℂ) ^ (-s) = 1 :=
    (sub_eq_zero.mp hzero).symm
  have hpsi : psi p ≠ 0 := by
    intro h
    rw [h, zero_mul] at hprod
    exact zero_ne_one hprod
  have hpUnit : IsUnit (p : ZMod d) :=
    MulChar.apply_ne_zero_iff.mp hpsi
  have hpsiNorm : ‖psi p‖ = 1 := by
    rw [psi.toUnitHom_eq_char' hpUnit]
    exact psi.unit_norm_eq_one hpUnit.unit
  have hnorm := congrArg norm hprod
  rw [norm_mul, hpsiNorm, one_mul, norm_one,
    Complex.norm_natCast_cpow_of_pos hp.pos, neg_re] at hnorm
  have hpow : (p : ℝ) ^ (-s.re) = (p : ℝ) ^ (0 : ℝ) := by
    simpa using hnorm
  have hbasePos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hbaseNeOne : (p : ℝ) ≠ 1 := by exact_mod_cast hp.ne_one
  have : -s.re = 0 :=
    (Real.rpow_right_inj hbasePos hbaseNeOne).mp hpow
  linarith

end InducingEulerProductZeroGeometry

theorem re_eq_zero_of_inducingEulerProduct_eq_zero
    {q : ℕ}
    (chi : DirichletCharacter ℂ q) {rho : ℂ}
    (hzero : inducingEulerProduct chi rho = 0) :
    rho.re = 0 := by
  rw [inducingEulerProduct, Finset.prod_eq_zero_iff] at hzero
  obtain ⟨p, hpMem, hpZero⟩ := hzero
  exact re_eq_zero_of_inducingEulerFactor_eq_zero chi.primitiveCharacter p
    (Nat.prime_of_mem_primeFactors hpMem) rho hpZero

theorem inducingEulerProduct_zero_mem_closedBall_radiusThree
    {q : ℕ}
    (chi : DirichletCharacter ℂ q) {rho : ℂ} (t : ℝ)
    (hzero : inducingEulerProduct chi rho = 0)
    (hheight : |rho.im - t| ≤ 1) :
    rho ∈ closedBall ((2 : ℂ) + t * I) 3 := by
  have hre : rho.re = 0 :=
    re_eq_zero_of_inducingEulerProduct_eq_zero chi hzero
  have hx : (rho.re - 2) ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [hre]
    norm_num
  have hy : (rho.im - t) ^ 2 ≤ (1 : ℝ) ^ 2 :=
    sq_le_sq.mpr (by simpa using hheight)
  rw [mem_closedBall, Complex.dist_eq, Complex.norm_def, Real.sqrt_le_iff]
  constructor
  · norm_num
  · rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, sub_zero, Complex.sub_im, Complex.add_im]
    norm_num
    nlinarith

end

section
open Finset

section PrimitiveGaussSum
theorem sum_star_mul_dft {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (∑ k : ZMod q, star (ZMod.dft f k) * ZMod.dft f k) =
      (q : ℂ) * ∑ j : ZMod q, star (f j) * f j := by
  classical
  have hstar (x : ZMod q) :
      star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
    simpa only [Complex.star_def] using
      (AddChar.map_neg_eq_conj ZMod.stdAddChar x).symm
  simp only [ZMod.dft_apply, smul_eq_mul, star_sum, star_mul]
  simp_rw [hstar]
  simp only [neg_neg]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  have hsummand (i k : ZMod q) :
      star (f j) * ZMod.stdAddChar (j * k) *
          (ZMod.stdAddChar (-(i * k)) * f i) =
        (star (f j) * f i) * ZMod.stdAddChar (k * (j - i)) := by
    calc
      _ = (star (f j) * f i) *
          (ZMod.stdAddChar (j * k) * ZMod.stdAddChar (-(i * k))) := by ring
      _ = (star (f j) * f i) *
          ZMod.stdAddChar (j * k + -(i * k)) := by rw [map_add_eq_mul]
      _ = _ := by
        rw [show j * k + -(i * k) = k * (j - i) by ring]
  simp_rw [hsummand, ← Finset.mul_sum]
  simp_rw [AddChar.sum_mulShift (ψ := ZMod.stdAddChar) _
    (ZMod.isPrimitive_stdAddChar q)]
  simp only [sub_eq_zero, ZMod.card, Nat.cast_ite, Nat.cast_zero,
    mul_ite, mul_zero]
  simp [eq_comm]
  ring

end PrimitiveGaussSum

theorem sum_norm_sq_dft {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (∑ k : ZMod q, ‖ZMod.dft f k‖ ^ 2) =
      (q : ℝ) * ∑ j : ZMod q, ‖f j‖ ^ 2 := by
  have h := sum_star_mul_dft f
  rw [Complex.star_def] at h
  simp_rw [← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

theorem sum_norm_sq_dirichletCharacter {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    (∑ j : ZMod q, ‖χ j‖ ^ 2) = (Nat.totient q : ℝ) := by
  classical
  have h := MulChar.sum_one_eq_card_units (R := ZMod q) (R' := ℂ)
  rw [← MulChar.inv_mul χ] at h
  simp only [MulChar.mul_apply, ← MulChar.star_apply', Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    ZMod.card_units_eq_totient] at h
  exact_mod_cast h

theorem norm_gaussSum_stdAddChar_of_isPrimitive {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt q := by
  have hmassNeg :
      (∑ k : ZMod q, ‖χ⁻¹ (-k)‖ ^ 2) = (Nat.totient q : ℝ) := by
    calc
      _ = ∑ k : ZMod q, ‖χ⁻¹ k‖ ^ 2 :=
        Equiv.sum_comp (Equiv.neg (ZMod q)) (fun k ↦ ‖χ⁻¹ k‖ ^ 2)
      _ = (Nat.totient q : ℝ) := sum_norm_sq_dirichletCharacter χ⁻¹
  have hparseval := sum_norm_sq_dft (f := fun j ↦ χ j)
  simp_rw [hχ.fourierTransform_eq_inv_mul_gaussSum, norm_mul, mul_pow] at hparseval
  rw [← Finset.sum_mul, hmassNeg,
    sum_norm_sq_dirichletCharacter χ] at hparseval
  have htotient : (Nat.totient q : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.totient_pos.mpr
      (Nat.pos_of_ne_zero (NeZero.ne q))))
  have hsquare : ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = (q : ℝ) := by
    apply mul_left_cancel₀ htotient
    calc
      (Nat.totient q : ℝ) * ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 =
          (q : ℝ) * Nat.totient q := hparseval
      _ = (Nat.totient q : ℝ) * q := by ring
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg q),
    norm_nonneg (gaussSum χ ZMod.stdAddChar), Real.sqrt_nonneg (q : ℝ)]

theorem primitive_fourier_expansion {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (n : ZMod q) :
    (∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar (a * n)) =
      χ n * gaussSum χ⁻¹ ZMod.stdAddChar := by
  have hχinv : χ⁻¹.IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
    exact hχ
  have hfourier := hχinv.fourierTransform_eq_inv_mul_gaussSum (-n)
  simpa only [ZMod.dft_apply, smul_eq_mul, mul_neg, neg_neg, inv_inv,
    mul_comm] using hfourier

theorem primitive_fourier_expansion_div {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (n : ZMod q) :
    χ n = (∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar (a * n)) /
      gaussSum χ⁻¹ ZMod.stdAddChar := by
  have hχinv : χ⁻¹.IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
    exact hχ
  have hnorm := norm_gaussSum_stdAddChar_of_isPrimitive χ⁻¹ hχinv
  have hgauss : gaussSum χ⁻¹ ZMod.stdAddChar ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hnorm
    have hqpos : (0 : ℝ) < q := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    nlinarith [Real.sqrt_pos.2 hqpos]
  rw [primitive_fourier_expansion χ hχ n,
    mul_div_cancel_right₀ _ hgauss]

end

section
open Complex

section PrimitiveFunctionalEquation
theorem gammaFactor_inv_one_sub_ne_zero
    {q : ℕ} (chi : DirichletCharacter ℂ q) {s : ℂ}
    (hs : s.re ≤ (1 / 2 : ℝ)) :
    DirichletCharacter.gammaFactor chi⁻¹ (1 - s) ≠ 0 := by
  rcases chi⁻¹.even_or_odd with heven | hodd
  · rw [heven.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  · rw [hodd.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)

end PrimitiveFunctionalEquation

theorem norm_rootNumber_of_isPrimitive
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive) :
    ‖DirichletCharacter.rootNumber chi‖ = 1 := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
  rw [DirichletCharacter.rootNumber, norm_div, norm_div,
    norm_gaussSum_stdAddChar_of_isPrimitive chi hchi, norm_pow,
    Complex.norm_I, one_pow, div_one,
    Complex.norm_natCast_cpow_of_pos hqpos]
  simp [Real.sqrt_eq_rpow, hq0]

theorem LFunction_eq_functionalEquation_of_isPrimitive
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (s : ℂ) (hs : s.re ≤ (1 / 2 : ℝ)) :
    DirichletCharacter.LFunction chi s =
      (q : ℂ) ^ ((1 / 2 : ℂ) - s) *
        DirichletCharacter.rootNumber chi *
        DirichletCharacter.LFunction chi⁻¹ (1 - s) *
        (DirichletCharacter.gammaFactor chi⁻¹ (1 - s) /
          DirichletCharacter.gammaFactor chi s) := by
  have hqne : q ≠ 1 := Nat.ne_of_gt hq
  have hcompleted :
      DirichletCharacter.completedLFunction chi s =
        (q : ℂ) ^ ((1 / 2 : ℂ) - s) *
          DirichletCharacter.rootNumber chi *
          DirichletCharacter.completedLFunction chi⁻¹ (1 - s) := by
    convert hchi.completedLFunction_one_sub (1 - s) using 1 <;> ring_nf
  have hgamma := gammaFactor_inv_one_sub_ne_zero chi hs
  have hreflected :
      DirichletCharacter.completedLFunction chi⁻¹ (1 - s) =
        DirichletCharacter.LFunction chi⁻¹ (1 - s) *
          DirichletCharacter.gammaFactor chi⁻¹ (1 - s) := by
    symm
    exact (eq_div_iff hgamma).mp
      (DirichletCharacter.LFunction_eq_completed_div_gammaFactor chi⁻¹
        (1 - s) (.inr hqne))
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor chi s (.inr hqne),
    hcompleted, hreflected]
  ring

theorem norm_LFunction_eq_functionalEquation_of_isPrimitive
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (s : ℂ) (hs : s.re ≤ (1 / 2 : ℝ)) :
    ‖DirichletCharacter.LFunction chi s‖ =
      (q : ℝ) ^ ((1 : ℝ) / 2 - s.re) *
        ‖DirichletCharacter.LFunction chi⁻¹ (1 - s)‖ *
        ‖DirichletCharacter.gammaFactor chi⁻¹ (1 - s) /
          DirichletCharacter.gammaFactor chi s‖ := by
  rw [LFunction_eq_functionalEquation_of_isPrimitive hq chi hchi s hs,
    norm_mul, norm_mul, norm_mul, norm_rootNumber_of_isPrimitive chi hchi,
    Complex.norm_natCast_cpow_of_pos (Nat.zero_lt_of_lt hq)]
  norm_num

end

section
open Complex

section DirichletExplicitFormulaVerticalEdges
local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi

end DirichletExplicitFormulaVerticalEdges
end

section
open Complex

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi

section DirichletExplicitFormulaVerticalEdges
theorem gammaFactor_ne_zero_of_re_eq_neg_nat_sub_half
    {q : ℕ} (chi : DirichletCharacter ℂ q)
    (N : ℕ) {s : ℂ} (hs : s.re = -(N : ℝ) - 1 / 2) :
    DirichletCharacter.gammaFactor chi s ≠ 0 := by
  rcases chi.even_or_odd with heven | hodd
  · rw [heven.gammaFactor_def, ne_eq, Gammaℝ_eq_zero_iff, not_exists]
    intro n hn
    have hre := congrArg Complex.re hn
    norm_num at hre
    rw [hs] at hre
    have hnat : 2 * N + 1 = 4 * n := by
      exact_mod_cast (by linarith : (2 : ℝ) * N + 1 = 4 * n)
    omega
  · rw [hodd.gammaFactor_def, ne_eq, Gammaℝ_eq_zero_iff, not_exists]
    intro n hn
    have hre := congrArg Complex.re hn
    norm_num at hre
    rw [hs] at hre
    have hnat : 2 * N = 4 * n + 1 := by
      exact_mod_cast (by linarith : (2 : ℝ) * N = 4 * n + 1)
    omega

theorem gammaFactor_ne_zero_of_re_pos
    {q : ℕ} (chi : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.gammaFactor chi s ≠ 0 := by
  rcases chi.even_or_odd with heven | hodd
  · rw [heven.gammaFactor_def]
    exact Gammaℝ_ne_zero_of_re_pos hs
  · rw [hodd.gammaFactor_def]
    exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)

theorem primitive_LFunction_ne_zero_of_re_eq_neg_nat_sub_half
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (N : ℕ) {s : ℂ} (hs : s.re = -(N : ℝ) - 1 / 2) :
    DirichletCharacter.LFunction chi s ≠ 0 := by
  have hs0 : s ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [zero_re] at hre
    rw [hs] at hre
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hs1 : s ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [one_re] at hre
    rw [hs] at hre
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hreflected0 : 1 - s ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm hs1)
  have hreflected1 : 1 - s ≠ 1 := by
    intro h
    apply hs0
    linear_combination -h
  have hgamma : DirichletCharacter.gammaFactor chi s ≠ 0 :=
    gammaFactor_ne_zero_of_re_eq_neg_nat_sub_half chi N hs
  have hgammaReflected :
      DirichletCharacter.gammaFactor chi⁻¹ (1 - s) ≠ 0 :=
    gammaFactor_ne_zero_of_re_pos chi⁻¹ (by
      simp only [sub_re, one_re]
      rw [hs]
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith)
  have hreflectedL :
      DirichletCharacter.LFunction chi⁻¹ (1 - s) ≠ 0 :=
    (chi⁻¹).LFunction_ne_zero_of_one_le_re (.inr hreflected1) (by
      simp only [sub_re, one_re]
      rw [hs]
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith)
  have hreflectedCompleted :
      DirichletCharacter.completedLFunction chi⁻¹ (1 - s) ≠ 0 := by
    have heq :
        DirichletCharacter.completedLFunction chi⁻¹ (1 - s) =
          DirichletCharacter.LFunction chi⁻¹ (1 - s) *
            DirichletCharacter.gammaFactor chi⁻¹ (1 - s) := by
      symm
      exact (eq_div_iff hgammaReflected).mp
        (DirichletCharacter.LFunction_eq_completed_div_gammaFactor chi⁻¹
          (1 - s) (.inl hreflected0))
    rw [heq]
    exact mul_ne_zero hreflectedL hgammaReflected
  have hbase : (q : ℂ) ^ ((1 - s) - 1 / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr
      (.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))
  have hroot : DirichletCharacter.rootNumber chi ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [norm_rootNumber_of_isPrimitive chi hchi]
    exact one_ne_zero
  have hcompleted :
      DirichletCharacter.completedLFunction chi s ≠ 0 := by
    have hfun := hchi.completedLFunction_one_sub (1 - s)
    rw [show 1 - (1 - s) = s by ring] at hfun
    rw [hfun]
    exact mul_ne_zero (mul_ne_zero hbase hroot) hreflectedCompleted
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor chi s
    (.inl hs0)]
  exact div_ne_zero hcompleted hgamma

theorem LFunction_ne_zero_of_re_eq_neg_nat_sub_half
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (N : ℕ)
    {s : ℂ} (hs : s.re = -(N : ℝ) - 1 / 2) :
    DirichletCharacter.LFunction chi s ≠ 0 := by
  have hs1 : s ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [one_re] at hre
    rw [hs] at hre
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  rw [LFunction_eq_inducingPrimitive_mul_inducingEulerProduct chi (.inr hs1)]
  apply mul_ne_zero
  · exact primitive_LFunction_ne_zero_of_re_eq_neg_nat_sub_half
      chi.primitiveCharacter chi.primitiveCharacter_isPrimitive N hs
  · intro hproduct
    have hre := re_eq_zero_of_inducingEulerProduct_eq_zero chi hproduct
    rw [hs] at hre
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith

end DirichletExplicitFormulaVerticalEdges
end

section
open Complex

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
theorem LFunction_ne_zero_on_dirichletExplicitFormulaVerticalEdges
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (x : ℝ) (hx : 1 < x) (N : ℕ) (t : ℝ) :
    DirichletCharacter.LFunction chi
        (((-(N : ℝ) - 1 / 2 : ℝ) : ℂ) + t * I) ≠ 0 ∧
      DirichletCharacter.LFunction chi
        (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I) ≠ 0 := by
  constructor
  · apply LFunction_ne_zero_of_re_eq_neg_nat_sub_half chi N
    simp
  · have hsre :
        ((((1 + 1 / Real.log x : ℝ) : ℂ) + t * I)).re =
          1 + 1 / Real.log x := by
      simp
    have hlog : 0 < Real.log x := Real.log_pos hx
    have hsreGt :
        1 < ((((1 + 1 / Real.log x : ℝ) : ℂ) + t * I)).re := by
      rw [hsre]
      linarith [one_div_pos.mpr hlog]
    apply chi.LFunction_ne_zero_of_one_le_re
    · refine .inr ?_
      intro hs
      have hre := congrArg Complex.re hs
      simp only [one_re] at hre
      exact (ne_of_gt hsreGt) hre
    · exact hsreGt.le

end

section
open Complex LSeries
open scoped ArithmeticFunction.Moebius

section FarRightLFunctionCenter
theorem norm_character_mul_moebius_le_one
    {q : ℕ} (chi : DirichletCharacter ℂ q) (n : ℕ) :
    ‖chi n * (ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  rw [norm_mul]
  calc
    ‖chi n‖ * ‖(ArithmeticFunction.moebius n : ℂ)‖
        ≤ 1 * ‖(ArithmeticFunction.moebius n : ℂ)‖ :=
      mul_le_mul_of_nonneg_right (chi.norm_le_one n) (norm_nonneg _)
    _ ≤ 1 * 1 := by
      gcongr
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    _ = 1 := one_mul 1

theorem norm_character_moebius_LSeries_le_eight_thirds
    {q : ℕ} (chi : DirichletCharacter ℂ q) (t : ℝ) :
    ‖LSeries (fun n => chi n * (ArithmeticFunction.moebius n : ℂ))
        (2 + I * t)‖ ≤ (8 : ℝ) / 3 := by
  let s : ℂ := 2 + I * t
  let a : ℕ → ℂ := fun n => chi n * (ArithmeticFunction.moebius n : ℂ)
  have hs : s.re = 2 := by simp [s]
  have ha : LSeriesSummable a s := by
    apply LSeriesSummable_of_bounded_of_one_lt_re (m := 1)
    · intro n _
      exact norm_character_mul_moebius_le_one chi n
    · simp [hs]
  calc
    ‖LSeries a s‖ ≤ ∑' n, ‖term a s n‖ := norm_tsum_le_tsum_norm ha.norm
    _ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ 2 := by
      apply Summable.tsum_le_tsum
      · intro n
        rw [norm_term_eq, hs]
        split_ifs with hn
        · simp [hn]
        · change ‖a n‖ / (n : ℝ) ^ (2 : ℝ) ≤ 1 / (n : ℝ) ^ 2
          rw [Real.rpow_two]
          exact div_le_div_of_nonneg_right
            (by simpa [a] using norm_character_mul_moebius_le_one chi n)
            (sq_nonneg (n : ℝ))
      · exact ha.norm
      · exact hasSum_zeta_two.summable
    _ = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
    _ ≤ (8 : ℝ) / 3 := by nlinarith [Real.pi_le_four, Real.pi_pos]

end FarRightLFunctionCenter

theorem norm_inv_LFunction_two_add_mul_I_le_three
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) (t : ℝ) :
    ‖(DirichletCharacter.LFunction chi ((2 : ℂ) + t * I))⁻¹‖ ≤ 3 := by
  let s : ℂ := 2 + t * I
  let a : ℕ → ℂ := fun n => chi n * (ArithmeticFunction.moebius n : ℂ)
  have hs : 1 < s.re := by simp [s]
  have hprod : LSeries (chi ·) s * LSeries a s = 1 := by
    have ha_fun : a = (fun n : ℕ => chi n) *
        (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) := by
      funext n
      rfl
    rw [ha_fun]
    exact DirichletCharacter.LSeries.mul_mu_eq_one chi hs
  rw [DirichletCharacter.LFunction_eq_LSeries chi hs,
    inv_eq_of_mul_eq_one_right hprod]
  have ha : ‖LSeries a s‖ ≤ (8 : ℝ) / 3 := by
    simpa [a, s, mul_comm] using
      norm_character_moebius_LSeries_le_eight_thirds chi t
  exact ha.trans (by norm_num)

end

section
open Asymptotics Complex Asymptotics.Filter Set
open scoped Real

section DirichletLFunctionAbelContinuation

noncomputable def characterPrefixTail
    {q : ℕ} (chi : DirichletCharacter ℂ q) (y : ℝ) : ℂ :=
  (Ioi (1 : ℝ)).indicator
    (fun u ↦ ∑ k ∈ Finset.Icc 1 ⌊u⌋₊, chi (k : ZMod q)) y

theorem measurable_characterPrefixTail
    {q : ℕ} (chi : DirichletCharacter ℂ q) :
    Measurable (characterPrefixTail chi) := by
  apply Measurable.indicator _ measurableSet_Ioi
  exact
    (measurable_of_countable
      (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, chi (k : ZMod q))).comp
      Nat.measurable_floor

theorem norm_characterPrefixTail_le
    {q : ℕ} (chi : DirichletCharacter ℂ q) (C : ℝ) (hC : 0 ≤ C)
    (hprefix : ∀ n : ℕ,
      ‖∑ k ∈ Finset.Icc 1 n, chi (k : ZMod q)‖ ≤ C)
    (y : ℝ) :
    ‖characterPrefixTail chi y‖ ≤ C := by
  by_cases hy : y ∈ Ioi (1 : ℝ)
  · rw [characterPrefixTail, indicator_of_mem hy]
    exact hprefix ⌊y⌋₊
  · rw [characterPrefixTail, indicator_of_notMem hy, norm_zero]
    exact hC

theorem locallyIntegrable_characterPrefixTail
    {q : ℕ} (chi : DirichletCharacter ℂ q) (C : ℝ) (hC : 0 ≤ C)
    (hprefix : ∀ n : ℕ,
      ‖∑ k ∈ Finset.Icc 1 n, chi (k : ZMod q)‖ ≤ C) :
    LocallyIntegrableOn (characterPrefixTail chi) (Ioi 0) := by
  have hnormScale : ‖((C : ℝ) : ℂ)‖ = C := by
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
  refine ((locallyIntegrable_const ((C : ℝ) : ℂ)).locallyIntegrableOn
      (Ioi 0)).mono
      (measurable_characterPrefixTail chi).aestronglyMeasurable ?_
  filter_upwards with y
  rw [hnormScale]
  exact norm_characterPrefixTail_le chi C hC hprefix y

theorem characterPrefixTail_isBigO_atTop
    {q : ℕ} (chi : DirichletCharacter ℂ q) (C : ℝ) (hC : 0 ≤ C)
    (hprefix : ∀ n : ℕ,
      ‖∑ k ∈ Finset.Icc 1 n, chi (k : ZMod q)‖ ≤ C) :
    characterPrefixTail chi =O[atTop] (fun y : ℝ ↦ y ^ (-(0 : ℝ))) := by
  refine isBigO_iff.mpr ⟨C, Eventually.of_forall fun y ↦ ?_⟩
  simpa using norm_characterPrefixTail_le chi C hC hprefix y

theorem characterPrefixTail_isBigO_nhdsGT_zero
    {q : ℕ} (chi : DirichletCharacter ℂ q) (b : ℝ) :
    characterPrefixTail chi =O[𝓝[>] 0] (fun y : ℝ ↦ y ^ (-b)) := by
  have hlt : ∀ᶠ y : ℝ in 𝓝[>] 0, y < 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [hlt] with y hy
  simp [characterPrefixTail, not_lt.mpr hy.le]

theorem differentiableAt_characterPrefixMellin_neg
    {q : ℕ} (chi : DirichletCharacter ℂ q) (C : ℝ) (hC : 0 ≤ C)
    (hprefix : ∀ n : ℕ,
      ‖∑ k ∈ Finset.Icc 1 n, chi (k : ZMod q)‖ ≤ C)
    {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun w ↦ mellin (characterPrefixTail chi) (-w)) s := by
  have hm : DifferentiableAt ℂ (mellin (characterPrefixTail chi)) (-s) := by
    refine mellin_differentiableAt_of_isBigO_rpow
      (a := 0) (b := (-s).re - 1)
      (locallyIntegrable_characterPrefixTail chi C hC hprefix)
      (characterPrefixTail_isBigO_atTop chi C hC hprefix) ?_
      (characterPrefixTail_isBigO_nhdsGT_zero chi ((-s).re - 1)) ?_
    · simpa using (neg_lt_zero.mpr hs)
    · linarith
  exact hm.comp s differentiableAt_id.neg

theorem characterPrefixMellin_neg_eq_integral
    {q : ℕ} (chi : DirichletCharacter ℂ q) (s : ℂ) :
    mellin (characterPrefixTail chi) (-s) =
      ∫ y in Ioi (1 : ℝ),
        (∑ k ∈ Finset.Icc 1 ⌊y⌋₊, chi (k : ZMod q)) *
          (y : ℂ) ^ (-(s + 1)) := by
  rw [mellin]
  simp only [smul_eq_mul]
  calc
    (∫ y : ℝ in Ioi 0,
        (y : ℂ) ^ (-s - 1) * characterPrefixTail chi y) =
        ∫ y : ℝ in Ioi 0, (Ioi (1 : ℝ)).indicator
          (fun u ↦ (u : ℂ) ^ (-s - 1) *
            ∑ k ∈ Finset.Icc 1 ⌊u⌋₊, chi (k : ZMod q)) y := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      by_cases hy : y ∈ Ioi (1 : ℝ)
      · simp [characterPrefixTail, hy]
      · simp [characterPrefixTail, hy]
    _ = ∫ y : ℝ in Ioi 0 ∩ Ioi 1,
        (y : ℂ) ^ (-s - 1) *
          (∑ k ∈ Finset.Icc 1 ⌊y⌋₊, chi (k : ZMod q)) := by
      rw [setIntegral_indicator measurableSet_Ioi]
    _ = ∫ y : ℝ in Ioi 1,
        (y : ℂ) ^ (-s - 1) *
          (∑ k ∈ Finset.Icc 1 ⌊y⌋₊, chi (k : ZMod q)) := by
      rw [Ioi_inter_Ioi, max_eq_right zero_le_one]
    _ = ∫ y : ℝ in Ioi 1,
        (∑ k ∈ Finset.Icc 1 ⌊y⌋₊, chi (k : ZMod q)) *
          (y : ℂ) ^ (-(s + 1)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [show -s - 1 = -(s + 1) by ring, mul_comm]

theorem characterPartialSums_isBigO_atTop
    {q : ℕ} (chi : DirichletCharacter ℂ q) (C : ℝ)
    (hprefix : ∀ n : ℕ,
      ‖∑ k ∈ Finset.Icc 1 n, chi (k : ZMod q)‖ ≤ C) :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, chi (k : ZMod q)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (0 : ℝ)) := by
  refine isBigO_iff.mpr ⟨C, Eventually.of_forall fun n ↦ ?_⟩
  simpa using hprefix n

theorem LFunction_eq_characterPrefixMellin_of_one_lt_re
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (C : ℝ)
    (hprefix : ∀ n : ℕ,
      ‖∑ k ∈ Finset.Icc 1 n, chi (k : ZMod q)‖ ≤ C)
    {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction chi s =
      s * mellin (characterPrefixTail chi) (-s) := by
  calc
    DirichletCharacter.LFunction chi s = LSeries (chi ·) s :=
      DirichletCharacter.LFunction_eq_LSeries chi hs
    _ = s * ∫ y in Ioi (1 : ℝ),
        (∑ k ∈ Finset.Icc 1 ⌊y⌋₊, chi (k : ZMod q)) *
          (y : ℂ) ^ (-(s + 1)) :=
      LSeries_eq_mul_integral (chi ·) (r := 0) le_rfl (zero_lt_one.trans hs)
        (DirichletCharacter.LSeriesSummable_of_one_lt_re chi hs)
        (characterPartialSums_isBigO_atTop chi C hprefix)
    _ = s * mellin (characterPrefixTail chi) (-s) := by
      rw [characterPrefixMellin_neg_eq_integral]

end DirichletLFunctionAbelContinuation

theorem LFunction_eq_abelIntegral_of_prefixBound
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (hchi : chi ≠ 1)
    (C : ℝ)
    (hprefix : ∀ n : ℕ,
      ‖∑ k ∈ Finset.Icc 1 n, chi (k : ZMod q)‖ ≤ C)
    (s : ℂ) (hs : 0 < s.re) :
    DirichletCharacter.LFunction chi s =
      s * ∫ y in Set.Ioi (1 : ℝ),
        (∑ k ∈ Finset.Icc 1 ⌊y⌋₊, chi (k : ZMod q)) *
          (y : ℂ) ^ (-(s + 1)) := by
  have hC : 0 ≤ C := by
    simpa using hprefix 0
  let U : Set ℂ := {w | 0 < w.re}
  have hUOpen : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUPre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hLeft :
      AnalyticOnNhd ℂ (DirichletCharacter.LFunction chi) U :=
    (DirichletCharacter.differentiable_LFunction hchi).differentiableOn.analyticOnNhd hUOpen
  have hRight : AnalyticOnNhd ℂ
      (fun w ↦ w * mellin (characterPrefixTail chi) (-w)) U := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) hUOpen
    exact (differentiableAt_id.mul
      (differentiableAt_characterPrefixMellin_neg chi C hC hprefix hw)).differentiableWithinAt
  have hEq : EqOn (DirichletCharacter.LFunction chi)
      (fun w ↦ w * mellin (characterPrefixTail chi) (-w)) U := by
    refine hLeft.eqOn_of_preconnected_of_eventuallyEq hRight hUPre
      (show (2 : ℂ) ∈ U by simp [U]) ?_
    refine eventually_of_mem
      ((isOpen_lt (continuous_const (y := (1 : ℝ))) continuous_re).mem_nhds
        (show 1 < (2 : ℂ).re by norm_num)) ?_
    intro w hw
    exact LFunction_eq_characterPrefixMellin_of_one_lt_re chi C hprefix hw
  rw [hEq hs]
  change s * mellin (characterPrefixTail chi) (-s) = _
  rw [characterPrefixMellin_neg_eq_integral]

end

section
open Finset

section StandardAddCharInterval
theorem sum_Ioc_int_eq_sum_range_add_succ
    {A : Type*} [AddCommMonoid A] (f : ℤ → A) (M : ℤ) (N : ℕ) :
    (∑ m ∈ Finset.Ioc M (M + (N : ℤ)), f m) =
      ∑ n ∈ Finset.range N, f (M + (n + 1 : ℕ)) := by
  rw [Int.Ioc_eq_finset_map, Finset.sum_map]
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply,
    addLeftEmbedding_apply]
  congr 1
  · simp
  · funext n
    congr 1
    push_cast
    ring

theorem stdAddChar_mul_int_add_succ {q : ℕ} [NeZero q]
    (a : ZMod q) (M : ℤ) (n : ℕ) :
    ZMod.stdAddChar (a * ((M + ((n + 1 : ℕ) : ℤ) : ℤ) : ZMod q)) =
      ZMod.stdAddChar (a * ((M + 1 : ℤ) : ZMod q)) *
        ZMod.stdAddChar a ^ n := by
  rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul]
  congr 1
  push_cast
  simp only [nsmul_eq_mul]
  ring

theorem stdAddChar_ne_one_of_ne_zero
    {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ≠ 0) :
    ZMod.stdAddChar a ≠ 1 := by
  simpa only [AddChar.map_zero_eq_one] using ZMod.injective_stdAddChar.ne ha

theorem norm_stdAddChar_sub_one_eq_two_mul_abs_sin
    {q : ℕ} [NeZero q] (a : ZMod q) :
    ‖ZMod.stdAddChar a - 1‖ =
      2 * |Real.sin (Real.pi * (a.val : ℝ) / (q : ℝ))| := by
  rw [← ZMod.natCast_zmod_val a]
  rw [show (a.val : ZMod q) = ((a.val : ℤ) : ZMod q) by simp,
    ZMod.stdAddChar_coe]
  simp only [Int.cast_natCast]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (q : ℂ) =
      Complex.I * ((2 * Real.pi * (a.val : ℝ) / (q : ℝ) : ℝ) : ℂ) by
        push_cast
        ring]
  rw [Complex.norm_exp_I_mul_ofReal_sub_one]
  simp only [show (2 * Real.pi * (a.val : ℝ) / (q : ℝ)) / 2 =
    Real.pi * (a.val : ℝ) / (q : ℝ) by ring]
  rw [Real.norm_eq_abs, abs_mul]
  norm_num

end StandardAddCharInterval

theorem sum_stdAddChar_Ioc_eq_geometric
    {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ≠ 0)
    (M : ℤ) (N : ℕ) :
    (∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
      ZMod.stdAddChar (a * (n : ZMod q))) =
      ZMod.stdAddChar (a * ((M + 1 : ℤ) : ZMod q)) *
        ((1 - ZMod.stdAddChar (a * (N : ZMod q))) /
          (1 - ZMod.stdAddChar a)) := by
  rw [sum_Ioc_int_eq_sum_range_add_succ]
  simp_rw [stdAddChar_mul_int_add_succ]
  rw [← Finset.mul_sum, geom_sum_eq (stdAddChar_ne_one_of_ne_zero ha)]
  have hpow : ZMod.stdAddChar (a * (N : ZMod q)) =
      ZMod.stdAddChar a ^ N := by
    rw [show a * (N : ZMod q) = N • a by ring,
      AddChar.map_nsmul_eq_pow]
  rw [hpow]
  congr 1
  rw [div_eq_mul_inv, div_eq_mul_inv,
    show ZMod.stdAddChar a - 1 = -(1 - ZMod.stdAddChar a) by ring,
    inv_neg]
  ring

theorem norm_sum_stdAddChar_Ioc_le_inv_sin
    {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ≠ 0)
    (M : ℤ) (N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
      ZMod.stdAddChar (a * (n : ZMod q))‖ ≤
      (Real.sin (Real.pi * (a.val : ℝ) / (q : ℝ)))⁻¹ := by
  have hqpos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have havalpos : (0 : ℝ) < a.val := by
    exact_mod_cast Nat.pos_of_ne_zero ((ZMod.val_ne_zero a).mpr ha)
  have hanglepos : 0 < Real.pi * (a.val : ℝ) / (q : ℝ) :=
    div_pos (mul_pos Real.pi_pos havalpos) hqpos
  have hanglelt : Real.pi * (a.val : ℝ) / (q : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hqpos]
    have havallt : (a.val : ℝ) < q := by exact_mod_cast a.val_lt
    nlinarith [Real.pi_pos]
  have hsin : 0 < Real.sin (Real.pi * (a.val : ℝ) / (q : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi hanglepos hanglelt
  have hnum : ‖1 - ZMod.stdAddChar (a * (N : ZMod q))‖ ≤ 2 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖ZMod.stdAddChar (a * (N : ZMod q))‖ :=
        norm_sub_le _ _
      _ = 2 := by rw [AddChar.norm_apply]; norm_num
  have hdenom : ‖1 - ZMod.stdAddChar a‖ =
      2 * Real.sin (Real.pi * (a.val : ℝ) / (q : ℝ)) := by
    rw [show (1 : ℂ) - ZMod.stdAddChar a =
      -(ZMod.stdAddChar a - 1) by ring, norm_neg,
      norm_stdAddChar_sub_one_eq_two_mul_abs_sin,
      abs_of_pos hsin]
  rw [sum_stdAddChar_Ioc_eq_geometric ha, norm_mul,
    AddChar.norm_apply, one_mul, norm_div, hdenom]
  calc
    ‖1 - ZMod.stdAddChar (a * (N : ZMod q))‖ /
        (2 * Real.sin (Real.pi * (a.val : ℝ) / (q : ℝ))) ≤
        2 / (2 * Real.sin (Real.pi * (a.val : ℝ) / (q : ℝ))) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = (Real.sin (Real.pi * (a.val : ℝ) / (q : ℝ)))⁻¹ := by
      field_simp

section PrimitiveCharacterInterval
theorem sum_zmod_erase_zero_eq_sum_Ico_val
    {q : ℕ} [NeZero q]
    {A : Type*} [AddCommMonoid A] (f : ZMod q → A) :
    (∑ a ∈ Finset.univ.erase (0 : ZMod q), f a) =
      ∑ a ∈ Finset.Ico 1 q, f (a : ZMod q) := by
  classical
  apply Finset.sum_nbij (fun a : ZMod q => a.val)
  · intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    exact Finset.mem_Ico.mpr ⟨ZMod.val_pos.mpr ha0, a.val_lt⟩
  · exact (ZMod.val_injective q).injOn
  · intro b hb
    have hbmem := Finset.mem_Ico.mp hb
    refine ⟨(b : ZMod q), ?_, ?_⟩
    · apply Finset.mem_erase.mpr
      refine ⟨?_, Finset.mem_univ _⟩
      apply (ZMod.val_ne_zero _).mp
      rw [ZMod.val_cast_of_lt hbmem.2]
      exact Nat.ne_of_gt hbmem.1
    · exact ZMod.val_cast_of_lt hbmem.2
  · intro a ha
    rw [ZMod.natCast_zmod_val]

end PrimitiveCharacterInterval

theorem sum_dirichletCharacter_Ioc_eq_fourier
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (hchi : chi.IsPrimitive) (M : ℤ) (N : ℕ) :
    (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)) =
      (∑ a : ZMod q, chi⁻¹ a *
        ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
          ZMod.stdAddChar (a * (n : ZMod q))) /
        gaussSum chi⁻¹ ZMod.stdAddChar := by
  classical
  have hpoint (n : ℤ) :
      chi (n : ZMod q) =
        (∑ a : ZMod q,
          chi⁻¹ a * ZMod.stdAddChar (a * (n : ZMod q))) /
          gaussSum chi⁻¹ ZMod.stdAddChar :=
    primitive_fourier_expansion_div chi hchi (n : ZMod q)
  calc
    (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)) =
        ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
          ((∑ a : ZMod q,
            chi⁻¹ a * ZMod.stdAddChar (a * (n : ZMod q))) /
            gaussSum chi⁻¹ ZMod.stdAddChar) := by
      apply Finset.sum_congr rfl
      intro n hn
      exact hpoint n
    _ = (∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
          ∑ a : ZMod q,
            chi⁻¹ a * ZMod.stdAddChar (a * (n : ZMod q))) /
          gaussSum chi⁻¹ ZMod.stdAddChar := by
      rw [Finset.sum_div]
    _ = (∑ a : ZMod q, ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
          chi⁻¹ a * ZMod.stdAddChar (a * (n : ZMod q))) /
          gaussSum chi⁻¹ ZMod.stdAddChar := by
      congr 1
      rw [Finset.sum_comm]
    _ = (∑ a : ZMod q, chi⁻¹ a *
          ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
            ZMod.stdAddChar (a * (n : ZMod q))) /
          gaussSum chi⁻¹ ZMod.stdAddChar := by
      congr 1
      apply Finset.sum_congr rfl
      intro a ha
      rw [← Finset.mul_sum]

theorem sum_dirichletCharacter_Ioc_eq_fourier_erase_zero
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (M : ℤ) (N : ℕ) :
    (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)) =
      (∑ a ∈ Finset.univ.erase (0 : ZMod q), chi⁻¹ a *
        ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
          ZMod.stdAddChar (a * (n : ZMod q))) /
        gaussSum chi⁻¹ ZMod.stdAddChar := by
  classical
  have hzero : chi⁻¹ (0 : ZMod q) = 0 :=
    DirichletCharacter.map_zero' chi⁻¹ (Nat.ne_of_gt hq)
  calc
    (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)) =
        (∑ a : ZMod q, chi⁻¹ a *
          ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
            ZMod.stdAddChar (a * (n : ZMod q))) /
          gaussSum chi⁻¹ ZMod.stdAddChar :=
      sum_dirichletCharacter_Ioc_eq_fourier chi hchi M N
    _ = (∑ a ∈ Finset.univ.erase (0 : ZMod q), chi⁻¹ a *
          ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
            ZMod.stdAddChar (a * (n : ZMod q))) /
          gaussSum chi⁻¹ ZMod.stdAddChar := by
      congr 1
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod q))]
      simp [hzero]

theorem sum_dirichletCharacter_Ioc_eq_nat_fourier
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (M : ℤ) (N : ℕ) :
    (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)) =
      (∑ a ∈ Finset.Ico 1 q, chi⁻¹ (a : ZMod q) *
        ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
          ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))) /
        gaussSum chi⁻¹ ZMod.stdAddChar := by
  classical
  calc
    (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)) =
        (∑ a ∈ Finset.univ.erase (0 : ZMod q), chi⁻¹ a *
          ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
            ZMod.stdAddChar (a * (n : ZMod q))) /
          gaussSum chi⁻¹ ZMod.stdAddChar :=
      sum_dirichletCharacter_Ioc_eq_fourier_erase_zero hq chi hchi M N
    _ = (∑ a ∈ Finset.Ico 1 q, chi⁻¹ (a : ZMod q) *
          ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
            ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))) /
          gaussSum chi⁻¹ ZMod.stdAddChar := by
      congr 1
      exact sum_zmod_erase_zero_eq_sum_Ico_val
        (f := fun a : ZMod q => chi⁻¹ a *
          ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
            ZMod.stdAddChar (a * (n : ZMod q)))

theorem norm_sum_dirichletCharacter_Ioc_le_reciprocalSineSum
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (M : ℤ) (N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)‖ ≤
      (∑ a ∈ Finset.Ico 1 q,
        (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹) /
        Real.sqrt q := by
  classical
  have hchiInv : chi⁻¹.IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
    exact hchi
  have hgaussNorm : ‖gaussSum chi⁻¹ ZMod.stdAddChar‖ = Real.sqrt q :=
    norm_gaussSum_stdAddChar_of_isPrimitive chi⁻¹ hchiInv
  have hnumerator :
      ‖∑ a ∈ Finset.Ico 1 q, chi⁻¹ (a : ZMod q) *
        ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
          ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))‖ ≤
        ∑ a ∈ Finset.Ico 1 q,
          (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹ := by
    refine norm_sum_le_of_le _ fun a ha => ?_
    have haIco := Finset.mem_Ico.mp ha
    have ha0 : (a : ZMod q) ≠ 0 := by
      apply (ZMod.val_ne_zero (a : ZMod q)).mp
      rw [ZMod.val_cast_of_lt haIco.2]
      exact Nat.ne_of_gt haIco.1
    have hinterval := norm_sum_stdAddChar_Ioc_le_inv_sin
      (q := q) (a := (a : ZMod q)) ha0 M N
    rw [ZMod.val_cast_of_lt haIco.2] at hinterval
    rw [norm_mul]
    simpa only [one_mul] using
      mul_le_mul (DirichletCharacter.norm_le_one chi⁻¹ (a : ZMod q))
        hinterval (norm_nonneg _) zero_le_one
  rw [sum_dirichletCharacter_Ioc_eq_nat_fourier hq chi hchi M N,
    norm_div, hgaussNorm]
  exact div_le_div_of_nonneg_right hnumerator (Real.sqrt_nonneg q)

end

section
open Finset

section ReciprocalSineAggregate
theorem harmonic_cast_le_log_two_mul_add_one (n : ℕ) :
    (harmonic n : ℝ) ≤ Real.log (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [harmonic_succ]
      simp only [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_succ]
      have hden : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
      have hlog := Real.le_log_one_add_of_nonneg
        (show (0 : ℝ) ≤ 2 / (2 * (n : ℝ) + 1) by positivity)
      have hincrement :
          ((n : ℝ) + 1)⁻¹ ≤
            Real.log (2 * ((n : ℝ) + 1) + 1) -
              Real.log (2 * (n : ℝ) + 1) := by
        rw [← Real.log_div (by positivity) hden.ne']
        convert hlog using 1 <;> field_simp <;> ring_nf
      linarith

theorem harmonic_cast_lt_log_two_mul_add_one {n : ℕ} (hn : 0 < n) :
    (harmonic n : ℝ) < Real.log (2 * (n : ℝ) + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [harmonic_succ]
  simp only [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_succ]
  have hbase := harmonic_cast_le_log_two_mul_add_one n
  have hden : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hlog := Real.lt_log_one_add_of_pos
    (show (0 : ℝ) < 2 / (2 * (n : ℝ) + 1) by positivity)
  have hincrement :
      ((n : ℝ) + 1)⁻¹ <
        Real.log (2 * ((n : ℝ) + 1) + 1) -
          Real.log (2 * (n : ℝ) + 1) := by
    rw [← Real.log_div (by positivity) hden.ne']
    convert hlog using 1 <;> field_simp <;> ring_nf
  linarith

theorem harmonic_cast_pred_add_inv_two_mul_lt_log_two_mul
    {m : ℕ} (hm : 0 < m) :
    (harmonic (m - 1) : ℝ) + (((2 * m : ℕ) : ℝ))⁻¹ <
      Real.log (((2 * m : ℕ) : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  simp only [Nat.succ_sub_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_succ]
  have hbase := harmonic_cast_le_log_two_mul_add_one m
  have hden : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hx : (0 : ℝ) < (2 * (m : ℝ) + 1)⁻¹ := by positivity
  have hlog := Real.lt_log_one_add_of_pos hx
  have hincrement :
      (2 * ((m : ℝ) + 1))⁻¹ <
        Real.log (2 * ((m : ℝ) + 1)) -
          Real.log (2 * (m : ℝ) + 1) := by
    rw [← Real.log_div (by positivity) hden.ne']
    calc
      (2 * ((m : ℝ) + 1))⁻¹ <
          2 * (2 * (m : ℝ) + 1)⁻¹ /
            ((2 * (m : ℝ) + 1)⁻¹ + 2) := by
        field_simp
        linarith
      _ < Real.log (1 + (2 * (m : ℝ) + 1)⁻¹) := hlog
      _ = Real.log (2 * ((m : ℝ) + 1) / (2 * (m : ℝ) + 1)) := by
        congr 1
        field_simp
        ring
  linarith

noncomputable def reciprocalSineTerm (q a : ℕ) : ℝ :=
  (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹

theorem reciprocalSineTerm_le_div {q a : ℕ} (hq : 0 < q)
    (ha : 0 < a) (haq : 2 * a ≤ q) :
    reciprocalSineTerm q a ≤ (q : ℝ) / (2 * (a : ℝ)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hangle0 : 0 ≤ Real.pi * (a : ℝ) / (q : ℝ) := by positivity
  have hanglehalf : Real.pi * (a : ℝ) / (q : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hqR zero_lt_two]
    have haqR : (2 : ℝ) * (a : ℝ) ≤ q := by exact_mod_cast haq
    nlinarith [Real.pi_pos]
  have hjordan := Real.mul_le_sin hangle0 hanglehalf
  have hbase : 0 < 2 / Real.pi *
      (Real.pi * (a : ℝ) / (q : ℝ)) := by positivity
  have hinv := inv_anti₀ hbase hjordan
  calc
    reciprocalSineTerm q a =
        (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹ := rfl
    _ ≤ (2 / Real.pi * (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹ := hinv
    _ = (q : ℝ) / (2 * (a : ℝ)) := by field_simp

theorem reciprocalSineTerm_sub {q a : ℕ} (hq : 0 < q) (ha : a ≤ q) :
    reciprocalSineTerm q (q - a) = reciprocalSineTerm q a := by
  rw [reciprocalSineTerm, reciprocalSineTerm, Nat.cast_sub ha]
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  rw [show Real.pi * ((q : ℝ) - (a : ℝ)) / (q : ℝ) =
      Real.pi - Real.pi * (a : ℝ) / (q : ℝ) by field_simp,
    Real.sin_pi_sub]

theorem reciprocalSineTerm_two_mul_self {m : ℕ} (hm : 0 < m) :
    reciprocalSineTerm (2 * m) m = 1 := by
  rw [reciprocalSineTerm]
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  rw [show Real.pi * (m : ℝ) / ((2 * m : ℕ) : ℝ) = Real.pi / 2 by
      push_cast
      field_simp,
    Real.sin_pi_div_two, inv_one]

theorem sum_Ico_inv_eq_harmonic (n : ℕ) :
    (∑ a ∈ Finset.Ico 1 (n + 1), ((a : ℝ))⁻¹) = (harmonic n : ℝ) := by
  rw [Finset.Ico_add_one_right_eq_Icc]
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

theorem sum_reciprocalSine_Ico_le_half_mul_harmonic
    {q m : ℕ} (hq : 0 < q) (hmq : 2 * m ≤ q) :
    (∑ a ∈ Finset.Ico 1 (m + 1), reciprocalSineTerm q a) ≤
      (q : ℝ) / 2 * (harmonic m : ℝ) := by
  calc
    (∑ a ∈ Finset.Ico 1 (m + 1), reciprocalSineTerm q a) ≤
        ∑ a ∈ Finset.Ico 1 (m + 1), (q : ℝ) / (2 * (a : ℝ)) := by
      apply Finset.sum_le_sum
      intro a ha
      exact reciprocalSineTerm_le_div hq (Finset.mem_Ico.mp ha).1
        ((Nat.mul_le_mul_left 2
          (Nat.le_of_lt_succ (Finset.mem_Ico.mp ha).2)).trans hmq)
    _ = (q : ℝ) / 2 *
        ∑ a ∈ Finset.Ico 1 (m + 1), ((a : ℝ))⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      field_simp
    _ = (q : ℝ) / 2 * (harmonic m : ℝ) := by
      rw [sum_Ico_inv_eq_harmonic]

theorem sum_reciprocalSine_odd_eq_two_mul (m : ℕ) :
    (∑ a ∈ Finset.Ico 1 (2 * m + 1), reciprocalSineTerm (2 * m + 1) a) =
      2 * ∑ a ∈ Finset.Ico 1 (m + 1), reciprocalSineTerm (2 * m + 1) a := by
  have hq : 0 < 2 * m + 1 := by omega
  have hreflect := Finset.sum_Ico_reflect
    (reciprocalSineTerm (2 * m + 1)) 1
    (m := m + 1) (n := 2 * m + 1) (by omega)
  have hb1 : 2 * m + 1 + 1 - (m + 1) = m + 1 := by omega
  have hb2 : 2 * m + 1 + 1 - 1 = 2 * m + 1 := by omega
  rw [hb1, hb2] at hreflect
  have hupper :
      (∑ a ∈ Finset.Ico (m + 1) (2 * m + 1),
        reciprocalSineTerm (2 * m + 1) a) =
        ∑ a ∈ Finset.Ico 1 (m + 1), reciprocalSineTerm (2 * m + 1) a := by
    rw [← hreflect]
    apply Finset.sum_congr rfl
    intro a ha
    apply reciprocalSineTerm_sub hq
    exact (Nat.le_of_lt_succ (Finset.mem_Ico.mp ha).2).trans (by omega)
  calc
    (∑ a ∈ Finset.Ico 1 (2 * m + 1), reciprocalSineTerm (2 * m + 1) a) =
        (∑ a ∈ Finset.Ico 1 (m + 1), reciprocalSineTerm (2 * m + 1) a) +
          ∑ a ∈ Finset.Ico (m + 1) (2 * m + 1),
            reciprocalSineTerm (2 * m + 1) a := by
      rw [Finset.sum_Ico_consecutive (reciprocalSineTerm (2 * m + 1))
        (by omega) (by omega)]
    _ = 2 * ∑ a ∈ Finset.Ico 1 (m + 1),
        reciprocalSineTerm (2 * m + 1) a := by rw [hupper]; ring

theorem sum_reciprocalSine_even_eq_two_mul_add_one
    {m : ℕ} (hm : 0 < m) :
    (∑ a ∈ Finset.Ico 1 (2 * m), reciprocalSineTerm (2 * m) a) =
      2 * (∑ a ∈ Finset.Ico 1 m, reciprocalSineTerm (2 * m) a) + 1 := by
  have hq : 0 < 2 * m := Nat.mul_pos two_pos hm
  have hreflect := Finset.sum_Ico_reflect
    (reciprocalSineTerm (2 * m)) 1
    (m := m) (n := 2 * m) (by omega)
  have hb1 : 2 * m + 1 - m = m + 1 := by omega
  have hb2 : 2 * m + 1 - 1 = 2 * m := by omega
  rw [hb1, hb2] at hreflect
  have hupper :
      (∑ a ∈ Finset.Ico (m + 1) (2 * m), reciprocalSineTerm (2 * m) a) =
        ∑ a ∈ Finset.Ico 1 m, reciprocalSineTerm (2 * m) a := by
    rw [← hreflect]
    apply Finset.sum_congr rfl
    intro a ha
    apply reciprocalSineTerm_sub hq
    exact (Nat.le_of_lt (Finset.mem_Ico.mp ha).2).trans (by omega)
  have hrest :
      (∑ a ∈ Finset.Ico m (2 * m), reciprocalSineTerm (2 * m) a) =
        reciprocalSineTerm (2 * m) m +
          ∑ a ∈ Finset.Ico (m + 1) (2 * m), reciprocalSineTerm (2 * m) a := by
    calc
      _ = (∑ a ∈ Finset.Ico m (m + 1), reciprocalSineTerm (2 * m) a) +
          ∑ a ∈ Finset.Ico (m + 1) (2 * m), reciprocalSineTerm (2 * m) a := by
        rw [Finset.sum_Ico_consecutive (reciprocalSineTerm (2 * m))
          (by omega) (by omega)]
      _ = _ := by simp
  calc
    (∑ a ∈ Finset.Ico 1 (2 * m), reciprocalSineTerm (2 * m) a) =
        (∑ a ∈ Finset.Ico 1 m, reciprocalSineTerm (2 * m) a) +
          ∑ a ∈ Finset.Ico m (2 * m), reciprocalSineTerm (2 * m) a := by
      rw [Finset.sum_Ico_consecutive (reciprocalSineTerm (2 * m))
        (by omega) (by omega)]
    _ = 2 * (∑ a ∈ Finset.Ico 1 m, reciprocalSineTerm (2 * m) a) + 1 := by
      rw [hrest, hupper, reciprocalSineTerm_two_mul_self hm]
      ring

end ReciprocalSineAggregate

theorem sum_reciprocalSine_Ico_lt_mul_log {q : ℕ} (hq : 1 < q) :
    (∑ a ∈ Finset.Ico 1 q,
      (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹) <
      (q : ℝ) * Real.log (q : ℝ) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' q
  · have hm : 0 < m := by omega
    change (∑ a ∈ Finset.Ico 1 (2 * m), reciprocalSineTerm (2 * m) a) < _
    rw [sum_reciprocalSine_even_eq_two_mul_add_one hm]
    have hhalf := sum_reciprocalSine_Ico_le_half_mul_harmonic
      (q := 2 * m) (m := m - 1) (by omega) (by omega)
    have htop : m - 1 + 1 = m := Nat.sub_add_cancel hm
    rw [htop] at hhalf
    have hlog := harmonic_cast_pred_add_inv_two_mul_lt_log_two_mul hm
    calc
      2 * (∑ a ∈ Finset.Ico 1 m, reciprocalSineTerm (2 * m) a) + 1 ≤
          2 * (((2 * m : ℕ) : ℝ) / 2 * (harmonic (m - 1) : ℝ)) + 1 :=
        by
          simpa only [add_comm] using add_le_add_right
            (mul_le_mul_of_nonneg_left hhalf (show (0 : ℝ) ≤ 2 by norm_num)) 1
      _ = ((2 * m : ℕ) : ℝ) *
          ((harmonic (m - 1) : ℝ) + (((2 * m : ℕ) : ℝ))⁻¹) := by
        have htwoM : (((2 * m : ℕ) : ℝ)) ≠ 0 := by positivity
        field_simp
      _ < ((2 * m : ℕ) : ℝ) * Real.log (((2 * m : ℕ) : ℝ)) :=
        mul_lt_mul_of_pos_left hlog (by positivity)
  · have hm : 0 < m := by omega
    change (∑ a ∈ Finset.Ico 1 (2 * m + 1),
      reciprocalSineTerm (2 * m + 1) a) < _
    rw [sum_reciprocalSine_odd_eq_two_mul]
    have hhalf := sum_reciprocalSine_Ico_le_half_mul_harmonic
      (q := 2 * m + 1) (m := m) (by omega) (by omega)
    have hlog := harmonic_cast_lt_log_two_mul_add_one hm
    calc
      2 * (∑ a ∈ Finset.Ico 1 (m + 1), reciprocalSineTerm (2 * m + 1) a) ≤
          2 * (((2 * m + 1 : ℕ) : ℝ) / 2 * (harmonic m : ℝ)) :=
        mul_le_mul_of_nonneg_left hhalf (by norm_num)
      _ = ((2 * m + 1 : ℕ) : ℝ) * (harmonic m : ℝ) := by ring
      _ < ((2 * m + 1 : ℕ) : ℝ) * Real.log (((2 * m + 1 : ℕ) : ℝ)) := by
        apply mul_lt_mul_of_pos_left _ (by positivity)
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hlog

end

theorem norm_sum_dirichletCharacter_Ioc_lt_sqrt_mul_log
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (M : ℤ) (N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)‖ <
      Real.sqrt (q : ℝ) * Real.log (q : ℝ) := by
  have hqpos : (0 : ℝ) < q := by
    exact_mod_cast Nat.zero_lt_of_lt hq
  have hsqrt : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.2 hqpos
  calc
    ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)‖ ≤
        (∑ a ∈ Finset.Ico 1 q,
          (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹) /
          Real.sqrt q :=
      norm_sum_dirichletCharacter_Ioc_le_reciprocalSineSum hq chi hchi M N
    _ < ((q : ℝ) * Real.log (q : ℝ)) / Real.sqrt q :=
      div_lt_div_of_pos_right (sum_reciprocalSine_Ico_lt_mul_log hq) hsqrt
    _ = Real.sqrt (q : ℝ) * Real.log (q : ℝ) := by
      apply (div_eq_iff hsqrt.ne').2
      calc
        (q : ℝ) * Real.log (q : ℝ) =
            (Real.sqrt (q : ℝ)) ^ 2 * Real.log (q : ℝ) := by
          rw [Real.sq_sqrt hqpos.le]
        _ = (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) *
            Real.sqrt (q : ℝ) := by ring

noncomputable def dirichletCharacterIntervalSum
    (a b q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ h ∈ Finset.Icc a b, χ h

theorem norm_dirichletCharacterIntervalSum_lt_sqrt_mul_log
    {q : ℕ} (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (a b : ℕ) :
    ‖dirichletCharacterIntervalSum a b q chi‖ <
      Real.sqrt (q : ℝ) * Real.log (q : ℝ) := by
  let : NeZero q := ⟨Nat.ne_zero_of_lt hq⟩
  have hboundPos :
      0 < Real.sqrt (q : ℝ) * Real.log (q : ℝ) := by
    exact mul_pos (Real.sqrt_pos.2 (by exact_mod_cast Nat.zero_lt_of_lt hq))
      (Real.log_pos (by exact_mod_cast hq))
  by_cases hab : a ≤ b
  · have hendpoint :
        (a : ℤ) - 1 + (((b - a) + 1 : ℕ) : ℤ) = (b : ℤ) := by
      rw [Nat.cast_add, Nat.cast_sub hab]
      push_cast
      ring
    have hfinset :
        (Finset.Icc a b).map (Nat.castEmbedding : ℕ ↪ ℤ) =
          Finset.Ioc ((a : ℤ) - 1) (b : ℤ) := by
      ext n
      simp only [Finset.mem_map, Nat.castEmbedding_apply, Finset.mem_Icc,
        Finset.mem_Ioc]
      constructor
      · rintro ⟨m, hm, rfl⟩
        constructor <;> omega
      · intro hn
        have hnnonneg : 0 ≤ n := by
          have : (a : ℤ) ≤ n := by omega
          exact (Int.natCast_nonneg a).trans this
        lift n to ℕ using hnnonneg with m
        refine ⟨m, ?_, rfl⟩
        constructor <;> omega
    rw [dirichletCharacterIntervalSum]
    calc
      ‖∑ n ∈ Finset.Icc a b, chi n‖ =
          ‖∑ n ∈ Finset.Ioc ((a : ℤ) - 1) (b : ℤ),
            chi (n : ZMod q)‖ := by
        rw [← hfinset, Finset.sum_map]
        simp
      _ = ‖∑ n ∈ Finset.Ioc ((a : ℤ) - 1)
            ((a : ℤ) - 1 + (((b - a) + 1 : ℕ) : ℤ)),
            chi (n : ZMod q)‖ := by rw [hendpoint]
      _ < Real.sqrt (q : ℝ) * Real.log (q : ℝ) :=
        norm_sum_dirichletCharacter_Ioc_lt_sqrt_mul_log hq chi hchi
          ((a : ℤ) - 1) ((b - a) + 1)
  · rw [dirichletCharacterIntervalSum, Finset.Icc_eq_empty (by omega),
      Finset.sum_empty, norm_zero]
    exact hboundPos

section
open Asymptotics Complex Asymptotics.Filter Set
open scoped Real

section PrimitiveLFunctionCentralStrip
theorem polyaVinogradovScale_pos {q : ℕ} (hq : 1 < q) :
    0 < Real.sqrt (q : ℝ) * Real.log (q : ℝ) :=
  mul_pos
    (Real.sqrt_pos.2 (by exact_mod_cast Nat.zero_lt_of_lt hq))
    (Real.log_pos (by exact_mod_cast hq))

theorem norm_characterAbelIntegral_le
    {q : ℕ} (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    {s : ℂ} (hs : 0 < s.re) :
    ‖∫ y in Ioi (1 : ℝ),
        dirichletCharacterIntervalSum 1 ⌊y⌋₊ q chi *
          (y : ℂ) ^ (-(s + 1))‖ ≤
      (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) / s.re := by
  have hPower : IntegrableOn
      (fun y : ℝ ↦ y ^ (-(s.re + 1))) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hScale : 0 ≤ Real.sqrt (q : ℝ) * Real.log (q : ℝ) :=
    (polyaVinogradovScale_pos hq).le
  have hDom : IntegrableOn
      (fun y : ℝ ↦
        (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) *
          y ^ (-(s.re + 1))) (Ioi 1) :=
    hPower.const_mul _
  have hActualMeasurable : AEStronglyMeasurable
      (fun y : ℝ ↦
        dirichletCharacterIntervalSum 1 ⌊y⌋₊ q chi *
          (y : ℂ) ^ (-(s + 1))) (volume.restrict (Ioi 1)) := by
    have hPrefix : Measurable
        (fun y : ℝ ↦ dirichletCharacterIntervalSum 1 ⌊y⌋₊ q chi) :=
      (measurable_of_countable
        (fun n : ℕ ↦ dirichletCharacterIntervalSum 1 n q chi)).comp
        Nat.measurable_floor
    have hCpow : ContinuousOn
        (fun y : ℝ ↦ (y : ℂ) ^ (-(s + 1))) (Ioi 1) :=
      continuousOn_of_forall_continuousAt fun y hy ↦
        continuousAt_ofReal_cpow_const y (-(s + 1))
          (Or.inr (zero_lt_one.trans hy).ne')
    exact hPrefix.aestronglyMeasurable.mul
      (hCpow.aestronglyMeasurable measurableSet_Ioi)
  have hBound : ∀ᵐ (y : ℝ) ∂volume.restrict (Ioi 1),
      ‖dirichletCharacterIntervalSum 1 ⌊y⌋₊ q chi *
          (y : ℂ) ^ (-(s + 1))‖ ≤
        (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) *
          y ^ (-(s.re + 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hy)]
    simp only [neg_re, add_re, one_re]
    exact mul_le_mul_of_nonneg_right
      (norm_dirichletCharacterIntervalSum_lt_sqrt_mul_log
        hq chi hchi 1 ⌊y⌋₊).le
      (Real.rpow_nonneg (zero_lt_one.trans hy).le _)
  have hActual : IntegrableOn
      (fun y : ℝ ↦
        dirichletCharacterIntervalSum 1 ⌊y⌋₊ q chi *
          (y : ℂ) ^ (-(s + 1))) (Ioi 1) :=
    hDom.mono' hActualMeasurable hBound
  calc
    ‖∫ y in Ioi (1 : ℝ),
        dirichletCharacterIntervalSum 1 ⌊y⌋₊ q chi *
          (y : ℂ) ^ (-(s + 1))‖ ≤
        ∫ y in Ioi (1 : ℝ),
          ‖dirichletCharacterIntervalSum 1 ⌊y⌋₊ q chi *
            (y : ℂ) ^ (-(s + 1))‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ y in Ioi (1 : ℝ),
          (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) *
            y ^ (-(s.re + 1)) :=
      setIntegral_mono_ae_restrict hActual.norm hDom hBound
    _ = (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) *
        ∫ y in Ioi (1 : ℝ), y ^ (-(s.re + 1)) := by
      rw [integral_const_mul]
    _ = (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) / s.re := by
      rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
      field_simp [hs.ne']
      ring

end PrimitiveLFunctionCentralStrip

theorem character_ne_one_of_isPrimitive
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive) : chi ≠ 1 := by
  intro heq
  have hc : chi.conductor = 1 :=
    DirichletCharacter.eq_one_iff_conductor_eq_one.mp heq
  have hp : chi.conductor = q := hchi
  omega

theorem LFunction_eq_abelIntegral_of_isPrimitive
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (s : ℂ) (hs : 0 < s.re) :
    DirichletCharacter.LFunction chi s =
      s * ∫ y in Set.Ioi (1 : ℝ),
        dirichletCharacterIntervalSum 1 ⌊y⌋₊ q chi *
          (y : ℂ) ^ (-(s + 1)) := by
  simpa [dirichletCharacterIntervalSum] using
    LFunction_eq_abelIntegral_of_prefixBound chi
      (character_ne_one_of_isPrimitive hq chi hchi)
      (Real.sqrt (q : ℝ) * Real.log (q : ℝ))
      (fun n ↦ by
        simpa [dirichletCharacterIntervalSum] using
          (norm_dirichletCharacterIntervalSum_lt_sqrt_mul_log
            hq chi hchi 1 n).le)
      s hs

theorem norm_LFunction_centralStrip_le
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    {sigma t : ℝ} (hsigma_lower : (1 / 2 : ℝ) ≤ sigma)
    (hsigma_upper : sigma ≤ 2) :
    ‖DirichletCharacter.LFunction chi ((sigma : ℂ) + t * I)‖ ≤
      2 * (|t| + 2) * Real.sqrt (q : ℝ) * Real.log (q : ℝ) := by
  let s : ℂ := (sigma : ℂ) + t * I
  have hsigma_pos : 0 < sigma := by linarith
  have hsre : s.re = sigma := by simp [s]
  have hspos : 0 < s.re := hsre.symm ▸ hsigma_pos
  have hscale : 0 ≤ Real.sqrt (q : ℝ) * Real.log (q : ℝ) :=
    (polyaVinogradovScale_pos hq).le
  have hnormS : ‖s‖ ≤ |t| + 2 := by
    calc
      ‖s‖ ≤ ‖(sigma : ℂ)‖ + ‖(t : ℂ) * I‖ := by
        simpa only [s] using norm_add_le (sigma : ℂ) ((t : ℂ) * I)
      _ = |sigma| + |t| := by simp [Real.norm_eq_abs]
      _ = sigma + |t| := by rw [abs_of_nonneg hsigma_pos.le]
      _ ≤ |t| + 2 := by linarith
  have hinv : 1 / sigma ≤ 2 := by
    apply (div_le_iff₀ hsigma_pos).2
    linarith
  have hquot :
      (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) / sigma ≤
        2 * (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) := by
    calc
      (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) / sigma =
          (1 / sigma) *
            (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) := by ring
      _ ≤ 2 * (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) :=
        mul_le_mul_of_nonneg_right hinv hscale
  have hIntegral := norm_characterAbelIntegral_le hq chi hchi hspos
  rw [hsre] at hIntegral
  change ‖DirichletCharacter.LFunction chi s‖ ≤ _
  calc
    ‖DirichletCharacter.LFunction chi s‖ =
        ‖s‖ *
          ‖∫ y in Ioi (1 : ℝ),
            dirichletCharacterIntervalSum 1 ⌊y⌋₊ q chi *
              (y : ℂ) ^ (-(s + 1))‖ := by
      rw [LFunction_eq_abelIntegral_of_isPrimitive hq chi hchi s hspos,
        norm_mul]
    _ ≤ ‖s‖ *
        ((Real.sqrt (q : ℝ) * Real.log (q : ℝ)) / sigma) :=
      mul_le_mul_of_nonneg_left hIntegral (norm_nonneg s)
    _ ≤ (|t| + 2) *
        ((Real.sqrt (q : ℝ) * Real.log (q : ℝ)) / sigma) :=
      mul_le_mul_of_nonneg_right hnormS
        (div_nonneg hscale hsigma_pos.le)
    _ ≤ (|t| + 2) *
        (2 * (Real.sqrt (q : ℝ) * Real.log (q : ℝ))) :=
      mul_le_mul_of_nonneg_left hquot (by positivity)
    _ = 2 * (|t| + 2) * Real.sqrt (q : ℝ) * Real.log (q : ℝ) := by
      ring

end

section
open Complex Set

section FixedStripGammaRatio
theorem one_div_Gamma_eq_prod_mul_one_div_Gamma_add_nat
    (z : ℂ) (n : ℕ) :
    (Complex.Gamma z)⁻¹ =
      (∏ j ∈ Finset.range n, (z + j)) * (Complex.Gamma (z + n))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [ih, Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one,
        Finset.prod_range_succ, Nat.cast_succ]
      ring_nf

theorem Gamma_div_Gamma_eq_prod_mul_beta_div
    (w X : ℂ) (d : ℝ) (hX : 0 < X.re) (hd : 0 < d)
    (hsum : X + (d : ℂ) = w + 11) :
    Complex.Gamma X / Complex.Gamma w =
      (∏ j ∈ Finset.range 11, (w + j)) *
        (Complex.betaIntegral X d / Complex.Gamma d) := by
  have hXd : 0 < (X + (d : ℂ)).re := by simp; linarith
  have hGXd := Complex.Gamma_ne_zero_of_re_pos hXd
  have hGd := Complex.Gamma_ne_zero_of_re_pos
    (show 0 < ((d : ℂ)).re by simpa)
  rw [div_eq_mul_inv, one_div_Gamma_eq_prod_mul_one_div_Gamma_add_nat w 11]
  have hsum' : w + (11 : ℕ) = X + (d : ℂ) := by simpa using hsum.symm
  rw [hsum', Complex.betaIntegral_eq_Gamma_mul_div X d hX
    (show 0 < ((d : ℂ)).re by simpa)]
  field_simp [hGXd, hGd]

theorem norm_betaIntegral_fixed_re_le
    {u : ℂ} {q : ℝ} (hu : (1 / 4 : ℝ) ≤ u.re)
    (hq : (1 / 2 : ℝ) ≤ q) :
    ‖Complex.betaIntegral u q‖ ≤ 12 := by
  rw [Complex.betaIntegral]
  let f : ℝ → ℂ := fun x =>
    (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ ((q : ℂ) - 1)
  let g : ℝ → ℝ := fun x =>
    2 * x ^ (-(3 / 4 : ℝ)) + 2 * (1 - x) ^ (-(1 / 2 : ℝ))
  have hxpow : IntervalIntegrable (fun x : ℝ => x ^ (-(3 / 4 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hhalfpow :
      IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hsubpow :
      IntervalIntegrable (fun x : ℝ => (1 - x) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
    simpa only [sub_zero, sub_self] using (hhalfpow.comp_sub_left 1).symm
  have hg : IntervalIntegrable g volume 0 1 :=
    (hxpow.const_mul 2).add (hsubpow.const_mul 2)
  have hf : IntervalIntegrable f volume 0 1 :=
    Complex.betaIntegral_convergent
      (lt_of_lt_of_le (by norm_num) hu)
      (show 0 < ((q : ℂ)).re by simp; linarith)
  have hpoint : ∀ x : ℝ, x ∈ Icc 0 1 → ‖f x‖ ≤ g x := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · have hzero : ‖(0 : ℂ) ^ (u - 1)‖ ≤ 1 := by
        by_cases h : u - 1 = 0
        · rw [h, Complex.cpow_zero, norm_one]
        · rw [Complex.zero_cpow h, norm_zero]
          norm_num
      have htwo : ‖(0 : ℂ) ^ (u - 1)‖ ≤ 2 := hzero.trans (by norm_num)
      simpa [f, g] using htwo
    rcases eq_or_ne x 1 with rfl | hx1
    · have hzero : ‖(0 : ℂ) ^ ((q : ℂ) - 1)‖ ≤ 1 := by
        by_cases h : (q : ℂ) - 1 = 0
        · rw [h, Complex.cpow_zero, norm_one]
        · rw [Complex.zero_cpow h, norm_zero]
          norm_num
      have htwo : ‖(0 : ℂ) ^ ((q : ℂ) - 1)‖ ≤ 2 := hzero.trans (by norm_num)
      simpa [f, g] using htwo
    have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have hxlt : x < 1 := lt_of_le_of_ne hx.2 hx1
    have hsubpos : 0 < 1 - x := sub_pos.mpr hxlt
    dsimp [f]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
    rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos hsubpos]
    simp only [sub_re, one_re, ofReal_re]
    have hxpow_le : x ^ (u.re - 1) ≤ x ^ (-(3 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hxpos hx.2 (by linarith)
    have hsubpow_le :
        (1 - x) ^ (q - 1) ≤ (1 - x) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hsubpos (sub_le_self 1 hxpos.le) (by linarith)
    have hxnonneg := Real.rpow_nonneg hxpos.le (u.re - 1)
    have hsubnonneg := Real.rpow_nonneg hsubpos.le (q - 1)
    have hbase :
        x ^ (u.re - 1) * (1 - x) ^ (q - 1) ≤
          x ^ (-(3 / 4 : ℝ)) * (1 - x) ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul hxpow_le hsubpow_le hsubnonneg
        (Real.rpow_nonneg hxpos.le (-(3 / 4 : ℝ)))
    have hmajor :
        x ^ (-(3 / 4 : ℝ)) * (1 - x) ^ (-(1 / 2 : ℝ)) ≤ g x := by
      by_cases hhalf : x ≤ 1 / 2
      · have hsubhalf : (1 / 2 : ℝ) ≤ 1 - x := by linarith
        have hone :
            (1 - x) ^ (-(1 / 2 : ℝ)) ≤ (1 - x) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hsubpos (sub_le_self 1 hxpos.le) (by norm_num)
        have hinv : (1 - x) ^ (-(1 : ℝ)) ≤ 2 := by
          rw [Real.rpow_neg_one, ← one_div]
          exact (one_div_le hsubpos (by norm_num)).2 hsubhalf
        dsimp [g]
        have hxrp := Real.rpow_nonneg hxpos.le (-(3 / 4 : ℝ))
        have hsrp := Real.rpow_nonneg hsubpos.le (-(1 / 2 : ℝ))
        nlinarith
      · have hxhalf : (1 / 2 : ℝ) ≤ x := le_of_not_ge hhalf
        have hone :
            x ^ (-(3 / 4 : ℝ)) ≤ x ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hxpos hx.2 (by norm_num)
        have hinv : x ^ (-(1 : ℝ)) ≤ 2 := by
          rw [Real.rpow_neg_one, ← one_div]
          exact (one_div_le hxpos (by norm_num)).2 hxhalf
        dsimp [g]
        have hxrp := Real.rpow_nonneg hxpos.le (-(3 / 4 : ℝ))
        have hsrp := Real.rpow_nonneg hsubpos.le (-(1 / 2 : ℝ))
        nlinarith
    exact hbase.trans hmajor
  calc
    _ ≤ ∫ x in (0 : ℝ)..1, ‖f x‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ x in (0 : ℝ)..1, g x :=
      intervalIntegral.integral_mono_on (by norm_num) hf.norm hg hpoint
    _ = 12 := by
      dsimp [g]
      rw [intervalIntegral.integral_add (hxpow.const_mul 2) (hsubpow.const_mul 2),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      have hsub :
          (∫ x in (0 : ℝ)..1, (1 - x) ^ (-(1 / 2 : ℝ))) =
            ∫ x in (0 : ℝ)..1, x ^ (-(1 / 2 : ℝ)) := by
        simpa using intervalIntegral.integral_comp_sub_left
          (a := (0 : ℝ)) (b := 1) (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) 1
      rw [hsub, integral_rpow (Or.inl (by norm_num)),
        integral_rpow (Or.inl (by norm_num))]
      norm_num

theorem exists_norm_one_div_Gamma_Icc_le :
    ∃ K : ℝ, 0 < K ∧ ∀ d : ℝ, (1 / 2 : ℝ) ≤ d → d ≤ 11 →
      ‖(Complex.Gamma (d : ℂ))⁻¹‖ ≤ K := by
  have hcont : Continuous (fun d : ℝ => ‖(Complex.Gamma (d : ℂ))⁻¹‖) :=
    (Complex.differentiable_one_div_Gamma.continuous.comp
      Complex.continuous_ofReal).norm
  obtain ⟨c, hc⟩ := bddAbove_def.mp
    (IsCompact.bddAbove_image isCompact_Icc hcont.continuousOn)
  let K : ℝ := max c 0 + 1
  refine ⟨K, by dsimp [K]; linarith [le_max_right c 0], ?_⟩
  intro d hd hd11
  have hdmem : d ∈ Icc (1 / 2 : ℝ) 11 := ⟨hd, hd11⟩
  exact (hc _ (mem_image_of_mem _ hdmem)).trans
    (by dsimp [K]; linarith [le_max_left c 0])

theorem norm_prod_range_eleven_add_le
    (w : ℂ) (t : ℝ)
    (hwlower : -(5 : ℝ) ≤ w.re) (hwupper : w.re ≤ (3 / 4 : ℝ))
    (hwim : |w.im| = |t| / 2) :
    ‖∏ j ∈ Finset.range 11, (w + j)‖ ≤
      (6 : ℝ) ^ 11 * (|t| + 2) ^ 11 := by
  have hfactor : ∀ j ∈ Finset.range 11,
      ‖w + (j : ℂ)‖ ≤ 6 * (|t| + 2) := by
    intro j hj
    have hjlt : j < 11 := Finset.mem_range.mp hj
    have hjle : j ≤ 10 := Nat.le_pred_of_lt hjlt
    have hjreal : (j : ℝ) ≤ 10 := by exact_mod_cast hjle
    have hjnonneg : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hreabs : |(w + (j : ℂ)).re| ≤ 43 / 4 := by
      rw [add_re, natCast_re]
      apply abs_le.mpr
      constructor <;> linarith
    have himabs : |(w + (j : ℂ)).im| = |t| / 2 := by
      simp only [add_im, natCast_im, add_zero, hwim]
    calc
      ‖w + (j : ℂ)‖ ≤ |(w + (j : ℂ)).re| + |(w + (j : ℂ)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 43 / 4 + |t| / 2 := by rw [himabs]; gcongr
      _ ≤ 6 * (|t| + 2) := by nlinarith [abs_nonneg t]
  calc
    ‖∏ j ∈ Finset.range 11, (w + j)‖ ≤
        ∏ j ∈ Finset.range 11, ‖w + (j : ℂ)‖ :=
      Finset.norm_prod_le _ _
    _ ≤ ∏ _j ∈ Finset.range 11, (6 * (|t| + 2)) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hfactor
    _ = (6 * (|t| + 2)) ^ 11 := by simp
    _ = (6 : ℝ) ^ 11 * (|t| + 2) ^ 11 := by ring

theorem norm_Gamma_div_Gamma_fixedStrip_le
    (K : ℝ)
    (hK : ∀ d : ℝ, (1 / 2 : ℝ) ≤ d → d ≤ 11 →
      ‖(Complex.Gamma (d : ℂ))⁻¹‖ ≤ K)
    (a : ℝ) (s : ℂ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hslo : -(10 : ℝ) ≤ s.re) (hshi : s.re ≤ (1 / 2 : ℝ)) :
    ‖Complex.Gamma ((1 - s + (a : ℂ)) / 2) /
        Complex.Gamma ((s + (a : ℂ)) / 2)‖ ≤
      (12 * K * 6 ^ 11) * (|s.im| + 2) ^ 11 := by
  let w : ℂ := ((starRingEnd ℂ) s + (a : ℂ)) / 2
  let X : ℂ := (1 - s + (a : ℂ)) / 2
  let d : ℝ := 21 / 2 + s.re
  have hwlower : -(5 : ℝ) ≤ w.re := by
    rw [show w.re = (s.re + a) / 2 by norm_num [w]]
    linarith
  have hwupper : w.re ≤ (3 / 4 : ℝ) := by
    rw [show w.re = (s.re + a) / 2 by norm_num [w]]
    linarith
  have hwim : |w.im| = |s.im| / 2 := by
    rw [show w.im = -s.im / 2 by norm_num [w], abs_div, abs_neg]
    norm_num
  have hX : (1 / 4 : ℝ) ≤ X.re := by
    rw [show X.re = (1 - s.re + a) / 2 by norm_num [X]]
    linarith
  have hdlo : (1 / 2 : ℝ) ≤ d := by dsimp [d]; linarith
  have hdhi : d ≤ 11 := by dsimp [d]; linarith
  have hsum : X + (d : ℂ) = w + 11 := by
    dsimp [X, d, w]
    apply Complex.ext
    · norm_num
      ring
    · norm_num
  have hidentity := Gamma_div_Gamma_eq_prod_mul_beta_div w X d
    (lt_of_lt_of_le (by norm_num) hX) (lt_of_lt_of_le (by norm_num) hdlo) hsum
  have hwconj : w = (starRingEnd ℂ) ((s + (a : ℂ)) / 2) := by
    dsimp [w]
    rw [map_div₀, map_add, map_ofNat]
    norm_num
  have hdennorm :
      ‖Complex.Gamma ((s + (a : ℂ)) / 2)‖ = ‖Complex.Gamma w‖ := by
    have h := congrArg norm (Complex.Gamma_conj ((s + (a : ℂ)) / 2))
    rw [Complex.norm_conj] at h
    rw [hwconj, h]
  have hquotnorm :
      ‖Complex.Gamma X / Complex.Gamma ((s + (a : ℂ)) / 2)‖ =
        ‖Complex.Gamma X / Complex.Gamma w‖ := by
    simp only [norm_div, hdennorm]
  have hprod := norm_prod_range_eleven_add_le w s.im hwlower hwupper hwim
  have hresidual :
      ‖Complex.betaIntegral X d / Complex.Gamma d‖ ≤ 12 * K := by
    rw [div_eq_mul_inv, norm_mul]
    exact mul_le_mul (norm_betaIntegral_fixed_re_le hX hdlo)
      (hK d hdlo hdhi) (norm_nonneg _) (by norm_num)
  rw [show (1 - s + (a : ℂ)) / 2 = X by rfl, hquotnorm, hidentity, norm_mul]
  calc
    _ ≤ ((6 : ℝ) ^ 11 * (|s.im| + 2) ^ 11) * (12 * K) :=
      mul_le_mul hprod hresidual (norm_nonneg _)
        (mul_nonneg (by positivity) (by positivity))
    _ = (12 * K * 6 ^ 11) * (|s.im| + 2) ^ 11 := by ring

theorem norm_GammaR_div_GammaR_le_Gamma_div_Gamma
    (a : ℝ) (s : ℂ) (hs : s.re ≤ (1 / 2 : ℝ)) :
    ‖Complex.Gammaℝ (1 - s + (a : ℂ)) /
        Complex.Gammaℝ (s + (a : ℂ))‖ ≤
      ‖Complex.Gamma ((1 - s + (a : ℂ)) / 2) /
        Complex.Gamma ((s + (a : ℂ)) / 2)‖ := by
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def]
  have hfactor :
      ((Real.pi : ℂ) ^ (-(1 - s + (a : ℂ)) / 2) *
          Complex.Gamma ((1 - s + (a : ℂ)) / 2)) /
        ((Real.pi : ℂ) ^ (-(s + (a : ℂ)) / 2) *
          Complex.Gamma ((s + (a : ℂ)) / 2)) =
      (((Real.pi : ℂ) ^ (-(1 - s + (a : ℂ)) / 2)) /
          ((Real.pi : ℂ) ^ (-(s + (a : ℂ)) / 2))) *
        (Complex.Gamma ((1 - s + (a : ℂ)) / 2) /
          Complex.Gamma ((s + (a : ℂ)) / 2)) := by
    rw [div_eq_mul_inv, mul_inv]
    ring
  rw [hfactor, norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, ← Real.rpow_sub Real.pi_pos]
  have hexp :
      (-(1 - s + (a : ℂ)) / 2).re - (-(s + (a : ℂ)) / 2).re =
        s.re - 1 / 2 := by
    norm_num
    ring
  rw [hexp]
  exact Real.rpow_le_one_of_one_le_of_nonpos
    (le_trans (by norm_num) Real.two_le_pi) (by linarith)

theorem even_inv_for_gammaFactor
    {q : ℕ} {chi : DirichletCharacter ℂ q} (hchi : chi.Even) :
    (chi⁻¹).Even := by
  simp only [DirichletCharacter.Even] at hchi ⊢
  rw [MulChar.inv_apply_eq_inv', hchi, inv_one]

theorem odd_inv_for_gammaFactor
    {q : ℕ} {chi : DirichletCharacter ℂ q} (hchi : chi.Odd) :
    (chi⁻¹).Odd := by
  simp only [DirichletCharacter.Odd] at hchi ⊢
  rw [MulChar.inv_apply_eq_inv', hchi]
  norm_num

end FixedStripGammaRatio

theorem exists_norm_gammaFactor_ratio_fixedStrip_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q) (s : ℂ),
        -(10 : ℝ) ≤ s.re →
        s.re ≤ (1 / 2 : ℝ) →
        ‖DirichletCharacter.gammaFactor chi⁻¹ (1 - s) /
          DirichletCharacter.gammaFactor chi s‖ ≤
          C * (|s.im| + 2) ^ 11 := by
  obtain ⟨K, hKpos, hK⟩ := exists_norm_one_div_Gamma_Icc_le
  let C : ℝ := 12 * K * 6 ^ 11
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro q _ chi s hslo hshi
  have hbound (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
      ‖Complex.Gammaℝ (1 - s + (a : ℂ)) /
          Complex.Gammaℝ (s + (a : ℂ))‖ ≤
        C * (|s.im| + 2) ^ 11 :=
    (norm_GammaR_div_GammaR_le_Gamma_div_Gamma a s hshi).trans
      (norm_Gamma_div_Gamma_fixedStrip_le K hK a s ha0 ha1 hslo hshi)
  rcases chi.even_or_odd with heven | hodd
  · rw [(even_inv_for_gammaFactor heven).gammaFactor_def, heven.gammaFactor_def]
    simpa using hbound 0 (by norm_num) (by norm_num)
  · rw [(odd_inv_for_gammaFactor hodd).gammaFactor_def, hodd.gammaFactor_def]
    convert hbound 1 (by norm_num) (by norm_num) using 1

end

section
open Complex

theorem norm_LFunction_farRight_le_three
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) (z : ℂ)
    (hz : (2 : ℝ) ≤ z.re) :
    ‖DirichletCharacter.LFunction chi z‖ ≤ 3 := by
  have hz1 : 1 < z.re := one_lt_two.trans_le hz
  have hsummable : LSeriesSummable (chi ·) z :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re chi hz1
  rw [DirichletCharacter.LFunction_eq_LSeries chi hz1, LSeries]
  calc
    ‖∑' n : ℕ, LSeries.term (chi ·) z n‖ ≤
        ∑' n : ℕ, ‖LSeries.term (chi ·) z n‖ :=
      norm_tsum_le_tsum_norm hsummable.norm
    _ ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := by
      apply hsummable.norm.tsum_le_tsum
      · intro n
        rw [LSeries.norm_term_eq]
        split_ifs with hn
        · simp
        · have hn1 : (1 : ℝ) ≤ n := by
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
          have hpow : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ z.re := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le hn1 hz
          calc
            ‖chi n‖ / (n : ℝ) ^ z.re ≤ 1 / (n : ℝ) ^ z.re :=
              div_le_div_of_nonneg_right (chi.norm_le_one n)
                (Real.rpow_nonneg (Nat.cast_nonneg n) z.re)
            _ ≤ 1 / (n : ℝ) ^ 2 :=
              one_div_le_one_div_of_le (by positivity) hpow
      · exact Real.summable_one_div_nat_pow.mpr (by norm_num)
    _ = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
    _ ≤ 3 := by nlinarith [Real.pi_nonneg, Real.pi_le_four]

theorem exists_norm_LFunction_fixedStrip_le_const_mul_pow_twelve :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q], 1 < q →
        ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ s : ℂ, -(10 : ℝ) ≤ s.re → s.re ≤ (1 / 2 : ℝ) →
            ‖DirichletCharacter.LFunction chi s‖ ≤
              C * ((q : ℝ) * (|s.im| + 2)) ^ 12 := by
  obtain ⟨Cgamma, hCgamma, hgamma⟩ :=
    exists_norm_gammaFactor_ratio_fixedStrip_le
  refine ⟨3 * Cgamma, mul_pos (by norm_num) hCgamma, ?_⟩
  intro q _ hq chi hchi s hslo hshi
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := one_le_two.trans hq2
  have hq0 : (0 : ℝ) ≤ q := zero_le_one.trans hq1
  have hqpos : (0 : ℝ) < q := zero_lt_one.trans_le hq1
  have hT2 : (2 : ℝ) ≤ |s.im| + 2 := by linarith [abs_nonneg s.im]
  have hT1 : (1 : ℝ) ≤ |s.im| + 2 := one_le_two.trans hT2
  have hT0 : (0 : ℝ) ≤ |s.im| + 2 := zero_le_one.trans hT1
  have hchiInv : chi⁻¹.IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
    exact hchi
  have hgamma' := hgamma q chi s hslo hshi
  rw [norm_LFunction_eq_functionalEquation_of_isPrimitive hq chi hchi s hshi]
  by_cases hmid : -(1 : ℝ) ≤ s.re
  · have hreflected := norm_LFunction_centralStrip_le hq chi⁻¹ hchiInv
      (sigma := 1 - s.re) (t := -s.im) (by linarith) (by linarith)
    have hreflectArg :
        (((1 - s.re : ℝ) : ℂ) + ((-s.im : ℝ) : ℂ) * I) = 1 - s := by
      apply Complex.ext <;> simp
    rw [hreflectArg] at hreflected
    simp only [abs_neg] at hreflected
    have hqpow :
        (q : ℝ) ^ ((1 : ℝ) / 2 - s.re) ≤ (q : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
    have hsqrt : Real.sqrt (q : ℝ) ≤ q :=
      Real.sqrt_le_self_iff.mpr (Or.inr hq1)
    have hlog : Real.log (q : ℝ) ≤ q :=
      (Real.log_le_sub_one_of_pos hqpos).trans
        (sub_le_self _ zero_le_one)
    have hqpowFour : (q : ℝ) ^ 4 ≤ (q : ℝ) ^ 12 :=
      pow_le_pow_right₀ hq1 (by norm_num)
    calc
      (q : ℝ) ^ ((1 : ℝ) / 2 - s.re) *
            ‖DirichletCharacter.LFunction chi⁻¹ (1 - s)‖ *
          ‖DirichletCharacter.gammaFactor chi⁻¹ (1 - s) /
            DirichletCharacter.gammaFactor chi s‖ ≤
          (q : ℝ) ^ 2 *
              (2 * (|s.im| + 2) * Real.sqrt (q : ℝ) * Real.log (q : ℝ)) *
            (Cgamma * (|s.im| + 2) ^ 11) := by
        gcongr
      _ ≤ (q : ℝ) ^ 2 *
              (2 * (|s.im| + 2) * (q : ℝ) * (q : ℝ)) *
            (Cgamma * (|s.im| + 2) ^ 11) := by
        gcongr
      _ = (2 * Cgamma) * (q : ℝ) ^ 4 * (|s.im| + 2) ^ 12 := by
        ring
      _ ≤ (3 * Cgamma) * (q : ℝ) ^ 12 * (|s.im| + 2) ^ 12 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (by nlinarith) hqpowFour (pow_nonneg hq0 4)
            (by positivity))
          (pow_nonneg hT0 12)
      _ = (3 * Cgamma) * ((q : ℝ) * (|s.im| + 2)) ^ 12 := by
        rw [mul_pow]
        ring
  · have hreflected := norm_LFunction_farRight_le_three chi⁻¹ (1 - s) (by
      simp only [sub_re, one_re]
      linarith)
    have hqpow :
        (q : ℝ) ^ ((1 : ℝ) / 2 - s.re) ≤ (q : ℝ) ^ (11 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
    have hqpowstep : (q : ℝ) ^ 11 ≤ (q : ℝ) ^ 12 := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (pow_nonneg hq0 11) hq1
    have hTpowstep : (|s.im| + 2) ^ 11 ≤ (|s.im| + 2) ^ 12 := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (pow_nonneg hT0 11) hT1
    calc
      (q : ℝ) ^ ((1 : ℝ) / 2 - s.re) *
            ‖DirichletCharacter.LFunction chi⁻¹ (1 - s)‖ *
          ‖DirichletCharacter.gammaFactor chi⁻¹ (1 - s) /
            DirichletCharacter.gammaFactor chi s‖ ≤
          (q : ℝ) ^ 11 * 3 * (Cgamma * (|s.im| + 2) ^ 11) := by
        gcongr
      _ = (3 * Cgamma) * (q : ℝ) ^ 11 * (|s.im| + 2) ^ 11 := by
        ring
      _ ≤ (3 * Cgamma) * (q : ℝ) ^ 12 * (|s.im| + 2) ^ 12 := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hqpowstep (by positivity)) hTpowstep
          (pow_nonneg hT0 11) (by positivity)
      _ = (3 * Cgamma) * ((q : ℝ) * (|s.im| + 2)) ^ 12 := by
        rw [mul_pow]
        ring

section PrimitiveLFunctionFixedStrip
theorem natCast_le_four_pow (n : ℕ) : (n : ℝ) ≤ 4 ^ n := by
  exact_mod_cast (Nat.lt_pow_self (n := n) (a := 4) (by omega)).le

end PrimitiveLFunctionFixedStrip

theorem exists_norm_LFunction_fixedStrip_le_pow :
    ∃ A : ℕ, 12 ≤ A ∧
      ∀ (q : ℕ) [NeZero q], 1 < q →
        ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ s : ℂ, -(10 : ℝ) ≤ s.re → s.re ≤ (1 / 2 : ℝ) →
            ‖DirichletCharacter.LFunction chi s‖ ≤
              ((q : ℝ) * (|s.im| + 2)) ^ A := by
  obtain ⟨C, _hCpos, hC⟩ :=
    exists_norm_LFunction_fixedStrip_le_const_mul_pow_twelve
  obtain ⟨n : ℕ, hn⟩ := exists_nat_ge C
  refine ⟨n + 12, by omega, ?_⟩
  intro q _ hq chi hchi s hslo hshi
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hT2 : (2 : ℝ) ≤ |s.im| + 2 := by linarith [abs_nonneg s.im]
  have hbase4 : (4 : ℝ) ≤ (q : ℝ) * (|s.im| + 2) := by
    nlinarith
  have hbase0 : (0 : ℝ) ≤ (q : ℝ) * (|s.im| + 2) :=
    zero_le_four.trans hbase4
  have hCbase : C ≤ ((q : ℝ) * (|s.im| + 2)) ^ n := by
    calc
      C ≤ (n : ℝ) := hn
      _ ≤ 4 ^ n := natCast_le_four_pow n
      _ ≤ ((q : ℝ) * (|s.im| + 2)) ^ n :=
        pow_le_pow_left₀ (by norm_num) hbase4 n
  calc
    ‖DirichletCharacter.LFunction chi s‖ ≤
        C * ((q : ℝ) * (|s.im| + 2)) ^ 12 :=
      hC q hq chi hchi s hslo hshi
    _ ≤ ((q : ℝ) * (|s.im| + 2)) ^ n *
        ((q : ℝ) * (|s.im| + 2)) ^ 12 :=
      mul_le_mul_of_nonneg_right hCbase (pow_nonneg hbase0 12)
    _ = ((q : ℝ) * (|s.im| + 2)) ^ (n + 12) := by
      rw [pow_add]

end

section
open Complex

section PrimitiveLFunctionRadiusTwelve
theorem radiusTwelveSphere_geometry
    (t : ℝ) (z : ℂ)
    (hz : z ∈ sphere ((2 : ℂ) + t * I) 12) :
    -(10 : ℝ) ≤ z.re ∧ z.re ≤ 14 ∧
      |z.im| + 2 ≤ 7 * (|t| + 2) := by
  have hdist : ‖z - ((2 : ℂ) + t * I)‖ = 12 := by
    simpa [mem_sphere, Complex.dist_eq] using hz
  have hre : |z.re - 2| ≤ 12 := by
    simpa using (Complex.abs_re_le_norm (z - ((2 : ℂ) + t * I))).trans hdist.le
  have him : |z.im - t| ≤ 12 := by
    simpa using (Complex.abs_im_le_norm (z - ((2 : ℂ) + t * I))).trans hdist.le
  have hi := (abs_add_le (z.im - t) t).trans (add_le_add him (le_refl |t|))
  rw [sub_add_cancel] at hi
  obtain ⟨hrelo, hrehi⟩ := abs_le.mp hre
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [hrelo, hrehi, hi, abs_nonneg t]

end PrimitiveLFunctionRadiusTwelve

theorem exists_nat_norm_LFunction_radiusTwelveSphere_le :
    ∃ E : ℕ, 36 ≤ E ∧
      ∀ (q : ℕ) [NeZero q], 1 < q →
        ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ (t : ℝ) (z : ℂ),
            z ∈ sphere ((2 : ℂ) + t * I) 12 →
              ‖DirichletCharacter.LFunction chi z‖ ≤
                ((q : ℝ) * (|t| + 2)) ^ E := by
  obtain ⟨A, hA, hstrip⟩ := exists_norm_LFunction_fixedStrip_le_pow
  refine ⟨3 * A, by omega, ?_⟩
  intro q _ hq chi hchi t z hz
  obtain ⟨hzlo, _hzhi, hzheight⟩ := radiusTwelveSphere_geometry t z hz
  let B : ℝ := (q : ℝ) * (|t| + 2)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := one_le_two.trans hq2
  have hq0 : (0 : ℝ) ≤ q := zero_le_one.trans hq1
  have hqpos : (0 : ℝ) < q := zero_lt_one.trans_le hq1
  have hT2 : (2 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
  have hT1 : (1 : ℝ) ≤ |t| + 2 := one_le_two.trans hT2
  have hB4 : (4 : ℝ) ≤ B := by
    dsimp [B]
    nlinarith
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB0 : (0 : ℝ) ≤ B := zero_le_one.trans hB1
  have hqB : (q : ℝ) ≤ B := by
    calc
      (q : ℝ) = (q : ℝ) * 1 := by ring
      _ ≤ (q : ℝ) * (|t| + 2) :=
        mul_le_mul_of_nonneg_left hT1 hq0
      _ = B := rfl
  by_cases hleft : z.re ≤ (1 / 2 : ℝ)
  · have hzT0 : (0 : ℝ) ≤ |z.im| + 2 := by positivity
    have hlocal : (q : ℝ) * (|z.im| + 2) ≤ B ^ 3 := by
      calc
        (q : ℝ) * (|z.im| + 2) ≤
            (q : ℝ) * (7 * (|t| + 2)) :=
          mul_le_mul_of_nonneg_left hzheight hq0
        _ = 7 * B := by simp [B]; ring
        _ ≤ B ^ 2 * B := by
          apply mul_le_mul_of_nonneg_right _ hB0
          nlinarith [sq_nonneg B]
        _ = B ^ 3 := by ring
    calc
      ‖DirichletCharacter.LFunction chi z‖ ≤
          ((q : ℝ) * (|z.im| + 2)) ^ A :=
        hstrip q hq chi hchi z hzlo hleft
      _ ≤ (B ^ 3) ^ A :=
        pow_le_pow_left₀ (mul_nonneg hq0 hzT0) hlocal A
      _ = B ^ (3 * A) := by rw [pow_mul]
  · have hhalf : (1 / 2 : ℝ) ≤ z.re := le_of_not_ge hleft
    by_cases hcentral : z.re ≤ 2
    · have hcentralBound := norm_LFunction_centralStrip_le hq chi hchi
          (sigma := z.re) (t := z.im) hhalf hcentral
      have hzarg : (((z.re : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * I) = z := by
        apply Complex.ext <;> simp
      rw [hzarg] at hcentralBound
      have hsqrt : Real.sqrt (q : ℝ) ≤ q :=
        Real.sqrt_le_self_iff.mpr (Or.inr hq1)
      have hlog : Real.log (q : ℝ) ≤ q :=
        (Real.log_le_sub_one_of_pos hqpos).trans
          (sub_le_self _ zero_le_one)
      have h14 : (14 : ℝ) ≤ B ^ 2 := by
        nlinarith [sq_nonneg B]
      have hcentralPower :
          2 * (|z.im| + 2) * Real.sqrt (q : ℝ) * Real.log (q : ℝ) ≤
            B ^ 4 := by
        calc
          2 * (|z.im| + 2) * Real.sqrt (q : ℝ) * Real.log (q : ℝ) ≤
              2 * (7 * (|t| + 2)) * (q : ℝ) * (q : ℝ) := by
            gcongr
          _ = 14 * (q : ℝ) * B := by simp [B]; ring
          _ ≤ 14 * B * B := by gcongr
          _ = 14 * B ^ 2 := by ring
          _ ≤ B ^ 2 * B ^ 2 :=
            mul_le_mul_of_nonneg_right h14 (sq_nonneg B)
          _ = B ^ 4 := by ring
      calc
        ‖DirichletCharacter.LFunction chi z‖ ≤
            2 * (|z.im| + 2) * Real.sqrt (q : ℝ) * Real.log (q : ℝ) :=
          hcentralBound
        _ ≤ B ^ 4 := hcentralPower
        _ ≤ B ^ (3 * A) :=
          pow_le_pow_right₀ hB1 (by omega)
    · have hfar : (2 : ℝ) ≤ z.re := le_of_not_ge hcentral
      have hfarBound := norm_LFunction_farRight_le_three chi z hfar
      have hBpow : B ≤ B ^ (3 * A) := by
        calc
          B = B ^ 1 := by simp
          _ ≤ B ^ (3 * A) := pow_le_pow_right₀ hB1 (by omega)
      exact hfarBound.trans (le_trans (by linarith) hBpow)

theorem exists_nat_norm_LFunction_radiusTwelveSphere_le_exp_mul_center :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q], 1 < q →
        ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ (t : ℝ) (z : ℂ),
            z ∈ sphere ((2 : ℂ) + t * I) 12 →
              ‖DirichletCharacter.LFunction chi z‖ ≤
                Real.exp
                    ((A : ℝ) * Real.log ((q : ℝ) * (|t| + 2))) *
                  ‖DirichletCharacter.LFunction chi ((2 : ℂ) + t * I)‖ := by
  obtain ⟨E, hE, habsolute⟩ :=
    exists_nat_norm_LFunction_radiusTwelveSphere_le
  refine ⟨E + 1, by omega, ?_⟩
  intro q _ hq chi hchi t z hz
  let c : ℂ := (2 : ℂ) + t * I
  let B : ℝ := (q : ℝ) * (|t| + 2)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hT2 : (2 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
  have hB4 : (4 : ℝ) ≤ B := by
    dsimp [B]
    nlinarith
  have hBpos : (0 : ℝ) < B := zero_lt_four.trans_le hB4
  have hc : DirichletCharacter.LFunction chi c ≠ 0 := by
    have hc_re : 1 < c.re := by simp [c]
    rw [DirichletCharacter.LFunction_eq_LSeries chi hc_re]
    exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re chi hc_re
  have hinv : ‖(DirichletCharacter.LFunction chi c)⁻¹‖ ≤ 3 := by
    simpa [c] using norm_inv_LFunction_two_add_mul_I_le_three chi t
  have hone_center :
      (1 : ℝ) ≤ 3 * ‖DirichletCharacter.LFunction chi c‖ := by
    calc
      (1 : ℝ) = ‖(DirichletCharacter.LFunction chi c)⁻¹ *
          DirichletCharacter.LFunction chi c‖ := by
        rw [inv_mul_cancel₀ hc, norm_one]
      _ = ‖(DirichletCharacter.LFunction chi c)⁻¹‖ *
          ‖DirichletCharacter.LFunction chi c‖ := norm_mul _ _
      _ ≤ 3 * ‖DirichletCharacter.LFunction chi c‖ :=
        mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
  have hone_base_center :
      (1 : ℝ) ≤ B * ‖DirichletCharacter.LFunction chi c‖ := by
    exact hone_center.trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have habs : ‖DirichletCharacter.LFunction chi z‖ ≤ B ^ E := by
    simpa [B, c] using habsolute q hq chi hchi t z hz
  have hexp :
      Real.exp (((E + 1 : ℕ) : ℝ) * Real.log B) = B ^ (E + 1) := by
    rw [Real.exp_nat_mul, Real.exp_log hBpos]
  calc
    ‖DirichletCharacter.LFunction chi z‖ ≤ B ^ E := habs
    _ = B ^ E * 1 := by ring
    _ ≤ B ^ E * (B * ‖DirichletCharacter.LFunction chi c‖) :=
      mul_le_mul_of_nonneg_left hone_base_center (pow_nonneg hBpos.le E)
    _ = B ^ (E + 1) * ‖DirichletCharacter.LFunction chi c‖ := by
      rw [pow_succ]
      ring
    _ = Real.exp (((E + 1 : ℕ) : ℝ) * Real.log B) *
        ‖DirichletCharacter.LFunction chi c‖ := by rw [hexp]
    _ = Real.exp
          (((E + 1 : ℕ) : ℝ) *
            Real.log ((q : ℝ) * (|t| + 2))) *
        ‖DirichletCharacter.LFunction chi ((2 : ℂ) + t * I)‖ := by
      rfl

end

section
open Asymptotics Complex Filter Set

section RiemannZetaAbel

noncomputable def zetaFractionalTail (u : ℝ) : ℂ :=
  (Ioi (1 : ℝ)).indicator (fun x : ℝ => ((Int.fract x : ℝ) : ℂ)) u

noncomputable def zetaFractionalMellin (s : ℂ) : ℂ :=
  mellin zetaFractionalTail (-s)

theorem measurable_zetaFractionalTail :
    Measurable zetaFractionalTail :=
  (Complex.continuous_ofReal.measurable.comp measurable_fract).indicator
    measurableSet_Ioi

theorem norm_zetaFractionalTail_le_one (u : ℝ) :
    ‖zetaFractionalTail u‖ ≤ 1 := by
  by_cases hu : 1 < u
  · simpa [zetaFractionalTail, hu, Complex.norm_real, Real.norm_eq_abs,
      Int.abs_fract] using
      (Int.fract_lt_one u).le
  · simp [zetaFractionalTail, hu]

theorem locallyIntegrable_zetaFractionalTail :
    LocallyIntegrable zetaFractionalTail := by
  refine (locallyIntegrable_const (1 : ℂ)).mono
    measurable_zetaFractionalTail.aestronglyMeasurable ?_
  filter_upwards with u
  simpa using norm_zetaFractionalTail_le_one u

theorem zetaFractionalTail_isBigO_atTop :
    zetaFractionalTail =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  refine isBigO_iff.mpr ⟨1, Eventually.of_forall fun u => ?_⟩
  simpa using norm_zetaFractionalTail_le_one u

theorem zetaFractionalTail_isBigO_nhdsGT_zero (b : ℝ) :
    zetaFractionalTail =O[𝓝[>] 0] (fun u : ℝ => u ^ (-b)) := by
  have hsmall : ∀ᶠ u : ℝ in 𝓝[>] 0, u < 1 :=
    Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [hsmall] with u hu
  simp [zetaFractionalTail, not_lt.mpr hu.le]

theorem mellinConvergent_zetaFractionalTail
    {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent zetaFractionalTail (-s) := by
  refine mellinConvergent_of_isBigO_rpow
    (a := 0) (b := (-s).re - 1)
    (locallyIntegrable_zetaFractionalTail.locallyIntegrableOn (Ioi 0))
    (by simpa using zetaFractionalTail_isBigO_atTop) ?_
    (zetaFractionalTail_isBigO_nhdsGT_zero ((-s).re - 1)) ?_
  · simpa using hs
  · linarith

theorem differentiableAt_zetaFractionalMellin
    {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ zetaFractionalMellin s := by
  have hMellin : DifferentiableAt ℂ (mellin zetaFractionalTail) (-s) := by
    refine mellin_differentiableAt_of_isBigO_rpow
      (a := 0) (b := (-s).re - 1)
      (locallyIntegrable_zetaFractionalTail.locallyIntegrableOn (Ioi 0))
      (by simpa using zetaFractionalTail_isBigO_atTop) ?_
      (zetaFractionalTail_isBigO_nhdsGT_zero ((-s).re - 1)) ?_
    · simpa using hs
    · linarith
  exact hMellin.comp s differentiableAt_id.neg

theorem zetaFractionalMellin_eq_integral (s : ℂ) :
    zetaFractionalMellin s =
      ∫ u in Ioi (1 : ℝ),
        (((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))) := by
  rw [zetaFractionalMellin, mellin]
  simp only [smul_eq_mul]
  calc
    (∫ u : ℝ in Ioi 0,
        (u : ℂ) ^ (-s - 1) * zetaFractionalTail u) =
        ∫ u : ℝ in Ioi 0, (Ioi (1 : ℝ)).indicator
          (fun x : ℝ =>
            (x : ℂ) ^ (-s - 1) * ((Int.fract x : ℝ) : ℂ)) u := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      by_cases hu : 1 < u <;> simp [zetaFractionalTail, hu]
    _ = ∫ u : ℝ in Ioi (0 : ℝ) ∩ Ioi 1,
        (u : ℂ) ^ (-s - 1) * ((Int.fract u : ℝ) : ℂ) := by
      rw [setIntegral_indicator measurableSet_Ioi]
    _ = ∫ u : ℝ in Ioi 1,
        (u : ℂ) ^ (-s - 1) * ((Int.fract u : ℝ) : ℂ) := by
      rw [Ioi_inter_Ioi, max_eq_right zero_le_one]
    _ = ∫ u : ℝ in Ioi 1,
        ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [show -s - 1 = -(s + 1) by ring, mul_comm]

theorem norm_zetaFractionalMellin_le
    {s : ℂ} (hs : 0 < s.re) :
    ‖zetaFractionalMellin s‖ ≤ 1 / s.re := by
  rw [zetaFractionalMellin_eq_integral]
  have hmajorant : IntegrableOn
      (fun u : ℝ => u ^ (-(s.re + 1))) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hconvergent := mellinConvergent_zetaFractionalTail hs
  rw [MellinConvergent] at hconvergent
  have hrestricted :=
    hconvergent.mono_set (Ioi_subset_Ioi zero_le_one)
  have hintegrable : IntegrableOn
      (fun u : ℝ =>
        ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)))
      (Ioi 1) := by
    refine hrestricted.congr_fun ?_ measurableSet_Ioi
    intro u hu
    simp only [smul_eq_mul]
    rw [zetaFractionalTail, indicator_of_mem hu, mul_comm]
    congr 1
    ring_nf
  have hbound : ∀ᵐ (u : ℝ) ∂volume.restrict (Ioi 1),
      ‖((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))‖ ≤
        u ^ (-(s.re + 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hu)]
    simp only [neg_re, add_re, one_re, Complex.norm_real, Real.norm_eq_abs,
      Int.abs_fract]
    exact mul_le_of_le_one_left
      (Real.rpow_nonneg (zero_lt_one.trans hu).le _)
      (Int.fract_lt_one u).le
  calc
    ‖∫ u : ℝ in Ioi 1,
        ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))‖ ≤
        ∫ u : ℝ in Ioi 1,
          ‖((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ in Ioi 1, u ^ (-(s.re + 1)) :=
      setIntegral_mono_ae_restrict hintegrable.norm hmajorant hbound
    _ = 1 / s.re := by
      rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
      field_simp [hs.ne']
      ring

theorem unit_partialSums_isBigO :
    (fun n : ℕ => ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
  simpa [Nat.card_Icc] using
    (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop)

theorem riemannZeta_eq_pole_sub_mellin
    {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s / (s - 1) - s * zetaFractionalMellin s := by
  have hseries :
      riemannZeta s =
        s * ∫ u : ℝ in Ioi 1,
          (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, (1 : ℂ)) *
            (u : ℂ) ^ (-(s + 1)) := by
    have h := LSeries_eq_mul_integral_of_nonneg
      (fun _ : ℕ => (1 : ℝ)) (r := 1) zero_le_one hs
      unit_partialSums_isBigO (fun _ => zero_le_one)
    calc
      riemannZeta s = LSeries (1 : ℕ → ℂ) s :=
        (LSeries_one_eq_riemannZeta hs).symm
      _ = LSeries (fun _ : ℕ => ((1 : ℝ) : ℂ)) s := by
        apply LSeries_congr
        simp
      _ = s * ∫ u : ℝ in Ioi 1,
          (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, (1 : ℂ)) *
            (u : ℂ) ^ (-(s + 1)) := by simpa using h
  have hfloor :
      (∫ u : ℝ in Ioi 1,
          (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, (1 : ℂ)) *
            (u : ℂ) ^ (-(s + 1))) =
        ∫ u : ℝ in Ioi 1,
          ((u : ℂ) - ((Int.fract u : ℝ) : ℂ)) *
            (u : ℂ) ^ (-(s + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 ≤ u := (zero_lt_one.trans hu).le
    have hfloorReal : (⌊u⌋₊ : ℝ) = u - Int.fract u := by
      rw [natCast_floor_eq_intCast_floor hu0]
      linarith [Int.floor_add_fract u]
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
      Nat.add_sub_cancel, mul_one]
    rw [← Complex.ofReal_natCast, hfloorReal, Complex.ofReal_sub]
  rw [hfloor] at hseries
  have hpure : IntegrableOn
      (fun u : ℝ => (u : ℂ) ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simpa using hs) zero_lt_one
  have hfrac : IntegrableOn
      (fun u : ℝ => ((Int.fract u : ℝ) : ℂ) *
        (u : ℂ) ^ (-(s + 1))) (Ioi 1) := by
    have hconv := mellinConvergent_zetaFractionalTail (zero_lt_one.trans hs)
    rw [MellinConvergent] at hconv
    have hrestrict := hconv.mono_set (Ioi_subset_Ioi zero_le_one)
    refine hrestrict.congr_fun ?_ measurableSet_Ioi
    intro u hu
    simp only [smul_eq_mul]
    rw [zetaFractionalTail, indicator_of_mem hu, mul_comm]
    congr 1
    ring_nf
  have hpoint : ∀ u ∈ Ioi (1 : ℝ),
      ((u : ℂ) - ((Int.fract u : ℝ) : ℂ)) *
          (u : ℂ) ^ (-(s + 1)) =
        (u : ℂ) ^ (-s) -
          ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)) := by
    intro u hu
    rw [sub_mul]
    congr 2
    have hu0 : (u : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hu).ne'
    calc
      (u : ℂ) * (u : ℂ) ^ (-(s + 1)) =
          (u : ℂ) ^ 1 * (u : ℂ) ^ (-(s + 1)) := by rw [cpow_one]
      _ = (u : ℂ) ^ (1 + -(s + 1)) := (cpow_add _ _ hu0).symm
      _ = (u : ℂ) ^ (-s) := by congr 1; ring
  have hintegral :
      (∫ u : ℝ in Ioi 1,
          ((u : ℂ) - ((Int.fract u : ℝ) : ℂ)) *
            (u : ℂ) ^ (-(s + 1))) =
        (∫ u : ℝ in Ioi 1, (u : ℂ) ^ (-s)) -
          ∫ u : ℝ in Ioi 1,
            ((Int.fract u : ℝ) : ℂ) *
              (u : ℂ) ^ (-(s + 1)) := by
    rw [← integral_sub hpure hfrac]
    exact setIntegral_congr_fun measurableSet_Ioi hpoint
  rw [hintegral,
    integral_Ioi_cpow_of_lt (by simpa using hs) zero_lt_one,
    Complex.ofReal_one, one_cpow, ← zetaFractionalMellin_eq_integral] at hseries
  have hpole : -1 / (-s + 1) = 1 / (s - 1) := by
    rw [show -s + 1 = -(s - 1) by ring, div_neg]
    ring
  calc
    riemannZeta s = s * (-1 / (-s + 1) - zetaFractionalMellin s) := hseries
    _ = s / (s - 1) - s * zetaFractionalMellin s := by
      rw [hpole]
      ring

end RiemannZetaAbel

theorem riemannZeta₁_eq_abelIntegral
    (s : ℂ) (hs : 0 < s.re) :
    riemannZeta₁ s =
      s - s * (s - 1) *
        ∫ u in Set.Ioi (1 : ℝ),
          (((Int.fract u : ℝ) : ℂ) *
            (u : ℂ) ^ (-(s + 1))) := by
  let U : Set ℂ := {z | 0 < z.re}
  let rhs : ℂ → ℂ := fun z =>
    z - z * (z - 1) * zetaFractionalMellin z
  have hUopen : IsOpen U := isOpen_lt continuous_const continuous_re
  have hleft : AnalyticOnNhd ℂ riemannZeta₁ U :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hUopen
  have hright : AnalyticOnNhd ℂ rhs U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUopen
    exact (differentiableAt_id.sub
      ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
        (differentiableAt_zetaFractionalMellin hz))).differentiableWithinAt
  have heq : Set.EqOn riemannZeta₁ rhs U := by
    refine hleft.eqOn_of_preconnected_of_eventuallyEq hright
      (convex_halfSpace_re_gt 0).isPreconnected
      (show (2 : ℂ) ∈ U by simp [U]) ?_
    refine eventually_of_mem
      ((isOpen_lt (continuous_const (y := (1 : ℝ))) continuous_re).mem_nhds
        (show 1 < (2 : ℂ).re by norm_num)) ?_
    intro z hz
    have hz1 : z ≠ 1 := by
      intro h
      subst z
      norm_num at hz
    have hfactor : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz1]
      field_simp
    rw [hfactor, riemannZeta_eq_pole_sub_mellin hz]
    dsimp [rhs]
    field_simp
  rw [heq hs]
  dsimp [rhs]
  rw [zetaFractionalMellin_eq_integral]

theorem norm_riemannZeta₁_le_abel
    (s : ℂ) (hs : 0 < s.re) :
    ‖riemannZeta₁ s‖ ≤
      ‖s‖ + ‖s‖ * ‖s - 1‖ / s.re := by
  rw [riemannZeta₁_eq_abelIntegral s hs,
    ← zetaFractionalMellin_eq_integral]
  calc
    ‖s - s * (s - 1) * zetaFractionalMellin s‖ ≤
        ‖s‖ + ‖s * (s - 1) * zetaFractionalMellin s‖ := norm_sub_le _ _
    _ = ‖s‖ + ‖s‖ * ‖s - 1‖ * ‖zetaFractionalMellin s‖ := by
      rw [norm_mul, norm_mul]
    _ ≤ ‖s‖ + ‖s‖ * ‖s - 1‖ * (1 / s.re) := by
      gcongr
      exact norm_zetaFractionalMellin_le hs
    _ = ‖s‖ + ‖s‖ * ‖s - 1‖ / s.re := by ring

end

section
open Complex Set

section RiemannZetaRadiusFour
theorem even_one_mod_one :
    (1 : DirichletCharacter ℂ 1).Even := by
  rw [DirichletCharacter.Even]
  exact map_one _

theorem radiusFourSphere_geometry
    (t : ℝ) (z : ℂ)
    (hz : z ∈ sphere ((2 : ℂ) + t * I) 4) :
    -(2 : ℝ) ≤ z.re ∧ z.re ≤ 6 ∧
      |z.im| + 2 ≤ 3 * (|t| + 2) ∧
        ‖z‖ ≤ 3 * (|t| + 2) := by
  have hdist : ‖z - ((2 : ℂ) + t * I)‖ = 4 := by
    simpa [mem_sphere, Complex.dist_eq] using hz
  have hre : |z.re - 2| ≤ 4 := by
    simpa using (Complex.abs_re_le_norm (z - ((2 : ℂ) + t * I))).trans hdist.le
  have him : |z.im - t| ≤ 4 := by
    simpa using (Complex.abs_im_le_norm (z - ((2 : ℂ) + t * I))).trans hdist.le
  have hi := (abs_add_le (z.im - t) t).trans (add_le_add him (le_refl |t|))
  rw [sub_add_cancel] at hi
  have hn := norm_le_of_mem_closedBall (sphere_subset_closedBall hz)
  have hc : ‖(2 : ℂ) + t * I‖ ≤ 2 + |t| := by
    simpa [Real.norm_eq_abs] using norm_add_le (2 : ℂ) ((t : ℂ) * I)
  obtain ⟨hrelo, hrehi⟩ := abs_le.mp hre
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    linarith only [hrelo, hrehi, hi, hn, hc, abs_nonneg t]

theorem exists_pos_norm_riemannZeta₁_closedBall_one_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖riemannZeta₁ z‖ ≤ C := by
  have hball : IsCompact (closedBall (0 : ℂ) 1) :=
    isCompact_closedBall (0 : ℂ) 1
  obtain ⟨C, hC⟩ := hball.exists_bound_of_continuousOn
    differentiable_riemannZeta₁.continuous.continuousOn
  refine ⟨max C 0 + 1, by linarith [le_max_right C 0], ?_⟩
  intro z hz
  exact (hC z hz).trans (by linarith [le_max_left C 0])

theorem natCast_le_two_pow (n : ℕ) : (n : ℝ) ≤ 2 ^ n := by
  exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

end RiemannZetaRadiusFour

theorem riemannZeta₁_eq_reflection_of_re_le
    (s : ℂ) (hs0 : s ≠ 0) (hs : s.re ≤ (1 / 2 : ℝ)) :
    riemannZeta₁ s =
      (1 - s) / s * riemannZeta₁ (1 - s) *
        (DirichletCharacter.gammaFactor
            (1 : DirichletCharacter ℂ 1) (1 - s) /
          DirichletCharacter.gammaFactor
            (1 : DirichletCharacter ℂ 1) s) := by
  have hs1 : s ≠ 1 := by
    intro h
    subst s
    norm_num at hs
  have hreflect0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hGammaReflect : Gammaℝ (1 - s) ≠ 0 :=
    Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hGammaR :
      riemannZeta₁ s =
        (1 - s) / s * riemannZeta₁ (1 - s) *
          (Gammaℝ (1 - s) / Gammaℝ s) := by
    by_cases hGamma : Gammaℝ s = 0
    · obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hGamma
      have hn0 : n ≠ 0 := by
        intro hn0
        subst n
        exact hs0 (by simpa using hn)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      have hzeta : riemannZeta (-(2 * ((k + 1 : ℕ) : ℂ))) = 0 := by
        simpa [Nat.cast_add, Nat.cast_one] using
          riemannZeta_neg_two_mul_nat_add_one k
      have harg1 : -(2 * ((k + 1 : ℕ) : ℂ)) ≠ 1 := by
        intro h
        have hreal := congrArg Complex.re h
        norm_num at hreal
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith
      have hsub : -(2 * ((k + 1 : ℕ) : ℂ)) - 1 ≠ 0 :=
        sub_ne_zero.mpr harg1
      have hfactor := riemannZeta_eq_inv_sub_mul harg1
      rw [hzeta] at hfactor
      have hinv : (-(2 * ((k + 1 : ℕ) : ℂ)) - 1)⁻¹ ≠ 0 :=
        inv_ne_zero hsub
      have hzeta1 : riemannZeta₁ (-(2 * ((k + 1 : ℕ) : ℂ))) = 0 :=
        (mul_eq_zero.mp hfactor.symm).resolve_left hinv
      have hden : Gammaℝ (-(2 * ((k + 1 : ℕ) : ℂ))) = 0 := by
        simpa [hn] using hGamma
      rw [hn, hzeta1, hden]
      simp
    · have hreflected :
          completedRiemannZeta (1 - s) =
            riemannZeta (1 - s) * Gammaℝ (1 - s) := by
        symm
        exact (eq_div_iff hGammaReflect).mp
          (riemannZeta_def_of_ne_zero hreflect0)
      have hzeta :
          riemannZeta s =
            riemannZeta (1 - s) * Gammaℝ (1 - s) / Gammaℝ s := by
        rw [riemannZeta_def_of_ne_zero hs0,
          ← completedRiemannZeta_one_sub s, hreflected]
      have hreg : riemannZeta₁ s = (s - 1) * riemannZeta s := by
        rw [riemannZeta_eq_inv_sub_mul hs1]
        field_simp
      have hreflect1 : 1 - s ≠ 1 := by
        intro h
        apply hs0
        linear_combination -h
      have hregReflect :
          riemannZeta₁ (1 - s) =
            ((1 - s) - 1) * riemannZeta (1 - s) := by
        rw [riemannZeta_eq_inv_sub_mul hreflect1]
        field_simp
      rw [hreg, hzeta, hregReflect]
      field_simp [hs0, hGamma]
      ring
  rw [even_one_mod_one.gammaFactor_def, even_one_mod_one.gammaFactor_def]
  exact hGammaR

theorem exists_nat_norm_riemannZeta₁_radiusFourSphere_le :
    ∃ E : ℕ, 1 ≤ E ∧
      ∀ (t : ℝ) (z : ℂ),
        z ∈ sphere ((2 : ℂ) + t * I) 4 →
          ‖riemannZeta₁ z‖ ≤ (|t| + 2) ^ E := by
  obtain ⟨Ccompact, hCcompact, hcompact⟩ :=
    exists_pos_norm_riemannZeta₁_closedBall_one_le
  obtain ⟨Cgamma, hCgamma, hgamma⟩ :=
    exists_norm_gammaFactor_ratio_fixedStrip_le
  let K : ℝ := max Ccompact (4 * Cgamma * 3 ^ 11)
  obtain ⟨n : ℕ, hn⟩ := exists_nat_ge K
  refine ⟨n + 19, by omega, ?_⟩
  intro t z hz
  obtain ⟨hzlo, hzhi, hzheight, hznorm⟩ :=
    radiusFourSphere_geometry t z hz
  let T : ℝ := |t| + 2
  have hT2 : (2 : ℝ) ≤ T := by dsimp [T]; linarith [abs_nonneg t]
  have hT1 : (1 : ℝ) ≤ T := one_le_two.trans hT2
  have hT0 : (0 : ℝ) ≤ T := zero_le_one.trans hT1
  have hzsub : ‖z - 1‖ ≤ 4 * T := by
    calc
      ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 3 * T + 1 := add_le_add (by simpa [T] using hznorm) (by norm_num)
      _ ≤ 4 * T := by linarith
  have hKpow : K ≤ T ^ n := by
    calc
      K ≤ (n : ℝ) := hn
      _ ≤ 2 ^ n := natCast_le_two_pow n
      _ ≤ T ^ n := pow_le_pow_left₀ (by norm_num) hT2 n
  by_cases hright : (1 / 2 : ℝ) ≤ z.re
  · have habel := norm_riemannZeta₁_le_abel z (by linarith)
    have hrightBound : ‖riemannZeta₁ z‖ ≤ T ^ 7 := by
      calc
        ‖riemannZeta₁ z‖ ≤ ‖z‖ + ‖z‖ * ‖z - 1‖ / z.re := habel
        _ ≤ 3 * T + (3 * T) * (4 * T) / (1 / 2 : ℝ) := by
          gcongr
        _ = 3 * T + 24 * T ^ 2 := by ring
        _ ≤ T ^ 7 := by
          have hT5 : (32 : ℝ) ≤ T ^ 5 := by
            have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT2 5
            norm_num at h
            exact h
          have hT7 : 32 * T ^ 2 ≤ T ^ 7 := by
            calc
              32 * T ^ 2 ≤ T ^ 5 * T ^ 2 :=
                mul_le_mul_of_nonneg_right hT5 (sq_nonneg T)
              _ = T ^ 7 := by ring
          nlinarith [sq_nonneg T]
    exact hrightBound.trans (pow_le_pow_right₀ hT1 (by omega))
  · have hzleft : z.re ≤ (1 / 2 : ℝ) := le_of_not_ge hright
    by_cases hzsmall : ‖z‖ ≤ 1
    · have hzball : z ∈ closedBall (0 : ℂ) 1 := by
        simpa [mem_closedBall, dist_zero_right] using hzsmall
      have hC : Ccompact ≤ K := le_max_left _ _
      calc
        ‖riemannZeta₁ z‖ ≤ Ccompact := hcompact z hzball
        _ ≤ K := hC
        _ ≤ T ^ n := hKpow
        _ ≤ T ^ (n + 19) := pow_le_pow_right₀ hT1 (by omega)
    · have hz0 : z ≠ 0 := by
        intro h
        subst z
        simp at hzsmall
      have hreflect := riemannZeta₁_eq_reflection_of_re_le z hz0 hzleft
      have hreflectRe : (1 / 2 : ℝ) ≤ (1 - z).re := by simp; linarith
      have hreflectNorm : ‖1 - z‖ ≤ 4 * T := by
        calc
          ‖1 - z‖ = ‖z - 1‖ := by
            rw [show 1 - z = -(z - 1) by ring, norm_neg]
          _ ≤ 4 * T := hzsub
      have hreflectSub : ‖(1 - z) - 1‖ ≤ 3 * T := by
        simpa only [sub_sub_cancel_left, norm_neg] using
          (show ‖z‖ ≤ 3 * T by simpa [T] using hznorm)
      have hreflectAbel := norm_riemannZeta₁_le_abel (1 - z) (by linarith)
      have hreflectBound : ‖riemannZeta₁ (1 - z)‖ ≤ T ^ 7 := by
        calc
          ‖riemannZeta₁ (1 - z)‖ ≤
              ‖1 - z‖ + ‖1 - z‖ * ‖(1 - z) - 1‖ / (1 - z).re :=
            hreflectAbel
          _ ≤ 4 * T + (4 * T) * (3 * T) / (1 / 2 : ℝ) := by
            gcongr
          _ = 4 * T + 24 * T ^ 2 := by ring
          _ ≤ T ^ 7 := by
            have hT5 : (32 : ℝ) ≤ T ^ 5 := by
              have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT2 5
              norm_num at h
              exact h
            have hT7 : 32 * T ^ 2 ≤ T ^ 7 := by
              calc
                32 * T ^ 2 ≤ T ^ 5 * T ^ 2 :=
                  mul_le_mul_of_nonneg_right hT5 (sq_nonneg T)
                _ = T ^ 7 := by ring
            nlinarith [sq_nonneg T]
      have hratio : ‖(1 - z) / z‖ ≤ 4 * T := by
        rw [norm_div]
        have hzOne : (1 : ℝ) ≤ ‖z‖ := le_of_not_ge hzsmall
        exact (div_le_iff₀ (norm_pos_iff.mpr hz0)).2 (by
          calc
            ‖1 - z‖ ≤ 4 * T := hreflectNorm
            _ ≤ 4 * T * ‖z‖ := by
              exact le_mul_of_one_le_right (by positivity) hzOne)
      have hgamma' := hgamma 1 (1 : DirichletCharacter ℂ 1) z
        (by linarith) hzleft
      have hgammaBound :
          ‖DirichletCharacter.gammaFactor
                (1 : DirichletCharacter ℂ 1)⁻¹ (1 - z) /
              DirichletCharacter.gammaFactor
                (1 : DirichletCharacter ℂ 1) z‖ ≤
            Cgamma * (3 * T) ^ 11 := by
        exact hgamma'.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by simpa [T] using hzheight) 11)
          hCgamma.le)
      have hinvOne : (1 : DirichletCharacter ℂ 1)⁻¹ = 1 := inv_one
      rw [hinvOne] at hgammaBound
      rw [hreflect, norm_mul, norm_mul]
      calc
        ‖(1 - z) / z‖ * ‖riemannZeta₁ (1 - z)‖ *
              ‖DirichletCharacter.gammaFactor
                  (1 : DirichletCharacter ℂ 1) (1 - z) /
                DirichletCharacter.gammaFactor
                  (1 : DirichletCharacter ℂ 1) z‖ ≤
            (4 * T) * T ^ 7 * (Cgamma * (3 * T) ^ 11) := by
          gcongr
        _ = (4 * Cgamma * 3 ^ 11) * T ^ 19 := by ring
        _ ≤ K * T ^ 19 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hT0 19)
        _ ≤ T ^ n * T ^ 19 :=
          mul_le_mul_of_nonneg_right hKpow (pow_nonneg hT0 19)
        _ = T ^ (n + 19) := by rw [pow_add]

theorem exists_nat_norm_riemannZeta₁_radiusFourSphere_le_exp_mul_center :
    ∃ A : ℕ, 1 ≤ A ∧
      ∀ (t : ℝ) (z : ℂ),
        z ∈ sphere ((2 : ℂ) + t * I) 4 →
          ‖riemannZeta₁ z‖ ≤
            Real.exp ((A : ℝ) * Real.log (|t| + 2)) *
              ‖riemannZeta₁ ((2 : ℂ) + t * I)‖ := by
  obtain ⟨E, hE, habsolute⟩ :=
    exists_nat_norm_riemannZeta₁_radiusFourSphere_le
  refine ⟨E + 2, by omega, ?_⟩
  intro t z hz
  let c : ℂ := (2 : ℂ) + t * I
  let T : ℝ := |t| + 2
  have hT2 : (2 : ℝ) ≤ T := by dsimp [T]; linarith [abs_nonneg t]
  have hTpos : 0 < T := zero_lt_two.trans_le hT2
  have hc1 : c ≠ 1 := by intro h; have := congrArg Complex.re h; simp [c] at this
  have hzeta : riemannZeta c ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simp [c])
  have hcenter : riemannZeta₁ c = (c - 1) * riemannZeta c := by
    rw [riemannZeta_eq_inv_sub_mul hc1]
    field_simp
  have hcsubNorm : (1 : ℝ) ≤ ‖c - 1‖ := by
    rw [show c - 1 = (1 : ℂ) + t * I by dsimp [c]; ring]
    have hre := Complex.abs_re_le_norm ((1 : ℂ) + t * I)
    simpa using hre
  have hcsubInv : ‖(c - 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hc1)) |>.2 hcsubNorm
  have hzetaInv : ‖(riemannZeta c)⁻¹‖ ≤ 3 := by
    have h := norm_inv_LFunction_two_add_mul_I_le_three
      (1 : DirichletCharacter ℂ 1) t
    simpa [DirichletCharacter.LFunction_modOne_eq, c] using h
  have hcenterInv : ‖(riemannZeta₁ c)⁻¹‖ ≤ 3 := by
    rw [hcenter, mul_inv_rev, norm_mul]
    nlinarith [mul_le_mul hcsubInv hzetaInv (norm_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 1)]
  have hcenterNe : riemannZeta₁ c ≠ 0 := by
    rw [hcenter]
    exact mul_ne_zero (sub_ne_zero.mpr hc1) hzeta
  have honeCenter : (1 : ℝ) ≤ 3 * ‖riemannZeta₁ c‖ := by
    calc
      (1 : ℝ) = ‖(riemannZeta₁ c)⁻¹ * riemannZeta₁ c‖ := by
        rw [inv_mul_cancel₀ hcenterNe, norm_one]
      _ = ‖(riemannZeta₁ c)⁻¹‖ * ‖riemannZeta₁ c‖ := norm_mul _ _
      _ ≤ 3 * ‖riemannZeta₁ c‖ :=
        mul_le_mul_of_nonneg_right hcenterInv (norm_nonneg _)
  have hTcenter : (1 : ℝ) ≤ T ^ 2 * ‖riemannZeta₁ c‖ := by
    exact honeCenter.trans (mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg T]) (norm_nonneg _))
  have habs : ‖riemannZeta₁ z‖ ≤ T ^ E := by
    simpa [T, c] using habsolute t z (by simpa [c] using hz)
  have hexp : Real.exp (((E + 2 : ℕ) : ℝ) * Real.log T) = T ^ (E + 2) := by
    rw [Real.exp_nat_mul, Real.exp_log hTpos]
  calc
    ‖riemannZeta₁ z‖ ≤ T ^ E := habs
    _ = T ^ E * 1 := by ring
    _ ≤ T ^ E * (T ^ 2 * ‖riemannZeta₁ c‖) :=
      mul_le_mul_of_nonneg_left hTcenter (pow_nonneg hTpos.le E)
    _ = T ^ (E + 2) * ‖riemannZeta₁ c‖ := by rw [pow_add]; ring
    _ = Real.exp (((E + 2 : ℕ) : ℝ) * Real.log T) *
        ‖riemannZeta₁ c‖ := by rw [hexp]
    _ = Real.exp (((E + 2 : ℕ) : ℝ) * Real.log (|t| + 2)) *
        ‖riemannZeta₁ ((2 : ℂ) + t * I)‖ := rfl

theorem exists_nat_finsum_divisor_LFunction_radiusSix_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q], 1 < q →
        ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ t : ℝ,
            ((∑ᶠ rho : ℂ,
                MeromorphicOn.divisor
                  (DirichletCharacter.LFunction chi)
                  (closedBall ((2 : ℂ) + t * I) 6) rho : ℤ) : ℝ) ≤
              2 * (A : ℝ) *
                Real.log ((q : ℝ) * (|t| + 2)) := by
  obtain ⟨A, hA, hgrowth⟩ :=
    exists_nat_norm_LFunction_radiusTwelveSphere_le_exp_mul_center
  refine ⟨A, hA, ?_⟩
  intro q _ hq chi hchi t
  let c : ℂ := (2 : ℂ) + t * I
  let B : ℝ := (q : ℝ) * (|t| + 2)
  let K : ℝ := (A : ℝ) * Real.log B
  let M : ℝ :=
    Real.exp K * ‖DirichletCharacter.LFunction chi c‖
  have hq2 : (2 : ℝ) ≤ q := by
    exact_mod_cast hq
  have hT2 : (2 : ℝ) ≤ |t| + 2 := by
    linarith [abs_nonneg t]
  have hB4 : (4 : ℝ) ≤ B := by
    dsimp [B]
    nlinarith
  have hBpos : 0 < B := zero_lt_four.trans_le hB4
  have hB1 : 1 ≤ B := by linarith
  have hc : DirichletCharacter.LFunction chi c ≠ 0 := by
    have hc_re : 1 < c.re := by simp [c]
    rw [DirichletCharacter.LFunction_eq_LSeries chi hc_re]
    exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re chi hc_re
  have hinv : ‖(DirichletCharacter.LFunction chi c)⁻¹‖ ≤ 3 := by
    simpa [c] using norm_inv_LFunction_two_add_mul_I_le_three chi t
  have hone_center :
      (1 : ℝ) ≤ 3 * ‖DirichletCharacter.LFunction chi c‖ := by
    calc
      (1 : ℝ) = ‖(DirichletCharacter.LFunction chi c)⁻¹ *
          DirichletCharacter.LFunction chi c‖ := by
        rw [inv_mul_cancel₀ hc, norm_one]
      _ = ‖(DirichletCharacter.LFunction chi c)⁻¹‖ *
          ‖DirichletCharacter.LFunction chi c‖ := norm_mul _ _
      _ ≤ 3 * ‖DirichletCharacter.LFunction chi c‖ :=
        mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
  have hBexp : B ≤ Real.exp K := by
    have hexp : Real.exp K = B ^ A := by
      dsimp [K]
      rw [Real.exp_nat_mul, Real.exp_log hBpos]
    rw [hexp]
    calc
      B = B ^ 1 := by ring
      _ ≤ B ^ A := pow_le_pow_right₀ hB1 (by omega)
  have hM : 1 ≤ M := by
    calc
      (1 : ℝ) ≤ 3 * ‖DirichletCharacter.LFunction chi c‖ :=
        hone_center
      _ ≤ B * ‖DirichletCharacter.LFunction chi c‖ := by
        gcongr
        linarith
      _ ≤ Real.exp K * ‖DirichletCharacter.LFunction chi c‖ :=
        mul_le_mul_of_nonneg_right hBexp (norm_nonneg _)
      _ = M := rfl
  have hf : AnalyticOnNhd ℂ
      (DirichletCharacter.LFunction chi) (closedBall c |(12 : ℝ)|) :=
    fun z _ =>
      (DirichletCharacter.differentiable_LFunction
        (character_ne_one_of_isPrimitive hq chi hchi)).analyticAt z
  have hbound : ∀ z ∈ sphere c |(12 : ℝ)|,
      ‖DirichletCharacter.LFunction chi z‖ ≤ M := by
    intro z hz
    simpa [M, K, B, c] using
      hgrowth q hq chi hchi t z (by simpa using hz)
  have hjensen := hf.sum_divisor_le
    (r := (6 : ℝ)) (R := (12 : ℝ)) (M := M)
    (by norm_num) (by norm_num) hM hc hbound
  rw [show |(6 : ℝ)| = 6 by norm_num] at hjensen
  norm_num at hjensen
  have hratio :
      M / ‖DirichletCharacter.LFunction chi c‖ = Real.exp K := by
    dsimp [M]
    exact mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hc)
  have hKnonneg : 0 ≤ K :=
    mul_nonneg (Nat.cast_nonneg A) (Real.log_nonneg hB1)
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hquot : K / Real.log 2 ≤ 2 * K := by
    apply (div_le_iff₀ (lt_trans (by norm_num) hlog2)).2
    nlinarith
  calc
    ((∑ᶠ rho : ℂ,
        MeromorphicOn.divisor
          (DirichletCharacter.LFunction chi)
          (closedBall ((2 : ℂ) + t * I) 6) rho : ℤ) : ℝ) ≤
        Real.log (M / ‖DirichletCharacter.LFunction chi c‖) /
          Real.log 2 := by
            simpa [c] using hjensen
    _ = K / Real.log 2 := by rw [hratio, Real.log_exp]
    _ ≤ 2 * K := hquot
    _ = 2 * (A : ℝ) *
        Real.log ((q : ℝ) * (|t| + 2)) := by
      simp [K, B]
      ring

theorem exists_nat_finsum_divisor_riemannZeta₁_radiusThree_le :
    ∃ A : ℕ, 1 ≤ A ∧
      ∀ t : ℝ,
        ((∑ᶠ rho : ℂ,
            MeromorphicOn.divisor riemannZeta₁
              (closedBall ((2 : ℂ) + t * I) 3) rho : ℤ) : ℝ) ≤
          12 * (A : ℝ) * Real.log (|t| + 2) := by
  obtain ⟨A, hA, hgrowth⟩ :=
    exists_nat_norm_riemannZeta₁_radiusFourSphere_le_exp_mul_center
  refine ⟨A, hA, ?_⟩
  intro t
  let c : ℂ := (2 : ℂ) + t * I
  let T : ℝ := |t| + 2
  let K : ℝ := (A : ℝ) * Real.log T
  let M : ℝ := 3 * Real.exp K * ‖riemannZeta₁ c‖
  have hT2 : (2 : ℝ) ≤ T := by
    dsimp [T]
    linarith [abs_nonneg t]
  have hT1 : 1 ≤ T := by linarith
  have hc1 : c ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp [c] at hre
  have hzeta : riemannZeta c ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simp [c])
  have hcenter : riemannZeta₁ c = (c - 1) * riemannZeta c := by
    rw [riemannZeta_eq_inv_sub_mul hc1]
    field_simp
  have hcsubNorm : (1 : ℝ) ≤ ‖c - 1‖ := by
    rw [show c - 1 = (1 : ℂ) + t * I by dsimp [c]; ring]
    have hre := Complex.abs_re_le_norm ((1 : ℂ) + t * I)
    simpa using hre
  have hcsubInv : ‖(c - 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hc1)) |>.2
      hcsubNorm
  have hzetaInv : ‖(riemannZeta c)⁻¹‖ ≤ 3 := by
    have h := norm_inv_LFunction_two_add_mul_I_le_three
      (1 : DirichletCharacter ℂ 1) t
    simpa [DirichletCharacter.LFunction_modOne_eq, c] using h
  have hcenterInv : ‖(riemannZeta₁ c)⁻¹‖ ≤ 3 := by
    rw [hcenter, mul_inv_rev, norm_mul]
    nlinarith [mul_le_mul hcsubInv hzetaInv (norm_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 1)]
  have hc : riemannZeta₁ c ≠ 0 := by
    rw [hcenter]
    exact mul_ne_zero (sub_ne_zero.mpr hc1) hzeta
  have honeCenter : (1 : ℝ) ≤ 3 * ‖riemannZeta₁ c‖ := by
    calc
      (1 : ℝ) = ‖(riemannZeta₁ c)⁻¹ * riemannZeta₁ c‖ := by
        rw [inv_mul_cancel₀ hc, norm_one]
      _ = ‖(riemannZeta₁ c)⁻¹‖ * ‖riemannZeta₁ c‖ := norm_mul _ _
      _ ≤ 3 * ‖riemannZeta₁ c‖ :=
        mul_le_mul_of_nonneg_right hcenterInv (norm_nonneg _)
  have hKnonneg : 0 ≤ K :=
    mul_nonneg (Nat.cast_nonneg A) (Real.log_nonneg hT1)
  have hexp1 : 1 ≤ Real.exp K := by
    simpa using Real.exp_monotone hKnonneg
  have hthree : (3 : ℝ) ≤ 3 * Real.exp K := by nlinarith
  have hM : 1 ≤ M := by
    calc
      (1 : ℝ) ≤ 3 * ‖riemannZeta₁ c‖ := honeCenter
      _ ≤ (3 * Real.exp K) * ‖riemannZeta₁ c‖ :=
        mul_le_mul_of_nonneg_right hthree (norm_nonneg _)
      _ = M := by ring
  have hf : AnalyticOnNhd ℂ riemannZeta₁
      (closedBall c |(4 : ℝ)|) :=
    fun z _ => differentiable_riemannZeta₁.analyticAt z
  have hbound : ∀ z ∈ sphere c |(4 : ℝ)|,
      ‖riemannZeta₁ z‖ ≤ M := by
    intro z hz
    calc
      ‖riemannZeta₁ z‖ ≤ Real.exp K * ‖riemannZeta₁ c‖ := by
        simpa [K, T, c] using hgrowth t z (by simpa using hz)
      _ ≤ (3 * Real.exp K) * ‖riemannZeta₁ c‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        nlinarith [Real.exp_pos K]
      _ = M := by ring
  have hjensen := hf.sum_divisor_le
    (r := (3 : ℝ)) (R := (4 : ℝ)) (M := M)
    (by norm_num) (by norm_num) hM hc hbound
  rw [show |(3 : ℝ)| = 3 by norm_num] at hjensen
  norm_num at hjensen
  have hratio : M / ‖riemannZeta₁ c‖ = 3 * Real.exp K := by
    dsimp [M]
    exact mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hc)
  have hlogRatio :
      Real.log (M / ‖riemannZeta₁ c‖) = Real.log 3 + K := by
    rw [hratio, Real.log_mul (by norm_num : (3 : ℝ) ≠ 0)
      (Real.exp_ne_zero K), Real.log_exp]
  have hlog43 : (1 / 4 : ℝ) < Real.log ((4 : ℝ) / 3) := by
    rw [Real.log_div (by norm_num : (4 : ℝ) ≠ 0)
      (by norm_num : (3 : ℝ) ≠ 0), Real.log_four_eq]
    nlinarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
  have hquot :
      (Real.log 3 + K) / Real.log ((4 : ℝ) / 3) ≤
        4 * (Real.log 3 + K) := by
    have hsum0 : 0 ≤ Real.log 3 + K :=
      (add_nonneg) (Real.log_nonneg (by norm_num)) hKnonneg
    apply (div_le_iff₀ (lt_trans (by norm_num) hlog43)).2
    nlinarith
  have hlog3 : Real.log 3 ≤ 2 * K := by
    have hlogT : Real.log 2 ≤ Real.log T :=
      Real.log_le_log (by norm_num) hT2
    have hlog2K : Real.log 2 ≤ K := by
      calc
        Real.log 2 ≤ Real.log T := hlogT
        _ ≤ (A : ℝ) * Real.log T := by
          have hlogT0 := Real.log_nonneg hT1
          have hAreal : (1 : ℝ) ≤ A := by exact_mod_cast hA
          nlinarith
        _ = K := rfl
    nlinarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
  calc
    ((∑ᶠ rho : ℂ,
        MeromorphicOn.divisor riemannZeta₁
          (closedBall ((2 : ℂ) + t * I) 3) rho : ℤ) : ℝ) ≤
        Real.log (M / ‖riemannZeta₁ c‖) /
          Real.log ((4 : ℝ) / 3) := by
            simpa [c] using hjensen
    _ = (Real.log 3 + K) / Real.log ((4 : ℝ) / 3) := by
      rw [hlogRatio]
    _ ≤ 4 * (Real.log 3 + K) := hquot
    _ ≤ 12 * K := by nlinarith
    _ = 12 * (A : ℝ) * Real.log (|t| + 2) := by
      simp [K, T]
      ring

theorem one_le_riemannZetaHorizontalLogScale
    {T : ℝ} (hT : 2 ≤ T) :
    (1 : ℝ) ≤ Real.log (T + 2) := by
  have hscale : (4 : ℝ) ≤ T + 2 := by linarith
  have hlogFour : (1 : ℝ) < Real.log 4 := by
    rw [Real.log_four_eq]
    nlinarith [Real.log_two_gt_d9]
  exact hlogFour.le.trans (Real.log_le_log (by norm_num) hscale)

end

section DivisorSupportCardinality
theorem cast_ncard_support_le_finsum
    {α : Type*} (f : α → ℤ) (hf : (Function.support f).Finite)
    (hone : ∀ x ∈ Function.support f, 1 ≤ f x) :
    ((Function.support f).ncard : ℝ) ≤
      ((∑ᶠ x : α, f x : ℤ) : ℝ) := by
  rw [Set.ncard_eq_toFinset_card _ hf, finsum_eq_sum f hf]
  have hb := Finset.card_nsmul_le_sum hf.toFinset f (1 : ℤ)
    (fun x hx => hone x (hf.mem_toFinset.mp hx))
  simpa only [nsmul_eq_mul, mul_one, Int.cast_natCast] using
    (Int.cast_le (R := ℝ)).mpr hb

end DivisorSupportCardinality

theorem cast_ncard_support_divisor_le_finsum
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : 𝕜 → E} {K : Set 𝕜}
    (hf : AnalyticOnNhd 𝕜 f K) (hK : IsCompact K) :
    ((MeromorphicOn.divisor f K).support.ncard : ℝ) ≤
      ((∑ᶠ z : 𝕜, MeromorphicOn.divisor f K z : ℤ) : ℝ) := by
  refine cast_ncard_support_le_finsum _
    (hf.meromorphicOn.divisor_support_finite_of_subset hK Set.Subset.rfl) ?_
  intro z hz
  have hnonneg : 0 ≤ MeromorphicOn.divisor f K z :=
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf z
  have hne : MeromorphicOn.divisor f K z ≠ 0 := Function.mem_support.mp hz
  omega

section
open Complex Set

theorem exists_nat_ncard_support_divisor_LFunction_radiusSix_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q], 1 < q →
        ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ t : ℝ,
            ((MeromorphicOn.divisor
                (DirichletCharacter.LFunction chi)
                (closedBall ((2 : ℂ) + t * I) 6)).support.ncard : ℝ) ≤
              2 * (A : ℝ) *
                Real.log ((q : ℝ) * (|t| + 2)) := by
  obtain ⟨A, hA, hmass⟩ :=
    exists_nat_finsum_divisor_LFunction_radiusSix_le
  refine ⟨A, hA, ?_⟩
  intro q _ hq chi hchi t
  let U : Set ℂ := closedBall ((2 : ℂ) + t * I) 6
  have hchiOne : chi ≠ 1 := character_ne_one_of_isPrimitive hq chi hchi
  have hanalytic : AnalyticOnNhd ℂ
      (DirichletCharacter.LFunction chi) U :=
    fun z _ =>
      (DirichletCharacter.differentiable_LFunction hchiOne).analyticAt z
  calc
    ((MeromorphicOn.divisor
        (DirichletCharacter.LFunction chi)
        (closedBall ((2 : ℂ) + t * I) 6)).support.ncard : ℝ) ≤
      ((∑ᶠ rho : ℂ,
        MeromorphicOn.divisor (DirichletCharacter.LFunction chi) U rho : ℤ) : ℝ) := by
      simpa [U] using cast_ncard_support_divisor_le_finsum hanalytic
        (isCompact_closedBall ((2 : ℂ) + t * I) 6)
    _ ≤ 2 * (A : ℝ) * Real.log ((q : ℝ) * (|t| + 2)) := by
      simpa [U] using hmass q hq chi hchi t

theorem exists_nat_ncard_support_divisor_riemannZeta₁_radiusThree_le :
    ∃ A : ℕ, 1 ≤ A ∧
      ∀ t : ℝ,
        ((MeromorphicOn.divisor riemannZeta₁
            (closedBall ((2 : ℂ) + t * I) 3)).support.ncard : ℝ) ≤
          12 * (A : ℝ) * Real.log (|t| + 2) := by
  obtain ⟨A, hA, hmass⟩ :=
    exists_nat_finsum_divisor_riemannZeta₁_radiusThree_le
  refine ⟨A, hA, ?_⟩
  intro t
  let U : Set ℂ := closedBall ((2 : ℂ) + t * I) 3
  have hanalytic : AnalyticOnNhd ℂ riemannZeta₁ U :=
    fun z _ => differentiable_riemannZeta₁.analyticAt z
  calc
    ((MeromorphicOn.divisor riemannZeta₁
        (closedBall ((2 : ℂ) + t * I) 3)).support.ncard : ℝ) ≤
      ((∑ᶠ rho : ℂ,
        MeromorphicOn.divisor riemannZeta₁ U rho : ℤ) : ℝ) := by
      simpa [U] using cast_ncard_support_divisor_le_finsum hanalytic
        (isCompact_closedBall ((2 : ℂ) + t * I) 3)
    _ ≤ 12 * (A : ℝ) * Real.log (|t| + 2) := by
      simpa [U] using hmass t

end

section
open Complex

section InducingEulerProductLocalDivisorMass
theorem three_fourths_le_norm_inducingEulerFactor_center
    {d : ℕ} (psi : DirichletCharacter ℂ d)
    (p : ℕ) (hp : p.Prime) (t : ℝ) :
    (3 / 4 : ℝ) ≤
      ‖(1 : ℂ) - psi p * (p : ℂ) ^
        (-((2 : ℂ) + t * I))‖ := by
  let w : ℂ := psi p * (p : ℂ) ^ (-((2 : ℂ) + t * I))
  change (3 / 4 : ℝ) ≤ ‖(1 : ℂ) - w‖
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpow : (p : ℝ) ^ (-2 : ℝ) ≤ (1 / 4 : ℝ) := by
    calc
      (p : ℝ) ^ (-2 : ℝ) ≤ (2 : ℝ) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num)
      _ = (1 / 4 : ℝ) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_two]
        norm_num
  have hterm : ‖w‖ ≤ (1 / 4 : ℝ) := by
    dsimp only [w]
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, neg_re]
    calc
      ‖psi p‖ * (p : ℝ) ^ (-((2 : ℂ) + t * I).re) ≤
          1 * (p : ℝ) ^ (-((2 : ℂ) + t * I).re) :=
        mul_le_mul_of_nonneg_right (psi.norm_le_one p)
          (Real.rpow_nonneg (Nat.cast_nonneg p) _)
      _ = (p : ℝ) ^ (-2 : ℝ) := by simp
      _ ≤ (1 / 4 : ℝ) := hpow
  have hreverse : (1 : ℝ) - ‖w‖ ≤ ‖(1 : ℂ) - w‖ := by
    simpa using norm_sub_norm_le (1 : ℂ) w
  linarith

theorem norm_inducingEulerFactor_sphere_le_cube_mul_center
    {d : ℕ} (psi : DirichletCharacter ℂ d)
    (p : ℕ) (hp : p.Prime) (t : ℝ) {z : ℂ}
    (hz : z ∈ sphere ((2 : ℂ) + t * I) 4) :
    ‖(1 : ℂ) - psi p * (p : ℂ) ^ (-z)‖ ≤
      (p : ℝ) ^ 3 *
        ‖(1 : ℂ) - psi p * (p : ℂ) ^
          (-((2 : ℂ) + t * I))‖ := by
  let c : ℂ := (2 : ℂ) + t * I
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (1 : ℝ) ≤ p := one_le_two.trans hp2
  have hreAbs : |z.re - 2| ≤ 4 := by
    calc
      |z.re - 2| = |(z - c).re| := by simp [c]
      _ ≤ ‖z - c‖ := Complex.abs_re_le_norm _
      _ = dist z c := by rw [Complex.dist_eq]
      _ = 4 := mem_sphere.mp hz
  have hzre : -2 ≤ z.re := by
    have hneg := neg_abs_le (z.re - 2)
    linarith
  have hpow : (p : ℝ) ^ (-z.re) ≤ (p : ℝ) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hterm : ‖psi p * (p : ℂ) ^ (-z)‖ ≤ (p : ℝ) ^ 2 := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, neg_re]
    calc
      ‖psi p‖ * (p : ℝ) ^ (-z.re) ≤
          1 * (p : ℝ) ^ (-z.re) :=
        mul_le_mul_of_nonneg_right (psi.norm_le_one p)
          (Real.rpow_nonneg (Nat.cast_nonneg p) _)
      _ ≤ (p : ℝ) ^ (2 : ℝ) := by simpa using hpow
      _ = (p : ℝ) ^ 2 := Real.rpow_two _
  have hpSq4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
  have hpoly : (1 : ℝ) + (p : ℝ) ^ 2 ≤
      (3 / 4 : ℝ) * (p : ℝ) ^ 3 := by
    calc
      (1 : ℝ) + (p : ℝ) ^ 2 ≤ (5 / 4 : ℝ) * (p : ℝ) ^ 2 := by
        nlinarith
      _ ≤ ((3 / 4 : ℝ) * (p : ℝ)) * (p : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ = (3 / 4 : ℝ) * (p : ℝ) ^ 3 := by ring
  have hcenter := three_fourths_le_norm_inducingEulerFactor_center
    psi p hp t
  calc
    ‖(1 : ℂ) - psi p * (p : ℂ) ^ (-z)‖ ≤
        ‖(1 : ℂ)‖ + ‖psi p * (p : ℂ) ^ (-z)‖ := norm_sub_le _ _
    _ ≤ (1 : ℝ) + (p : ℝ) ^ 2 := by
      norm_num
      simpa [norm_mul] using hterm
    _ ≤ (3 / 4 : ℝ) * (p : ℝ) ^ 3 := hpoly
    _ ≤ (p : ℝ) ^ 3 *
        ‖(1 : ℂ) - psi p * (p : ℂ) ^
          (-((2 : ℂ) + t * I))‖ := by
      simpa [mul_comm] using
        mul_le_mul_of_nonneg_left hcenter (pow_nonneg (Nat.cast_nonneg p) 3)

end InducingEulerProductLocalDivisorMass

theorem finsum_divisor_inducingEulerProduct_radiusThree_le
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (t : ℝ) :
    ((∑ᶠ rho : ℂ,
        MeromorphicOn.divisor (inducingEulerProduct chi)
          (closedBall ((2 : ℂ) + t * I) 3) rho : ℤ) : ℝ) ≤
      12 * Real.log (q : ℝ) := by
  let c : ℂ := (2 : ℂ) + t * I
  let Q : ℝ := ∏ p ∈ q.primeFactors, (p : ℝ) ^ 3
  let M : ℝ := Q * ‖inducingEulerProduct chi c‖
  have hc : inducingEulerProduct chi c ≠ 0 := by
    apply inducingEulerProduct_ne_zero_of_re_pos chi
    simp [c]
  have hM_eq : M = ∏ p ∈ q.primeFactors,
      (p : ℝ) ^ 3 *
        ‖(1 : ℂ) - chi.primitiveCharacter p *
          (p : ℂ) ^ (-c)‖ := by
    simp only [M, Q, inducingEulerProduct, norm_prod]
    rw [Finset.prod_mul_distrib]
  have hM : 1 ≤ M := by
    rw [hM_eq]
    apply Finset.one_le_prod₀
    intro p hp
    have hpPrime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpPrime.two_le
    have hp3 : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hp2 3
      norm_num at h ⊢
      exact h
    have hcenter : (3 / 4 : ℝ) ≤
        ‖(1 : ℂ) - chi.primitiveCharacter p *
          (p : ℂ) ^ (-c)‖ := by
      simpa [c] using three_fourths_le_norm_inducingEulerFactor_center
        chi.primitiveCharacter p hpPrime t
    have hmul := mul_le_mul hp3 hcenter
      (by norm_num : (0 : ℝ) ≤ 3 / 4) (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ 3)
    nlinarith
  have hf : AnalyticOnNhd ℂ (inducingEulerProduct chi)
      (closedBall c |(4 : ℝ)|) :=
    fun z _ => (differentiable_inducingEulerProduct chi).analyticAt z
  have hbound : ∀ z ∈ sphere c |(4 : ℝ)|,
      ‖inducingEulerProduct chi z‖ ≤ M := by
    intro z hz
    rw [hM_eq]
    simp only [inducingEulerProduct, norm_prod]
    apply Finset.prod_le_prod₀
    · intro p hp
      exact norm_nonneg _
    · intro p hp
      exact norm_inducingEulerFactor_sphere_le_cube_mul_center
        chi.primitiveCharacter p (Nat.prime_of_mem_primeFactors hp) t
          (by simpa [c] using hz)
  have hjensen := hf.sum_divisor_le
    (r := (3 : ℝ)) (R := (4 : ℝ)) (M := M)
    (by norm_num) (by norm_num) hM hc hbound
  rw [show |(3 : ℝ)| = 3 by norm_num] at hjensen
  norm_num at hjensen
  have hratio : M / ‖inducingEulerProduct chi c‖ = Q := by
    dsimp [M]
    exact mul_div_cancel_right₀ Q (norm_ne_zero_iff.mpr hc)
  let S : ℝ := ∑ p ∈ q.primeFactors, Real.log p
  have hSnonneg : 0 ≤ S := by
    dsimp [S]
    exact Finset.sum_nonneg fun p hp =>
      Real.log_nonneg (by exact_mod_cast
        (Nat.prime_of_mem_primeFactors hp).one_le)
  have hlogQ : Real.log Q = 3 * S := by
    dsimp [Q, S]
    rw [Finset.prod_pow, Real.log_pow, Real.log_prod]
    · ring
    · intro p hp
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hSle : S ≤ Real.log (q : ℝ) := by
    let P : ℕ := ∏ p ∈ q.primeFactors, p
    have hPpos : 0 < P := by
      dsimp [P]
      exact Finset.prod_pos fun p hp =>
        (Nat.prime_of_mem_primeFactors hp).pos
    have hPle : P ≤ q :=
      Nat.le_of_dvd (NeZero.pos q)
        (by simpa [P] using Nat.prod_primeFactors_dvd q)
    have hcast : (P : ℝ) =
        ∏ p ∈ q.primeFactors, (p : ℝ) := by
      simp [P]
    have hlogProd :
        Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) = S := by
      dsimp [S]
      rw [Real.log_prod]
      intro p hp
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [← hlogProd, ← hcast]
    exact Real.log_le_log (by exact_mod_cast hPpos)
      (by exact_mod_cast hPle)
  have hlogQnonneg : 0 ≤ Real.log Q := by
    rw [hlogQ]
    positivity
  have hlog43 : (1 / 4 : ℝ) < Real.log ((4 : ℝ) / 3) := by
    rw [Real.log_div (by norm_num : (4 : ℝ) ≠ 0)
      (by norm_num : (3 : ℝ) ≠ 0), Real.log_four_eq]
    nlinarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
  have hquot :
      Real.log Q / Real.log ((4 : ℝ) / 3) ≤ 4 * Real.log Q := by
    apply (div_le_iff₀ (lt_trans (by norm_num) hlog43)).2
    nlinarith
  calc
    ((∑ᶠ rho : ℂ,
        MeromorphicOn.divisor (inducingEulerProduct chi)
          (closedBall ((2 : ℂ) + t * I) 3) rho : ℤ) : ℝ) ≤
        Real.log (M / ‖inducingEulerProduct chi c‖) /
          Real.log ((4 : ℝ) / 3) := by
      simpa [c] using hjensen
    _ = Real.log Q / Real.log ((4 : ℝ) / 3) := by rw [hratio]
    _ ≤ 4 * Real.log Q := hquot
    _ = 12 * S := by rw [hlogQ]; ring
    _ ≤ 12 * Real.log (q : ℝ) := by linarith

theorem ncard_support_divisor_inducingEulerProduct_radiusThree_le
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (t : ℝ) :
    ((MeromorphicOn.divisor (inducingEulerProduct chi)
        (closedBall ((2 : ℂ) + t * I) 3)).support.ncard : ℝ) ≤
      12 * Real.log (q : ℝ) := by
  let K : Set ℂ := closedBall ((2 : ℂ) + t * I) 3
  have hanalytic : AnalyticOnNhd ℂ (inducingEulerProduct chi) K :=
    fun z _ => (differentiable_inducingEulerProduct chi).analyticAt z
  calc
    ((MeromorphicOn.divisor (inducingEulerProduct chi)
        (closedBall ((2 : ℂ) + t * I) 3)).support.ncard : ℝ) ≤
        ((∑ᶠ z : ℂ,
          MeromorphicOn.divisor (inducingEulerProduct chi) K z : ℤ) : ℝ) := by
      simpa [K] using cast_ncard_support_divisor_le_finsum hanalytic
        (isCompact_closedBall ((2 : ℂ) + t * I) 3)
    _ ≤ 12 * Real.log (q : ℝ) := by
      simpa [K] using
        finsum_divisor_inducingEulerProduct_radiusThree_le chi t

theorem divisor_LFunction_radiusSix_apply
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (t : ℝ) (rho : ℂ) :
    MeromorphicOn.divisor (DirichletCharacter.LFunction chi)
        (closedBall ((2 : ℂ) + t * I) 6) rho =
      ((if dist rho ((2 : ℂ) + t * I) ≤ 6 then
          analyticOrderNatAt (DirichletCharacter.LFunction chi) rho
        else 0 : ℕ) : ℤ) := by
  have hchi_ne := character_ne_one_of_isPrimitive hq chi hchi
  by_cases hrho : dist rho ((2 : ℂ) + t * I) ≤ 6
  · rw [ite_eq_left hrho,
      divisor_LFunction_apply_eq_analyticOrderNatAt hchi_ne
        (mem_closedBall.mpr hrho)]
  · rw [ite_eq_right hrho,
      Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _
        (by simpa [mem_closedBall] using hrho)]
    norm_cast

theorem finsum_divisor_LFunction_radiusSix_eq
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (t : ℝ) (s : ℂ) :
    (∑ᶠ rho : ℂ,
        ((MeromorphicOn.divisor (DirichletCharacter.LFunction chi)
          (closedBall ((2 : ℂ) + t * I) 6)) rho : ℂ) / (s - rho)) =
      ∑ᶠ rho : ℂ,
        ((if dist rho ((2 : ℂ) + t * I) ≤ 6 then
            analyticOrderNatAt (DirichletCharacter.LFunction chi) rho
          else 0 : ℕ) : ℂ) / (s - rho) := by
  apply finsum_congr
  intro rho
  rw [divisor_LFunction_radiusSix_apply hq chi hchi t rho]
  norm_cast

theorem LFunction_zero_re_lt_one_of_isPrimitive
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    {rho : ℂ} (hzero : DirichletCharacter.LFunction chi rho = 0) :
    rho.re < 1 := by
  by_contra hrho
  exact (chi.LFunction_ne_zero_of_one_le_re
    (.inl (character_ne_one_of_isPrimitive hq chi hchi))
    (le_of_not_gt hrho)) hzero

section InducingEulerProductZeroOrdinates
theorem mem_support_divisor_inducingEulerProduct_iff
    {q : ℕ}
    (chi : DirichletCharacter ℂ q) {U : Set ℂ} {s : ℂ} (hsU : s ∈ U) :
    s ∈ (MeromorphicOn.divisor (inducingEulerProduct chi) U).support ↔
      inducingEulerProduct chi s = 0 := by
  have hA : AnalyticOnNhd ℂ (inducingEulerProduct chi) U :=
    fun z _ => (differentiable_inducingEulerProduct chi).analyticAt z
  have htop : analyticOrderAt (inducingEulerProduct chi) s ≠ ⊤ := by
    rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s
      (fun z => (differentiable_inducingEulerProduct chi).analyticAt z)]
    intro hzeroFunction
    have hzeroTwo : inducingEulerProduct chi (2 : ℂ) = 0 := by
      rw [hzeroFunction]
      rfl
    exact (inducingEulerProduct_ne_zero_of_re_pos chi (by norm_num)) hzeroTwo
  rw [Function.mem_support,
    MeromorphicOn.AnalyticOnNhd.divisor_apply hA hsU]
  lift analyticOrderAt (inducingEulerProduct chi) s to ℕ using htop
    with n hn
  simp only [ENat.map_natCast, WithTop.untop₀_coe]
  constructor
  · intro hnInt
    have hnNat : n ≠ 0 := by exact_mod_cast hnInt
    have horder : analyticOrderAt (inducingEulerProduct chi) s ≠ 0 := by
      rw [← hn]
      exact_mod_cast hnNat
    exact ((differentiable_inducingEulerProduct chi).analyticAt s
      |>.analyticOrderAt_ne_zero).mp horder
  · intro hzero
    have horder : analyticOrderAt (inducingEulerProduct chi) s ≠ 0 :=
      ((differentiable_inducingEulerProduct chi).analyticAt s
        |>.analyticOrderAt_ne_zero).mpr hzero
    rw [← hn] at horder
    exact_mod_cast horder

theorem inducingEulerProduct_ordinate_injective :
    Function.Injective (fun gamma : ℝ => (gamma : ℂ) * I) := by
  intro gamma delta h
  have him := congrArg Complex.im h
  simpa using him

theorem inducingEulerProductZeroOrdinates_mapsTo_divisorSupport
    {q : ℕ}
    (chi : DirichletCharacter ℂ q) (t : ℝ) :
    Set.MapsTo (fun gamma : ℝ => (gamma : ℂ) * I)
      (({pntOrdinate |
          inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
            |pntOrdinate - (t)| ≤ 1}))
      (MeromorphicOn.divisor (inducingEulerProduct chi)
        (closedBall ((2 : ℂ) + t * I) 3)).support := by
  intro gamma hgamma
  rcases hgamma with ⟨hzero, hheight⟩
  have hmem : (gamma : ℂ) * I ∈ closedBall ((2 : ℂ) + t * I) 3 :=
    inducingEulerProduct_zero_mem_closedBall_radiusThree chi t hzero
      (by simpa using hheight)
  exact (mem_support_divisor_inducingEulerProduct_iff chi hmem).2 hzero

theorem support_divisor_inducingEulerProduct_radiusThree_finite
    {q : ℕ}
    (chi : DirichletCharacter ℂ q) (t : ℝ) :
    (MeromorphicOn.divisor (inducingEulerProduct chi)
      (closedBall ((2 : ℂ) + t * I) 3)).support.Finite := by
  have hA : AnalyticOnNhd ℂ (inducingEulerProduct chi)
      (closedBall ((2 : ℂ) + t * I) 3) :=
    fun z _ => (differentiable_inducingEulerProduct chi).analyticAt z
  exact hA.meromorphicOn.divisor_support_finite_of_subset
    (isCompact_closedBall ((2 : ℂ) + t * I) 3) Set.Subset.rfl

end InducingEulerProductZeroOrdinates

theorem inducingEulerProductZeroOrdinatesInUnitWindow_finite
    {q : ℕ}
    (chi : DirichletCharacter ℂ q) (t : ℝ) :
    (({pntOrdinate : ℝ |
        inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
          |pntOrdinate - (t)| ≤ 1})).Finite :=
  Set.Finite.of_injOn
    (inducingEulerProductZeroOrdinates_mapsTo_divisorSupport chi t)
    inducingEulerProduct_ordinate_injective.injOn
    (support_divisor_inducingEulerProduct_radiusThree_finite chi t)

theorem ncard_inducingEulerProductZeroOrdinatesInUnitWindow_le
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (t : ℝ) :
    ((({pntOrdinate : ℝ |
         inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
           |pntOrdinate - (t)| ≤ 1})).ncard : ℝ) ≤
      12 * Real.log (q : ℝ) := by
  have hnat :
      (({pntOrdinate : ℝ |
          inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
            |pntOrdinate - (t)| ≤ 1})).ncard ≤
        (MeromorphicOn.divisor (inducingEulerProduct chi)
          (closedBall ((2 : ℂ) + t * I) 3)).support.ncard :=
    Set.ncard_le_ncard_of_injOn
      (fun gamma : ℝ => (gamma : ℂ) * I)
      (inducingEulerProductZeroOrdinates_mapsTo_divisorSupport chi t)
      inducingEulerProduct_ordinate_injective.injOn
      (support_divisor_inducingEulerProduct_radiusThree_finite chi t)
  have hreal :
      ((({pntOrdinate : ℝ |
           inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
             |pntOrdinate - (t)| ≤ 1})).ncard : ℝ) ≤
        ((MeromorphicOn.divisor (inducingEulerProduct chi)
          (closedBall ((2 : ℂ) + t * I) 3)).support.ncard : ℝ) := by
    exact_mod_cast hnat
  exact hreal.trans
    (ncard_support_divisor_inducingEulerProduct_radiusThree_le chi t)

end

section
open Complex Set

section DirichletTwoSidedBadHeights
local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi

end DirichletTwoSidedBadHeights
end

section
open Complex Set

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi

section DirichletTwoSidedBadHeights

noncomputable local instance characterDecidableEq (q : ℕ) :
    DecidableEq (DirichletCharacter ℂ q) :=
  Classical.decEq _

end DirichletTwoSidedBadHeights
end

section
open Complex Set

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
noncomputable local instance (q : ℕ) : DecidableEq (DirichletCharacter ℂ q) :=
  characterDecidableEq q

section DirichletTwoSidedBadHeights

theorem characterBaseDivisorOrdinatesInLocalDisk_finite
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (t : ℝ) :
    ((if (chi) = 1 then
        Complex.im ''
          (MeromorphicOn.divisor riemannZeta₁
            (closedBall ((2 : ℂ) + (t) * I) 3)).support
      else
        Complex.im ''
          (MeromorphicOn.divisor
            (DirichletCharacter.LFunction (chi).primitiveCharacter)
            (closedBall ((2 : ℂ) + (t) * I) 6)).support)).Finite := by
  split_ifs with hchi
  · apply Set.Finite.image
    have hA : AnalyticOnNhd ℂ riemannZeta₁
        (closedBall ((2 : ℂ) + t * I) 3) :=
      fun z _ => differentiable_riemannZeta₁.analyticAt z
    exact hA.meromorphicOn.divisor_support_finite_of_subset
      (isCompact_closedBall ((2 : ℂ) + t * I) 3) Set.Subset.rfl
  · exact Set.Finite.image Complex.im
      (divisor_LFunction_closedBall_support_finite
        (primitiveCharacter_ne_one_of_ne_one chi hchi)
        ((2 : ℂ) + t * I) 6)

theorem dirichletLocalBadOrdinates_finite
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (t : ℝ) :
    (((if (chi) = 1 then
         Complex.im ''
           (MeromorphicOn.divisor riemannZeta₁
             (closedBall ((2 : ℂ) + (t) * I) 3)).support
       else
         Complex.im ''
           (MeromorphicOn.divisor
             (DirichletCharacter.LFunction (chi).primitiveCharacter)
             (closedBall ((2 : ℂ) + (t) * I) 6)).support) ∪
        ({pntOrdinate |
           inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
             |pntOrdinate - (t)| ≤ 1}))).Finite :=
  (characterBaseDivisorOrdinatesInLocalDisk_finite chi t).union
    (inducingEulerProductZeroOrdinatesInUnitWindow_finite chi t)

theorem cast_ncard_union_le (s t : Set ℝ) :
    ((s ∪ t).ncard : ℝ) ≤ (s.ncard : ℝ) + (t.ncard : ℝ) := by
  exact_mod_cast Set.ncard_union_le s t

theorem log_midpoint_scale_le_two_mul
    {q : ℕ} [NeZero q]
    (r : ℝ) (hr : 0 < r) (hrq : r ≤ (q : ℝ))
    (T : ℝ) (hT : 2 ≤ T) :
    Real.log (r * (|T + 1 / 2| + 2)) ≤
      2 * Real.log ((q : ℝ) * (T + 2)) := by
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (0 : ℝ) ≤ q :=
    (show (0 : ℝ) ≤ 1 by norm_num).trans hq
  have hm : 0 ≤ T + 1 / 2 := by linarith
  have harg : 0 < r * (|T + 1 / 2| + 2) := by positivity
  have hle : r * (|T + 1 / 2| + 2) ≤
      ((q : ℝ) * (T + 2)) ^ 2 := by
    rw [abs_of_nonneg hm]
    have hmid : T + 1 / 2 + 2 ≤ (T + 2) ^ 2 := by
      nlinarith [sq_nonneg T]
    have hqq : (q : ℝ) ≤ (q : ℝ) ^ 2 := by
      nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq)]
    calc
      r * (T + 1 / 2 + 2) ≤ (q : ℝ) * (T + 1 / 2 + 2) :=
        mul_le_mul_of_nonneg_right hrq (by linarith)
      _ ≤ (q : ℝ) * (T + 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hmid hq0
      _ ≤ (q : ℝ) ^ 2 * (T + 2) ^ 2 :=
        mul_le_mul_of_nonneg_right hqq (sq_nonneg (T + 2))
      _ = ((q : ℝ) * (T + 2)) ^ 2 := by ring
  calc
    Real.log (r * (|T + 1 / 2| + 2)) ≤
        Real.log (((q : ℝ) * (T + 2)) ^ 2) :=
      Real.log_le_log harg hle
    _ = 2 * Real.log ((q : ℝ) * (T + 2)) := by
      rw [Real.log_pow]
      norm_num

theorem log_level_le_log_heightScale
    {q : ℕ} [NeZero q]
    (T : ℝ) (hT : 2 ≤ T) :
    Real.log (q : ℝ) ≤ Real.log ((q : ℝ) * (T + 2)) := by
  have hq : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  apply Real.log_le_log hq
  nlinarith [mul_nonneg hq.le (show 0 ≤ T + 1 by linarith)]

theorem cast_ncard_localBadOrdinates_le
    {AL AZ A : ℕ}
    (hAL : 37 ≤ AL)
    (hprimitive :
      ∀ (d : ℕ) [NeZero d], 1 < d →
        ∀ (psi : DirichletCharacter ℂ d), psi.IsPrimitive →
          ∀ t : ℝ,
            ((MeromorphicOn.divisor
                (DirichletCharacter.LFunction psi)
                (closedBall ((2 : ℂ) + t * I) 6)).support.ncard : ℝ) ≤
              2 * (AL : ℝ) *
                Real.log ((d : ℝ) * (|t| + 2)))
    (hzeta :
      ∀ t : ℝ,
        ((MeromorphicOn.divisor riemannZeta₁
            (closedBall ((2 : ℂ) + t * I) 3)).support.ncard : ℝ) ≤
          12 * (AZ : ℝ) * Real.log (|t| + 2))
    (hALA : AL ≤ A) (hAZA : AZ ≤ A)
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (T t : ℝ)
    (hT : 2 ≤ T) (ht : |t| = T + 1 / 2) :
    ((((if (chi) = 1 then
          Complex.im ''
            (MeromorphicOn.divisor riemannZeta₁
              (closedBall ((2 : ℂ) + (t) * I) 3)).support
        else
          Complex.im ''
            (MeromorphicOn.divisor
              (DirichletCharacter.LFunction (chi).primitiveCharacter)
              (closedBall ((2 : ℂ) + (t) * I) 6)).support) ∪
         ({pntOrdinate |
            inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
              |pntOrdinate - (t)| ≤ 1}))).ncard : ℝ) ≤
      36 * (A : ℝ) * Real.log ((q : ℝ) * (T + 2)) := by
  let L := Real.log ((q : ℝ) * (T + 2))
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hLpos : 0 < L := by
    apply Real.log_pos
    nlinarith [mul_le_mul_of_nonneg_left
      (show (4 : ℝ) ≤ T + 2 by linarith) (show (0 : ℝ) ≤ q by positivity)]
  have hAone : 1 ≤ A := hAL.trans hALA |>.trans' (by omega)
  have hproduct :
      ((({pntOrdinate : ℝ |
           inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
             |pntOrdinate - (t)| ≤ 1})).ncard : ℝ) ≤
        12 * (A : ℝ) * L := by
    calc
      ((({pntOrdinate : ℝ |
           inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
             |pntOrdinate - (t)| ≤ 1})).ncard : ℝ) ≤
          12 * Real.log (q : ℝ) :=
        ncard_inducingEulerProductZeroOrdinatesInUnitWindow_le chi t
      _ ≤ 12 * L := by
        exact mul_le_mul_of_nonneg_left
          (log_level_le_log_heightScale T hT) (by norm_num)
      _ ≤ 12 * (A : ℝ) * L := by
        have hAreal : (1 : ℝ) ≤ A := by exact_mod_cast hAone
        nlinarith [mul_le_mul_of_nonneg_right hAreal hLpos.le]
  have hbase :
      (((if (chi) = 1 then
           Complex.im ''
             (MeromorphicOn.divisor riemannZeta₁
               (closedBall ((2 : ℂ) + (t) * I) 3)).support
         else
           Complex.im ''
             (MeromorphicOn.divisor
               (DirichletCharacter.LFunction (chi).primitiveCharacter)
               (closedBall ((2 : ℂ) + (t) * I) 6)).support)).ncard : ℝ) ≤
        24 * (A : ℝ) * L := by
    split_ifs with hchi
    · let S := (MeromorphicOn.divisor riemannZeta₁
          (closedBall ((2 : ℂ) + t * I) 3)).support
      have hSfinite : S.Finite := by
        have hAnalytic : AnalyticOnNhd ℂ riemannZeta₁
            (closedBall ((2 : ℂ) + t * I) 3) :=
          fun z _ => differentiable_riemannZeta₁.analyticAt z
        exact hAnalytic.meromorphicOn.divisor_support_finite_of_subset
          (isCompact_closedBall ((2 : ℂ) + t * I) 3) Set.Subset.rfl
      have himage : ((Complex.im '' S).ncard : ℝ) ≤ (S.ncard : ℝ) := by
        exact_mod_cast Set.ncard_image_le hSfinite
      have hlog : Real.log (|t| + 2) ≤ 2 * L := by
        rw [ht]
        have hscale :=
          log_midpoint_scale_le_two_mul (q := q) 1 (by norm_num) hq T hT
        rw [abs_of_nonneg (show 0 ≤ T + 1 / 2 by linarith)] at hscale
        simpa [L] using hscale
      have hAZreal : (AZ : ℝ) ≤ A := by exact_mod_cast hAZA
      calc
        ((Complex.im '' S).ncard : ℝ) ≤ (S.ncard : ℝ) := himage
        _ ≤ 12 * (AZ : ℝ) * Real.log (|t| + 2) := by
          simpa [S] using hzeta t
        _ ≤ 24 * (A : ℝ) * L := by
          have hlogNonneg : 0 ≤ Real.log (|t| + 2) := by
            apply Real.log_nonneg
            linarith [abs_nonneg t]
          nlinarith [mul_le_mul hAZreal hlog hlogNonneg
            (by positivity : (0 : ℝ) ≤ A)]
    · let d := chi.conductor
      let : NeZero d := ⟨chi.conductor_ne_zero⟩
      have hdpos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
      have hdne : d ≠ 1 := by
        intro hd
        exact hchi (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hd)
      have hd : 1 < d := by omega
      let S := (MeromorphicOn.divisor
          (DirichletCharacter.LFunction chi.primitiveCharacter)
          (closedBall ((2 : ℂ) + t * I) 6)).support
      have hpsi : chi.primitiveCharacter ≠ 1 :=
        primitiveCharacter_ne_one_of_ne_one chi hchi
      have hSfinite : S.Finite := by
        simpa [S] using divisor_LFunction_closedBall_support_finite hpsi
          ((2 : ℂ) + t * I) 6
      have himage : ((Complex.im '' S).ncard : ℝ) ≤ (S.ncard : ℝ) := by
        exact_mod_cast Set.ncard_image_le hSfinite
      have hdqNat : d ≤ q :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q))
          chi.conductor_dvd_level
      have hdq : (d : ℝ) ≤ q := by exact_mod_cast hdqNat
      have hlog : Real.log ((d : ℝ) * (|t| + 2)) ≤ 2 * L := by
        rw [ht]
        have hscale := log_midpoint_scale_le_two_mul (q := q)
          (d : ℝ) (by exact_mod_cast hdpos) hdq T hT
        rw [abs_of_nonneg (show 0 ≤ T + 1 / 2 by linarith)] at hscale
        simpa [L] using hscale
      have hALreal : (AL : ℝ) ≤ A := by exact_mod_cast hALA
      calc
        ((Complex.im '' S).ncard : ℝ) ≤ (S.ncard : ℝ) := himage
        _ ≤ 2 * (AL : ℝ) * Real.log ((d : ℝ) * (|t| + 2)) := by
          simpa [S, d] using hprimitive d hd chi.primitiveCharacter
            chi.primitiveCharacter_isPrimitive t
        _ ≤ 24 * (A : ℝ) * L := by
          have hlogNonneg :
              0 ≤ Real.log ((d : ℝ) * (|t| + 2)) := by
            apply Real.log_nonneg
            have hdOne : (1 : ℝ) ≤ d := by exact_mod_cast hd.le
            nlinarith [mul_le_mul_of_nonneg_left
              (show (1 : ℝ) ≤ |t| + 2 by linarith [abs_nonneg t])
              (by positivity : (0 : ℝ) ≤ d)]
          nlinarith [mul_le_mul hALreal hlog hlogNonneg
            (by positivity : (0 : ℝ) ≤ A)]
  have hunion := cast_ncard_union_le
    ((if (chi) = 1 then
        Complex.im ''
          (MeromorphicOn.divisor riemannZeta₁
            (closedBall ((2 : ℂ) + (t) * I) 3)).support
      else
        Complex.im ''
          (MeromorphicOn.divisor
            (DirichletCharacter.LFunction (chi).primitiveCharacter)
            (closedBall ((2 : ℂ) + (t) * I) 6)).support))
    (({pntOrdinate |
        inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
          |pntOrdinate - (t)| ≤ 1}))
  nlinarith

end DirichletTwoSidedBadHeights
end

section
open Complex Set

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
noncomputable local instance (q : ℕ) : DecidableEq (DirichletCharacter ℂ q) :=
  characterDecidableEq q
theorem dirichletTwoSidedBadHeights_finite
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (T : ℝ) :
    ((let pntMidpoint := (T) + 1 / 2
      ((if (chi) = 1 then
          Complex.im ''
            (MeromorphicOn.divisor riemannZeta₁
              (closedBall ((2 : ℂ) + pntMidpoint * I) 3)).support
        else
          Complex.im ''
            (MeromorphicOn.divisor
              (DirichletCharacter.LFunction (chi).primitiveCharacter)
              (closedBall ((2 : ℂ) + pntMidpoint * I) 6)).support) ∪
         ({pntOrdinate |
            inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
              |pntOrdinate - pntMidpoint| ≤ 1})) ∪
        (fun pntOrdinate : ℝ => -pntOrdinate) ''
          ((if (chi) = 1 then
              Complex.im ''
                (MeromorphicOn.divisor riemannZeta₁
                  (closedBall ((2 : ℂ) + (-pntMidpoint) * I) 3)).support
            else
              Complex.im ''
                (MeromorphicOn.divisor
                  (DirichletCharacter.LFunction (chi).primitiveCharacter)
                  (closedBall ((2 : ℂ) + (-pntMidpoint) * I) 6)).support) ∪
             ({pntOrdinate |
                inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                  |pntOrdinate - (-pntMidpoint)| ≤ 1})))).Finite := by
  have h :=
    (dirichletLocalBadOrdinates_finite chi (T + 1 / 2)).union
      ((dirichletLocalBadOrdinates_finite chi (-(T + 1 / 2))).image
        (fun gamma : ℝ => -gamma))
  rw [Complex.ofReal_neg] at h
  exact h

theorem exists_nat_ncard_dirichletTwoSidedBadHeights_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q) (T : ℝ),
          2 ≤ T →
            (((let pntMidpoint := (T) + 1 / 2
               ((if (chi) = 1 then
                   Complex.im ''
                     (MeromorphicOn.divisor riemannZeta₁
                       (closedBall ((2 : ℂ) + pntMidpoint * I) 3)).support
                 else
                   Complex.im ''
                     (MeromorphicOn.divisor
                       (DirichletCharacter.LFunction (chi).primitiveCharacter)
                       (closedBall ((2 : ℂ) + pntMidpoint * I) 6)).support) ∪
                  ({pntOrdinate |
                     inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                       |pntOrdinate - pntMidpoint| ≤ 1})) ∪
                 (fun pntOrdinate : ℝ => -pntOrdinate) ''
                   ((if (chi) = 1 then
                       Complex.im ''
                         (MeromorphicOn.divisor riemannZeta₁
                           (closedBall ((2 : ℂ) + (-pntMidpoint) * I) 3)).support
                     else
                       Complex.im ''
                         (MeromorphicOn.divisor
                           (DirichletCharacter.LFunction (chi).primitiveCharacter)
                           (closedBall ((2 : ℂ) + (-pntMidpoint) * I) 6)).support) ∪
                      ({pntOrdinate |
                         inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                           |pntOrdinate - (-pntMidpoint)| ≤ 1})))).ncard : ℝ) ≤
              72 * (A : ℝ) *
                Real.log ((q : ℝ) * (T + 2)) := by
  obtain ⟨AL, hAL, hprimitive⟩ :=
    exists_nat_ncard_support_divisor_LFunction_radiusSix_le
  obtain ⟨AZ, _, hzeta⟩ :=
    exists_nat_ncard_support_divisor_riemannZeta₁_radiusThree_le
  let A := max AL AZ
  refine ⟨A, hAL.trans (Nat.le_max_left AL AZ), ?_⟩
  intro q _ chi T hT
  let m := T + 1 / 2
  let P := ((if (chi) = 1 then
               Complex.im ''
                 (MeromorphicOn.divisor riemannZeta₁
                   (closedBall ((2 : ℂ) + (m) * I) 3)).support
             else
               Complex.im ''
                 (MeromorphicOn.divisor
                   (DirichletCharacter.LFunction (chi).primitiveCharacter)
                   (closedBall ((2 : ℂ) + (m) * I) 6)).support) ∪
              ({pntOrdinate |
                 inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                   |pntOrdinate - (m)| ≤ 1}))
  let N := ((if (chi) = 1 then
               Complex.im ''
                 (MeromorphicOn.divisor riemannZeta₁
                   (closedBall ((2 : ℂ) + ((-m)) * I) 3)).support
             else
               Complex.im ''
                 (MeromorphicOn.divisor
                   (DirichletCharacter.LFunction (chi).primitiveCharacter)
                   (closedBall ((2 : ℂ) + ((-m)) * I) 6)).support) ∪
              ({pntOrdinate |
                 inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                   |pntOrdinate - ((-m))| ≤ 1}))
  have hP : (P.ncard : ℝ) ≤
      36 * (A : ℝ) * Real.log ((q : ℝ) * (T + 2)) := by
    apply cast_ncard_localBadOrdinates_le hAL hprimitive hzeta
      (Nat.le_max_left AL AZ) (Nat.le_max_right AL AZ) chi T m hT
    change |T + 1 / 2| = T + 1 / 2
    rw [abs_of_nonneg (by linarith)]
  have hN : (N.ncard : ℝ) ≤
      36 * (A : ℝ) * Real.log ((q : ℝ) * (T + 2)) := by
    have hmneg : |(-m)| = T + 1 / 2 := by
      change |-(T + 1 / 2)| = T + 1 / 2
      rw [abs_neg, abs_of_nonneg (by linarith)]
    have h :=
      cast_ncard_localBadOrdinates_le hAL hprimitive hzeta
        (Nat.le_max_left AL AZ) (Nat.le_max_right AL AZ) chi T (-m) hT hmneg
    rw [Complex.ofReal_neg] at h
    exact h
  have hneg :
      ((((fun gamma : ℝ => -gamma) '' N).ncard : ℕ) : ℝ) =
        (N.ncard : ℝ) := by
    rw [Set.ncard_image_of_injective N]
    intro x y hxy
    linarith
  have hunion := cast_ncard_union_le P ((fun gamma : ℝ => -gamma) '' N)
  rw [hneg] at hunion
  change (((let pntMidpoint := (T) + 1 / 2
            ((if (chi) = 1 then
                Complex.im ''
                  (MeromorphicOn.divisor riemannZeta₁
                    (closedBall ((2 : ℂ) + pntMidpoint * I) 3)).support
              else
                Complex.im ''
                  (MeromorphicOn.divisor
                    (DirichletCharacter.LFunction (chi).primitiveCharacter)
                    (closedBall ((2 : ℂ) + pntMidpoint * I) 6)).support) ∪
               ({pntOrdinate |
                  inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                    |pntOrdinate - pntMidpoint| ≤ 1})) ∪
              (fun pntOrdinate : ℝ => -pntOrdinate) ''
                ((if (chi) = 1 then
                    Complex.im ''
                      (MeromorphicOn.divisor riemannZeta₁
                        (closedBall ((2 : ℂ) + (-pntMidpoint) * I) 3)).support
                  else
                    Complex.im ''
                      (MeromorphicOn.divisor
                        (DirichletCharacter.LFunction (chi).primitiveCharacter)
                        (closedBall ((2 : ℂ) + (-pntMidpoint) * I) 6)).support) ∪
                   ({pntOrdinate |
                      inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                        |pntOrdinate - (-pntMidpoint)| ≤ 1})))).ncard : ℝ) ≤ _
  simpa [m, P, N] using
    hunion.trans (by linarith)

end

section
open Set

section DirichletGoodHeightSelector
theorem exists_unitInterval_point_away_from_finite
    (S : Set ℝ) (hS : S.Finite) (T : ℝ) :
    ∃ T' : ℝ, T' ∈ Icc T (T + 1) ∧
      ∀ gamma ∈ S,
        1 / (2 * ((S.ncard : ℝ) + 1)) ≤ |T' - gamma| := by
  classical
  let n := S.ncard
  let delta : ℝ := 1 / ((n : ℝ) + 1)
  let radius : ℝ := delta / 2
  let grid : Fin (n + 1) → ℝ := fun i => T + (i : ℝ) * delta
  have hdelta : 0 < delta := by
    dsimp [delta]
    positivity
  have hradius :
      1 / (2 * ((S.ncard : ℝ) + 1)) = radius := by
    dsimp [radius, delta, n]
    field_simp
  have hgrid_mem (i : Fin (n + 1)) : grid i ∈ Icc T (T + 1) := by
    have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
    have hiReal : (i.val : ℝ) ≤ n := by exact_mod_cast hi
    constructor
    · dsimp [grid]
      have hmul : 0 ≤ (i.val : ℝ) * delta :=
        mul_nonneg (Nat.cast_nonneg _) hdelta.le
      linarith
    · have hmul : (i.val : ℝ) * delta ≤ 1 := by
        calc
          (i.val : ℝ) * delta ≤ (n : ℝ) * delta :=
            mul_le_mul_of_nonneg_right hiReal hdelta.le
          _ ≤ ((n : ℝ) + 1) * delta := by
            gcongr
            norm_num
          _ = 1 := by
            dsimp [delta]
            field_simp
      dsimp [grid]
      linarith
  by_contra! h
  have hnear : ∀ i : Fin (n + 1), ∃ gamma : S,
      |grid i - (gamma : ℝ)| < radius := by
    intro i
    obtain ⟨gamma, hgamma, hi⟩ := h (grid i) (hgrid_mem i)
    exact ⟨⟨gamma, hgamma⟩, by simpa [hradius] using hi⟩
  let f : Fin (n + 1) → S := fun i => Classical.choose (hnear i)
  have hf_near (i : Fin (n + 1)) :
      |grid i - (f i : ℝ)| < radius :=
    Classical.choose_spec (hnear i)
  let := hS.fintype
  have hcard : Fintype.card S < Fintype.card (Fin (n + 1)) := by
    simp only [Set.fintypeCard_eq_ncard, Fintype.card_fin]
    dsimp [n]
    omega
  obtain ⟨i, j, hij, hfij⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hsep_lt {i j : Fin (n + 1)} (hij : i < j) :
      delta ≤ |grid i - grid j| := by
    have hijNat : i.val + 1 ≤ j.val := Nat.succ_le_iff.mpr hij
    have hijReal : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
      exact_mod_cast hijNat
    have horder : grid i ≤ grid j := by
      dsimp [grid]
      gcongr
      exact_mod_cast hij.le
    rw [abs_of_nonpos (sub_nonpos.mpr horder)]
    dsimp [grid]
    nlinarith [hdelta]
  have hsep : delta ≤ |grid i - grid j| := by
    rcases lt_or_gt_of_ne hij with hij' | hji'
    · exact hsep_lt hij'
    · simpa [abs_sub_comm] using hsep_lt hji'
  have hclose : |grid i - grid j| < radius + radius := calc
    |grid i - grid j| =
        |(grid i - (f i : ℝ)) + ((f j : ℝ) - grid j)| := by
          have hfij' : (f i : ℝ) = (f j : ℝ) :=
            congrArg Subtype.val hfij
          rw [hfij']
          congr 1
          ring
    _ ≤ |grid i - (f i : ℝ)| + |(f j : ℝ) - grid j| :=
      abs_add_le _ _
    _ < radius + radius :=
      (add_lt_add) (hf_near i) (by simpa [abs_sub_comm] using hf_near j)
  have htwo : radius + radius = delta := by
    dsimp [radius]
    ring
  rw [htwo] at hclose
  exact (not_lt_of_ge hsep) hclose

end DirichletGoodHeightSelector
end

section
open Set

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
noncomputable local instance (q : ℕ) : DecidableEq (DirichletCharacter ℂ q) :=
  characterDecidableEq q
theorem exists_nat_dirichletTwoSidedBadHeights_clearance :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q) (T : ℝ),
          2 ≤ T →
            ∃ T' : ℝ, T' ∈ Icc T (T + 1) ∧
              ∀ gamma ∈ (let pntMidpoint := (T) + 1 / 2
                         ((if (chi) = 1 then
                             Complex.im ''
                               (MeromorphicOn.divisor riemannZeta₁
                                 (Metric.closedBall ((2 : ℂ) + pntMidpoint * Complex.I) 3)).support
                           else
                             Complex.im ''
                               (MeromorphicOn.divisor
                                 (DirichletCharacter.LFunction (chi).primitiveCharacter)
                                 (Metric.closedBall
                                   ((2 : ℂ) + pntMidpoint * Complex.I) 6)).support) ∪
                            ({pntOrdinate |
                               inducingEulerProduct (chi) ((pntOrdinate : ℂ) * Complex.I) = 0 ∧
                                 |pntOrdinate - pntMidpoint| ≤ 1})) ∪
                           (fun pntOrdinate : ℝ => -pntOrdinate) ''
                             ((if (chi) = 1 then
                                 Complex.im ''
                                   (MeromorphicOn.divisor riemannZeta₁
                                     (Metric.closedBall
                                       ((2 : ℂ) + (-pntMidpoint) * Complex.I) 3)).support
                               else
                                 Complex.im ''
                                   (MeromorphicOn.divisor
                                     (DirichletCharacter.LFunction (chi).primitiveCharacter)
                                     (Metric.closedBall
                                       ((2 : ℂ) + (-pntMidpoint) * Complex.I) 6)).support) ∪
                                ({pntOrdinate |
                                   inducingEulerProduct (chi) ((pntOrdinate : ℂ) * Complex.I) = 0 ∧
                                     |pntOrdinate - (-pntMidpoint)| ≤ 1}))),
                1 / ((C : ℝ) *
                    Real.log ((q : ℝ) * (T + 2))) ≤
                  |T' - gamma| := by
  obtain ⟨A, hA, hcount⟩ :=
    exists_nat_ncard_dirichletTwoSidedBadHeights_le
  refine ⟨146 * A, by omega, ?_⟩
  intro q _ chi T hT
  let S := (let pntMidpoint := (T) + 1 / 2
            ((if (chi) = 1 then
                Complex.im ''
                  (MeromorphicOn.divisor riemannZeta₁
                    (Metric.closedBall ((2 : ℂ) + pntMidpoint * Complex.I) 3)).support
              else
                Complex.im ''
                  (MeromorphicOn.divisor
                    (DirichletCharacter.LFunction (chi).primitiveCharacter)
                    (Metric.closedBall ((2 : ℂ) + pntMidpoint * Complex.I) 6)).support) ∪
               ({pntOrdinate |
                  inducingEulerProduct (chi) ((pntOrdinate : ℂ) * Complex.I) = 0 ∧
                    |pntOrdinate - pntMidpoint| ≤ 1})) ∪
              (fun pntOrdinate : ℝ => -pntOrdinate) ''
                ((if (chi) = 1 then
                    Complex.im ''
                      (MeromorphicOn.divisor riemannZeta₁
                        (Metric.closedBall ((2 : ℂ) + (-pntMidpoint) * Complex.I) 3)).support
                  else
                    Complex.im ''
                      (MeromorphicOn.divisor
                        (DirichletCharacter.LFunction (chi).primitiveCharacter)
                        (Metric.closedBall ((2 : ℂ) + (-pntMidpoint) * Complex.I) 6)).support) ∪
                   ({pntOrdinate |
                      inducingEulerProduct (chi) ((pntOrdinate : ℂ) * Complex.I) = 0 ∧
                        |pntOrdinate - (-pntMidpoint)| ≤ 1})))
  let L := Real.log ((q : ℝ) * (T + 2))
  obtain ⟨T', hT'mem, hclear⟩ :=
    exists_unitInterval_point_away_from_finite S
      (dirichletTwoSidedBadHeights_finite chi T) T
  refine ⟨T', hT'mem, ?_⟩
  intro gamma hgamma
  change gamma ∈ S at hgamma
  change 1 / (((146 * A : ℕ) : ℝ) * L) ≤ |T' - gamma|
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hscale : (4 : ℝ) ≤ (q : ℝ) * (T + 2) := by
    nlinarith [mul_le_mul hq (show (4 : ℝ) ≤ T + 2 by linarith)
      (by norm_num : (0 : ℝ) ≤ 4) (by positivity : (0 : ℝ) ≤ q)]
  have hlogFour : (1 : ℝ) < Real.log 4 := by
    rw [Real.log_four_eq]
    nlinarith [Real.log_two_gt_d9]
  have hLone : (1 : ℝ) ≤ L := by
    have hlogScale : Real.log 4 ≤ L := by
      dsimp [L]
      exact Real.log_le_log (by norm_num) hscale
    exact hlogFour.le.trans hlogScale
  have hcount' : (S.ncard : ℝ) ≤ 72 * (A : ℝ) * L := by
    simpa [S, L] using hcount q chi T hT
  have hAreal : (1 : ℝ) ≤ A := by exact_mod_cast (by omega : 1 ≤ A)
  have hAL : (1 : ℝ) ≤ (A : ℝ) * L := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hAreal) (zero_le_one.trans hLone)]
  have hden' :
      2 * ((S.ncard : ℝ) + 1) ≤ 146 * (A : ℝ) * L := by
    nlinarith
  have hden :
      2 * ((S.ncard : ℝ) + 1) ≤ (((146 * A : ℕ) : ℝ) * L) := by
    simpa using hden'
  exact (one_div_le_one_div_of_le (by positivity) hden).trans
    (hclear gamma hgamma)

end

section
open Function Set

section FixedDiskLogDerivative

noncomputable def selectedDivisor
    (f : ℂ -> ℂ) (c : ℂ) (R : ℝ) : Function.locallyFinsuppWithin
      (closedBall c (2 * R)) ℤ :=
  MeromorphicOn.divisor f (closedBall c (2 * R))

noncomputable def selectedZeroProduct
    (f : ℂ -> ℂ) (c : ℂ) (R : ℝ) : ℂ -> ℂ :=
  ∏ᶠ rho : ℂ, (fun z => z - rho) ^ selectedDivisor f c R rho

noncomputable def selectedRawFactor
    (f : ℂ -> ℂ) (c : ℂ) (R : ℝ) : ℂ -> ℂ :=
  (selectedZeroProduct f c R)⁻¹ * f

noncomputable def selectedRegularFactor
    (f : ℂ -> ℂ) (c : ℂ) (R : ℝ) : ℂ -> ℂ :=
  toMeromorphicNFOn (selectedRawFactor f c R)
    (closedBall c (4 * R))

theorem selectedDivisor_support_finite
    (f : ℂ -> ℂ) (c : ℂ) (R : ℝ) :
    (selectedDivisor f c R).support.Finite :=
  (selectedDivisor f c R).finiteSupport (isCompact_closedBall c (2 * R))

theorem analyticOrderAt_ne_top_on_closedBall
    {f : ℂ -> ℂ} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0)
    {z : ℂ} (hz : z ∈ closedBall c R) :
    analyticOrderAt f z ≠ ⊤ := by
  have hc_mem : c ∈ closedBall c R := mem_closedBall_self hR
  apply hf.analyticOrderAt_ne_top_of_isPreconnected
    (convex_closedBall c R).isPreconnected hc_mem hz
  rw [(hf c hc_mem).analyticOrderAt_eq_zero.mpr hc]
  exact WithTop.zero_ne_top

theorem selectedDivisor_apply_eq_order
    {f : ℂ -> ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0)
    {z : ℂ} (hz : z ∈ closedBall c (2 * R)) :
    selectedDivisor f c R z = (analyticOrderNatAt f z : ℤ) := by
  have hf_inner : AnalyticOnNhd ℂ f (closedBall c (2 * R)) :=
    hf.mono (closedBall_subset_closedBall (by linarith))
  have hfinite := analyticOrderAt_ne_top_on_closedBall (by positivity)
    hf_inner hc hz
  rw [selectedDivisor, MeromorphicOn.AnalyticOnNhd.divisor_apply hf_inner hz,
    ← Nat.cast_analyticOrderNatAt hfinite, ENat.map_natCast, WithTop.untop₀_coe]

theorem selectedDivisor_nonneg
    {f : ℂ -> ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) :
    0 ≤ selectedDivisor f c R :=
  MeromorphicOn.AnalyticOnNhd.divisor_nonneg
    (hf.mono (closedBall_subset_closedBall (by linarith)))

theorem meromorphic_selectedZeroProduct
    (f : ℂ -> ℂ) (c : ℂ) (R : ℝ) :
    Meromorphic (selectedZeroProduct f c R) := by
  simpa [selectedZeroProduct] using
    (Function.FactorizedRational.meromorphicNFOn_univ
      (selectedDivisor f c R)).meromorphicOn

theorem meromorphicOn_selectedRawFactor
    {f : ℂ -> ℂ} {c : ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) :
    MeromorphicOn (selectedRawFactor f c R) (closedBall c (4 * R)) :=
  (meromorphic_selectedZeroProduct f c R).meromorphicOn.inv.mul
    hf.meromorphicOn

theorem meromorphicOrderAt_selectedRawFactor
    {f : ℂ -> ℂ} {c z : ℂ} {R : ℝ}
    (hfz : AnalyticAt ℂ f z) :
    meromorphicOrderAt (selectedRawFactor f c R) z =
      -(selectedDivisor f c R z : WithTop ℤ) +
        (analyticOrderAt f z).map (↑) := by
  rw [selectedRawFactor,
    meromorphicOrderAt_mul
      ((meromorphic_selectedZeroProduct f c R z).inv) hfz.meromorphicAt,
    meromorphicOrderAt_inv,
    selectedZeroProduct,
    Function.FactorizedRational.meromorphicOrderAt_eq
      (selectedDivisor f c R) (selectedDivisor_support_finite f c R),
    hfz.meromorphicOrderAt_eq]

theorem meromorphicOrderAt_selectedRawFactor_eq_zero
    {f : ℂ -> ℂ} {c z : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0)
    (hz : z ∈ closedBall c (2 * R)) :
    meromorphicOrderAt (selectedRawFactor f c R) z = 0 := by
  have hz_outer : z ∈ closedBall c (4 * R) :=
    closedBall_subset_closedBall (by linarith) hz
  have hfinite := analyticOrderAt_ne_top_on_closedBall (by positivity) hf hc hz_outer
  rw [meromorphicOrderAt_selectedRawFactor (hf z hz_outer),
    selectedDivisor_apply_eq_order hR hf hc hz,
    ← Nat.cast_analyticOrderNatAt hfinite, ENat.map_natCast]
  simp

theorem meromorphicOrderAt_selectedRawFactor_nonneg
    {f : ℂ -> ℂ} {c z : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0)
    (hz : z ∈ closedBall c (4 * R)) :
    0 ≤ meromorphicOrderAt (selectedRawFactor f c R) z := by
  by_cases hz_inner : z ∈ closedBall c (2 * R)
  · rw [meromorphicOrderAt_selectedRawFactor_eq_zero hR hf hc hz_inner]
  · have hfinite := analyticOrderAt_ne_top_on_closedBall (by positivity) hf hc hz
    rw [meromorphicOrderAt_selectedRawFactor (hf z hz),
      selectedDivisor, Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz_inner,
      ← Nat.cast_analyticOrderNatAt hfinite, ENat.map_natCast]
    simp only [WithTop.coe_zero, neg_zero, zero_add]
    exact_mod_cast Nat.zero_le (analyticOrderNatAt f z)

theorem analyticOnNhd_selectedRegularFactor
    {f : ℂ -> ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0) :
    AnalyticOnNhd ℂ (selectedRegularFactor f c R) (closedBall c (4 * R)) := by
  intro z hz
  have hraw := meromorphicOn_selectedRawFactor hf
  have hnf := meromorphicNFOn_toMeromorphicNFOn
    (selectedRawFactor f c R) (closedBall c (4 * R)) hz
  unfold selectedRegularFactor
  rw [← hnf.meromorphicOrderAt_nonneg_iff_analyticAt,
    meromorphicOrderAt_toMeromorphicNFOn hraw hz]
  exact meromorphicOrderAt_selectedRawFactor_nonneg hR hf hc hz

theorem selectedRegularFactor_ne_zero
    {f : ℂ -> ℂ} {c z : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0)
    (hz : z ∈ closedBall c (2 * R)) :
    selectedRegularFactor f c R z ≠ 0 := by
  have hz_outer : z ∈ closedBall c (4 * R) :=
    closedBall_subset_closedBall (by linarith) hz
  have hraw := meromorphicOn_selectedRawFactor hf
  have hnf := meromorphicNFOn_toMeromorphicNFOn
    (selectedRawFactor f c R) (closedBall c (4 * R)) hz_outer
  unfold selectedRegularFactor
  rw [← hnf.meromorphicOrderAt_eq_zero_iff,
    meromorphicOrderAt_toMeromorphicNFOn hraw hz_outer]
  exact meromorphicOrderAt_selectedRawFactor_eq_zero hR hf hc hz

theorem selectedZeroProduct_ne_zero_of_divisor_eq_zero
    {f : ℂ -> ℂ} {c z : ℂ} {R : ℝ}
    (hz : selectedDivisor f c R z = 0) :
    selectedZeroProduct f c R z ≠ 0 := by
  simpa [selectedZeroProduct] using
    (Function.FactorizedRational.ne_zero (d := selectedDivisor f c R) hz)

theorem selectedRegularFactor_eq_raw
    {f : ℂ -> ℂ} {c z : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R)))
    (hz : z ∈ closedBall c (4 * R))
    (hPz : selectedZeroProduct f c R z ≠ 0) :
    selectedRegularFactor f c R z = selectedRawFactor f c R z := by
  have hraw := meromorphicOn_selectedRawFactor hf
  have hP_analytic : AnalyticAt ℂ (selectedZeroProduct f c R) z := by
    unfold selectedZeroProduct
    exact Function.FactorizedRational.analyticAt
      (selectedDivisor_nonneg hR hf z)
  have hraw_nf : MeromorphicNFAt (selectedRawFactor f c R) z := by
    apply AnalyticAt.meromorphicNFAt
    unfold selectedRawFactor
    exact (hP_analytic.inv hPz).mul (hf z hz)
  rw [selectedRegularFactor,
    toMeromorphicNFOn_eq_toMeromorphicNFAt hraw hz,
    toMeromorphicNFAt_eq_self.2 hraw_nf]

theorem selectedDivisor_apply_center_eq_zero
    {f : ℂ -> ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0) :
    selectedDivisor f c R c = 0 := by
  rw [selectedDivisor_apply_eq_order hR hf hc (by simp [hR.le])]
  have horder := (hf c (by simp [hR.le])).analyticOrderAt_eq_zero.mpr hc
  simp [analyticOrderNatAt, horder]

theorem selectedDivisor_apply_eq_zero_of_ne_zero
    {f : ℂ -> ℂ} {c z : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0)
    (hz : z ∈ closedBall c (2 * R)) (hfz : f z ≠ 0) :
    selectedDivisor f c R z = 0 := by
  rw [selectedDivisor_apply_eq_order hR hf hc hz]
  have hz_outer : z ∈ closedBall c (4 * R) :=
    closedBall_subset_closedBall (by linarith) hz
  have horder := (hf z hz_outer).analyticOrderAt_eq_zero.mpr hfz
  simp [analyticOrderNatAt, horder]

theorem norm_selectedZeroProduct_center_le_sphere
    {f : ℂ -> ℂ} {c w : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0)
    (hw : w ∈ sphere c (4 * R)) :
    ‖selectedZeroProduct f c R c‖ ≤ ‖selectedZeroProduct f c R w‖ := by
  let D := selectedDivisor f c R
  have hD : D.support.Finite := selectedDivisor_support_finite f c R
  have hmul (x : ℂ) : (fun rho => (x - rho) ^ D rho).mulSupport ⊆ hD.toFinset := by
    intro rho hrho
    apply hD.mem_toFinset.mpr
    intro hzero
    simp [hzero] at hrho
  rw [selectedZeroProduct, Function.FactorizedRational.finprod_eq_fun hD]
  change ‖∏ᶠ rho : ℂ, (c - rho) ^ D rho‖ ≤
    ‖∏ᶠ rho : ℂ, (w - rho) ^ D rho‖
  rw [finprod_eq_prod_of_mulSupport_subset _ (hmul c),
    finprod_eq_prod_of_mulSupport_subset _ (hmul w), norm_prod, norm_prod]
  apply Finset.prod_le_prod₀
  · intro rho hrho
    exact norm_nonneg _
  · intro rho hrho
    have hrho_support : rho ∈ D.support := hD.mem_toFinset.mp hrho
    have hrho_inner : rho ∈ closedBall c (2 * R) := D.supportWithinDomain hrho_support
    have hrho_dist : dist rho c ≤ 2 * R := mem_closedBall.mp hrho_inner
    have hbase : ‖c - rho‖ ≤ ‖w - rho‖ := by
      have htriangle := dist_triangle w rho c
      rw [mem_sphere] at hw
      rw [hw] at htriangle
      calc
        ‖c - rho‖ = dist rho c := by
          rw [dist_eq_norm]
          simpa only [neg_sub] using (norm_neg (c - rho)).symm
        _ ≤ 2 * R := hrho_dist
        _ ≤ dist w rho := by linarith [htriangle, hrho_dist]
        _ = ‖w - rho‖ := dist_eq_norm w rho
    rw [selectedDivisor_apply_eq_order hR hf hc hrho_inner]
    simp only [zpow_natCast, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hbase _

theorem norm_selectedRegularFactor_le_on_outer_sphere
    {f : ℂ -> ℂ} {c w : ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0)
    (hbound : ∀ z ∈ sphere c (4 * R),
      ‖f z‖ ≤ Real.exp M * ‖f c‖)
    (hw : w ∈ sphere c (4 * R)) :
    ‖selectedRegularFactor f c R w‖ ≤
      Real.exp M * ‖selectedRegularFactor f c R c‖ := by
  have hc_outer : c ∈ closedBall c (4 * R) := by simp [hR.le]
  have hw_outer : w ∈ closedBall c (4 * R) := sphere_subset_closedBall hw
  have hw_not_inner : w ∉ closedBall c (2 * R) := by
    intro hw_inner
    have hw_dist := mem_sphere.mp hw
    have hw_inner_dist := mem_closedBall.mp hw_inner
    linarith
  have hDc := selectedDivisor_apply_center_eq_zero hR hf hc
  have hDw : selectedDivisor f c R w = 0 := by
    unfold selectedDivisor
    exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hw_not_inner
  have hPc := selectedZeroProduct_ne_zero_of_divisor_eq_zero hDc
  have hPw := selectedZeroProduct_ne_zero_of_divisor_eq_zero hDw
  rw [selectedRegularFactor_eq_raw hR hf hw_outer hPw,
    selectedRegularFactor_eq_raw hR hf hc_outer hPc]
  simp only [selectedRawFactor, Pi.mul_apply, Pi.inv_apply, norm_mul, norm_inv]
  have hPnorm := norm_selectedZeroProduct_center_le_sphere hR hf hc hw
  have hPinv : ‖selectedZeroProduct f c R w‖⁻¹ ≤
      ‖selectedZeroProduct f c R c‖⁻¹ :=
    (inv_le_inv₀ (norm_pos_iff.mpr hPw) (norm_pos_iff.mpr hPc)).2 hPnorm
  calc
    ‖selectedZeroProduct f c R w‖⁻¹ * ‖f w‖
        ≤ ‖selectedZeroProduct f c R w‖⁻¹ *
            (Real.exp M * ‖f c‖) :=
      mul_le_mul_of_nonneg_left (hbound w hw) (inv_nonneg.mpr (norm_nonneg _))
    _ ≤ ‖selectedZeroProduct f c R c‖⁻¹ *
          (Real.exp M * ‖f c‖) :=
      mul_le_mul_of_nonneg_right hPinv (mul_nonneg (Real.exp_pos M).le (norm_nonneg _))
    _ = Real.exp M *
          (‖selectedZeroProduct f c R c‖⁻¹ * ‖f c‖) := by ring

theorem norm_selectedRegularFactor_le_on_outer_closedBall
    {f : ℂ -> ℂ} {c z : ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0)
    (hbound : ∀ w ∈ sphere c (4 * R),
      ‖f w‖ ≤ Real.exp M * ‖f c‖)
    (hz : z ∈ closedBall c (4 * R)) :
    ‖selectedRegularFactor f c R z‖ ≤
      Real.exp M * ‖selectedRegularFactor f c R c‖ := by
  have h4R : 4 * R ≠ 0 := by positivity
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    ((analyticOnNhd_selectedRegularFactor hR hf hc).differentiableOn.diffContOnCl_ball
      (by rfl))
  · intro w hw
    apply norm_selectedRegularFactor_le_on_outer_sphere hR hf hc hbound
    simpa [frontier_ball c h4R] using hw
  · simpa [closure_ball c h4R] using hz

theorem norm_logDeriv_selectedRegularFactor_le
    {f : ℂ -> ℂ} {c s : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0)
    (hbound : ∀ z ∈ sphere c (4 * R), ‖f z‖ ≤ Real.exp M * ‖f c‖)
    (hs : s ∈ closedBall c R) :
    ‖logDeriv (selectedRegularFactor f c R) s‖ ≤ 16 * M / R := by
  let G := selectedRegularFactor f c R
  have hG : AnalyticOnNhd ℂ G (closedBall c (4 * R)) :=
    analyticOnNhd_selectedRegularFactor hR hf hc
  have hGne {z : ℂ} (hz : z ∈ closedBall c (2 * R)) : G z ≠ 0 :=
    selectedRegularFactor_ne_zero hR hf hc hz
  have hlogDiff : DifferentiableOn ℂ (logDeriv G) (ball c (2 * R)) := by
    intro z hz
    have hz' : z ∈ closedBall c (2 * R) := mem_closedBall.mpr (mem_ball.mp hz).le
    have hz'' : z ∈ closedBall c (4 * R) :=
      closedBall_subset_closedBall (by linarith) hz'
    exact (by
      simpa [logDeriv] using ((hG z hz'').deriv.div (hG z hz'') (hGne hz'))
      : AnalyticAt ℂ (logDeriv G) z).differentiableAt.differentiableWithinAt
  obtain ⟨H, hHc, hH⟩ := hlogDiff.isExactOn_ball.with_val_at c 0
  have hHDiff : DifferentiableOn ℂ H (ball c (2 * R)) :=
    fun z hz => (hH z hz).differentiableAt.differentiableWithinAt
  have hc_ball : c ∈ ball c (2 * R) := mem_ball_self (by positivity)
  have hGDiff : DifferentiableOn ℂ G (ball c (2 * R)) := by
    intro z hz
    exact (hG z (closedBall_subset_closedBall (by linarith)
      (mem_closedBall.mpr (mem_ball.mp hz).le))).differentiableAt.differentiableWithinAt
  have hEDiff : DifferentiableOn ℂ (Complex.exp ∘ H) (ball c (2 * R)) := by
    intro z hz
    exact (Complex.differentiableAt_exp.comp z
      (hH z hz).differentiableAt).differentiableWithinAt
  have hlogEq : EqOn (logDeriv (Complex.exp ∘ H)) (logDeriv G) (ball c (2 * R)) := by
    intro z hz
    rw [logDeriv_comp Complex.differentiableAt_exp (hH z hz).differentiableAt]
    simp only [logDeriv_apply, (Complex.hasDerivAt_exp _).deriv,
      div_self (Complex.exp_ne_zero _), one_mul, (hH z hz).deriv]
  obtain ⟨a, ha, hEq⟩ := (logDeriv_eqOn_iff hEDiff hGDiff isOpen_ball
    (convex_ball c (2 * R)).isPreconnected (fun z hz => hGne
      (mem_closedBall.mpr (mem_ball.mp hz).le))
    (fun z _ => Complex.exp_ne_zero (H z))).mp hlogEq
  have hGc : G c ≠ 0 := hGne (by simp [hR.le])
  have ha_eq : a = (G c)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simpa [hHc, smul_eq_mul] using (hEq hc_ball).symm
  have hHre {z : ℂ} (hz : z ∈ ball c (2 * R)) : (H z).re ≤ M := by
    have hz_outer : z ∈ closedBall c (4 * R) :=
      closedBall_subset_closedBall (by linarith)
        (mem_closedBall.mpr (mem_ball.mp hz).le)
    have hmax := norm_selectedRegularFactor_le_on_outer_closedBall hR hf hc hbound hz_outer
    have hexp : ‖Complex.exp (H z)‖ ≤ Real.exp M := by
      change ‖(Complex.exp ∘ H) z‖ ≤ Real.exp M
      rw [hEq hz, ha_eq]
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
      calc
        ‖G c‖⁻¹ * ‖G z‖ ≤ ‖G c‖⁻¹ * (Real.exp M * ‖G c‖) :=
          mul_le_mul_of_nonneg_left hmax (inv_nonneg.mpr (norm_nonneg _))
        _ = Real.exp M := by field_simp
    rw [Complex.norm_exp] at hexp
    exact Real.exp_le_exp.mp hexp
  have hHbound {w : ℂ} (hw : w ∈ sphere s (R / 2)) : ‖H w‖ ≤ 6 * M := by
    have hws : dist w s = R / 2 := mem_sphere.mp hw
    have hsc : dist s c ≤ R := by simpa [dist_comm] using mem_closedBall.mp hs
    have hwc : ‖w - c‖ ≤ 3 * R / 2 := by
      rw [← dist_eq_norm]
      linarith [dist_triangle w s c]
    have huc : w - c ∈ ball (0 : ℂ) (2 * R) := by
      rw [mem_ball_zero_iff]
      linarith
    have hBC := Complex.borelCaratheodory_zero hM (f := fun u => H (c + u)) (R := 2 * R)
      (by
        intro u hu
        have hcu : c + u ∈ ball c (2 * R) := by
          simpa [mem_ball, dist_eq_norm] using hu
        exact ((hH (c + u) hcu).differentiableAt.comp u
          (by fun_prop)).differentiableWithinAt)
      (by
        intro u hu
        have hcu : c + u ∈ ball c (2 * R) := by
          simpa [mem_ball, dist_eq_norm] using hu
        exact hHre hcu)
      (by positivity) huc (by simpa using hHc)
    have hden : 0 < 2 * R - ‖w - c‖ := by linarith
    calc
      ‖H w‖ = ‖H (c + (w - c))‖ := by ring_nf
      _ ≤ 2 * M * ‖w - c‖ / (2 * R - ‖w - c‖) := hBC
      _ ≤ 6 * M := by
        rw [div_le_iff₀ hden]
        nlinarith [mul_nonneg hM.le (norm_nonneg (w - c))]
  have hclosure : closedBall s (R / 2) ⊆ ball c (2 * R) := by
    intro w hw
    have hws : dist w s ≤ R / 2 := mem_closedBall.mp hw
    have hsc : dist s c ≤ R := by simpa [dist_comm] using mem_closedBall.mp hs
    exact mem_ball.mpr (by linarith [dist_triangle w s c])
  have hCauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by positivity : 0 < R / 2)
    (hHDiff.diffContOnCl_ball hclosure)
    (fun w hw => hHbound hw)
  rw [(hH s (hclosure (mem_closedBall_self (by positivity)))).deriv] at hCauchy
  calc
    ‖logDeriv G s‖ ≤ 6 * M / (R / 2) := hCauchy
    _ ≤ 16 * M / R := by
      field_simp
      nlinarith

theorem logDeriv_factorizedRational_eq_finsum
    {D : ℂ -> ℤ} (hD : D.support.Finite) {s : ℂ} (hs : D s = 0) :
    logDeriv (∏ᶠ rho : ℂ, (fun z => z - rho) ^ D rho) s =
      ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho) := by
  have hmul : (fun rho : ℂ => (fun z : ℂ => z - rho) ^ D rho).mulSupport ⊆
      hD.toFinset := by
    rw [Function.FactorizedRational.mulSupport]
    exact hD.coe_toFinset.ge
  rw [finprod_eq_prod_of_mulSupport_subset _ hmul]
  have hprod : (∏ rho ∈ hD.toFinset, (fun z : ℂ => z - rho) ^ D rho) =
      fun z => ∏ rho ∈ hD.toFinset, (z - rho) ^ D rho := by ext z; simp
  rw [hprod, logDeriv_fun_prod]
  · rw [finsum_eq_sum_of_support_subset]
    · apply Finset.sum_congr rfl
      intro rho _
      rw [logDeriv_fun_zpow (by fun_prop)]
      simp [logDeriv_apply, div_eq_mul_inv]
    · intro rho hrho
      apply hD.mem_toFinset.mpr
      intro hzero
      simp [hzero] at hrho
  · intro rho hrho
    have hrho := Function.mem_support.mp (hD.mem_toFinset.mp hrho)
    exact zpow_ne_zero _ (sub_ne_zero.mpr (fun h => hrho (h ▸ hs)))
  · intro rho hrho
    have hrho := Function.mem_support.mp (hD.mem_toFinset.mp hrho)
    exact (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => z - rho) s).zpow
      (.inl (sub_ne_zero.mpr (fun h => hrho (h ▸ hs))))

theorem logDeriv_selectedRegularFactor_eq_sub_finsum
    {f : ℂ -> ℂ} {c s : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0)
    (hs : s ∈ closedBall c R) (hfs : f s ≠ 0) :
    logDeriv (selectedRegularFactor f c R) s = logDeriv f s -
      ∑ᶠ rho : ℂ, ((selectedDivisor f c R rho : ℤ) : ℂ) / (s - rho) := by
  have hs_inner : s ∈ closedBall c (2 * R) :=
    closedBall_subset_closedBall (by linarith) hs
  have hs_outer : s ∈ closedBall c (4 * R) :=
    closedBall_subset_closedBall (by linarith) hs
  have hDs := selectedDivisor_apply_eq_zero_of_ne_zero hR hf hc hs_inner hfs
  have hPs := selectedZeroProduct_ne_zero_of_divisor_eq_zero hDs
  have hPa : AnalyticAt ℂ (selectedZeroProduct f c R) s := by
    unfold selectedZeroProduct
    exact Function.FactorizedRational.analyticAt (selectedDivisor_nonneg hR hf s)
  have hrawa : AnalyticAt ℂ (selectedRawFactor f c R) s := by
    unfold selectedRawFactor
    exact (hPa.inv hPs).mul (hf s hs_outer)
  have hraw := meromorphicOn_selectedRawFactor hf
  have heq : selectedRegularFactor f c R =ᶠ[nhds s] selectedRawFactor f c R := by
    simpa [selectedRegularFactor, toMeromorphicNFAt_eq_self.2 hrawa.meromorphicNFAt] using
      toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hraw hs_outer
  have hlogeq : logDeriv (selectedRegularFactor f c R) s =
      logDeriv (selectedRawFactor f c R) s := by
    simp only [logDeriv_apply]
    rw [heq.deriv_eq, heq.self_of_nhds]
  rw [hlogeq]
  have hrawfun : selectedRawFactor f c R =
      fun z => f z / selectedZeroProduct f c R z := by
    funext z
    simp [selectedRawFactor, div_eq_mul_inv, mul_comm]
  rw [hrawfun, logDeriv_fun_div s hfs hPs (hf s hs_outer).differentiableAt
    hPa.differentiableAt]
  rw [selectedZeroProduct, logDeriv_factorizedRational_eq_finsum
    (selectedDivisor_support_finite f c R) hDs]

end FixedDiskLogDerivative

theorem norm_logDeriv_sub_divisor_finsum_le
    {f : ℂ → ℂ} {c s : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M)
    (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R)))
    (hc : f c ≠ 0)
    (hbound : ∀ z ∈ sphere c (4 * R),
      ‖f z‖ ≤ Real.exp M * ‖f c‖)
    (hs : s ∈ closedBall c R) (hfs : f s ≠ 0) :
    ‖logDeriv f s - ∑ᶠ rho : ℂ,
      ((MeromorphicOn.divisor f (closedBall c (2 * R))) rho : ℂ) /
        (s - rho)‖ ≤ 16 * M / R := by
  have hid := logDeriv_selectedRegularFactor_eq_sub_finsum hR hf hc hs hfs
  rw [selectedDivisor] at hid
  rw [← hid]
  rcases hM.eq_or_lt with rfl | hM
  · simp only [mul_zero, zero_div]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hεR : 0 < ε * R / 16 := by positivity
    have hb : ∀ z ∈ sphere c (4 * R),
        ‖f z‖ ≤ Real.exp (ε * R / 16) * ‖f c‖ := by
      intro z hz
      exact (hbound z hz).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr hεR.le) (norm_nonneg _))
    have he := norm_logDeriv_selectedRegularFactor_le hR hεR hf hc hb hs
    exact he.trans_eq (by field_simp [hR.ne']; ring)
  · exact norm_logDeriv_selectedRegularFactor_le hR hM hf hc hbound hs

end

section
open Complex

theorem exists_nat_norm_logDeriv_LFunction_sub_radiusSix_divisor_finsum_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q], 1 < q →
        ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ (t : ℝ) (s : ℂ),
            s ∈ closedBall ((2 : ℂ) + t * I) 3 →
              DirichletCharacter.LFunction chi s ≠ 0 →
                ‖logDeriv (DirichletCharacter.LFunction chi) s -
                    ∑ᶠ rho : ℂ,
                      ((MeromorphicOn.divisor
                        (DirichletCharacter.LFunction chi)
                        (closedBall ((2 : ℂ) + t * I) 6)) rho : ℂ) /
                          (s - rho)‖ ≤
                  16 * ((A : ℝ) *
                    Real.log ((q : ℝ) * (|t| + 2))) / 3 := by
  obtain ⟨A, hA, hgrowth⟩ :=
    exists_nat_norm_LFunction_radiusTwelveSphere_le_exp_mul_center
  refine ⟨A, hA, ?_⟩
  intro q _ hq chi hchi t s hs hLs
  let c : ℂ := (2 : ℂ) + t * I
  let B : ℝ := (q : ℝ) * (|t| + 2)
  let M : ℝ := (A : ℝ) * Real.log B
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hT2 : (2 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
  have hB4 : (4 : ℝ) ≤ B := by
    dsimp [B]
    nlinarith
  have hM : 0 ≤ M := by
    exact mul_nonneg (Nat.cast_nonneg A) (Real.log_nonneg (by linarith))
  have hchi_ne : chi ≠ 1 := character_ne_one_of_isPrimitive hq chi hchi
  have hf : AnalyticOnNhd ℂ (DirichletCharacter.LFunction chi)
      (closedBall c (4 * (3 : ℝ))) :=
    fun z _ => (DirichletCharacter.differentiable_LFunction hchi_ne).analyticAt z
  have hc : DirichletCharacter.LFunction chi c ≠ 0 := by
    have hc_re : 1 < c.re := by simp [c]
    rw [DirichletCharacter.LFunction_eq_LSeries chi hc_re]
    exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re chi hc_re
  have hbound : ∀ z ∈ sphere c (4 * (3 : ℝ)),
      ‖DirichletCharacter.LFunction chi z‖ ≤
        Real.exp M * ‖DirichletCharacter.LFunction chi c‖ := by
    intro z hz
    norm_num at hz
    simpa [c, M, B] using
      hgrowth q hq chi hchi t z (by simpa [c] using hz)
  have hfixed := norm_logDeriv_sub_divisor_finsum_le
    (f := DirichletCharacter.LFunction chi) (c := c) (s := s)
    (R := (3 : ℝ)) (M := M) (by norm_num) hM hf hc hbound
    (by simpa [c] using hs) hLs
  rw [show (2 : ℝ) * 3 = 6 by norm_num] at hfixed
  simpa [c, M, B] using hfixed

theorem exists_nat_norm_logDeriv_LFunction_sub_radiusSix_analyticOrder_finsum_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q], 1 < q →
        ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ (t : ℝ) (s : ℂ),
            s ∈ closedBall ((2 : ℂ) + t * I) 3 →
              DirichletCharacter.LFunction chi s ≠ 0 →
                ‖logDeriv (DirichletCharacter.LFunction chi) s -
                    ∑ᶠ rho : ℂ,
                      ((if dist rho ((2 : ℂ) + t * I) ≤ 6 then
                          analyticOrderNatAt
                            (DirichletCharacter.LFunction chi) rho
                        else 0 : ℕ) : ℂ) / (s - rho)‖ ≤
                  16 * ((A : ℝ) *
                    Real.log ((q : ℝ) * (|t| + 2))) / 3 := by
  obtain ⟨A, hA, hbound⟩ :=
    exists_nat_norm_logDeriv_LFunction_sub_radiusSix_divisor_finsum_le
  refine ⟨A, hA, ?_⟩
  intro q _ hq chi hchi t s hs hLs
  rw [← finsum_divisor_LFunction_radiusSix_eq hq chi hchi t s]
  exact hbound q hq chi hchi t s hs hLs

section PrimitiveLFunctionSelectedSubdivisor
theorem radiusSixAnalyticOrder_hasFiniteSupport
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (t : ℝ) :
    Function.HasFiniteSupport fun rho : ℂ =>
      if dist rho ((2 : ℂ) + t * I) ≤ 6 then
        analyticOrderNatAt (DirichletCharacter.LFunction chi) rho
      else 0 := by
  apply (divisor_LFunction_closedBall_support_finite
    (character_ne_one_of_isPrimitive hq chi hchi)
    ((2 : ℂ) + t * I) 6).subset
  intro rho hrho
  rw [Function.mem_support] at hrho ⊢
  rw [divisor_LFunction_radiusSix_apply hq chi hchi t rho]
  exact_mod_cast hrho

end PrimitiveLFunctionSelectedSubdivisor

theorem selected_radiusSix_subdivisor_sum_le_re_analyticOrder_finsum
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (t : ℝ) (s : ℂ) (hs : 1 ≤ s.re) (Z : ℂ →₀ ℕ)
    (hZ : ∀ rho : ℂ,
      Z rho ≤
        if dist rho ((2 : ℂ) + t * I) ≤ 6 then
          analyticOrderNatAt (DirichletCharacter.LFunction chi) rho
        else 0) :
    Z.sum (fun rho m =>
        (m : ℝ) * (((s - rho)⁻¹).re)) ≤
      (∑ᶠ rho : ℂ,
        ((if dist rho ((2 : ℂ) + t * I) ≤ 6 then
            analyticOrderNatAt (DirichletCharacter.LFunction chi) rho
          else 0 : ℕ) : ℂ) / (s - rho)).re := by
  let m : ℂ → ℕ := fun rho =>
    if dist rho ((2 : ℂ) + t * I) ≤ 6 then
      analyticOrderNatAt (DirichletCharacter.LFunction chi) rho
    else 0
  have hm : (Function.support m).Finite :=
    radiusSixAnalyticOrder_hasFiniteSupport hq chi hchi t
  have hZsupport : Z.support ⊆ hm.toFinset := by
    intro rho hrho
    apply hm.mem_toFinset.mpr
    rw [Function.mem_support]
    intro hmrho
    have hZrho : Z rho = 0 :=
      Nat.eq_zero_of_le_zero ((hZ rho).trans_eq hmrho)
    exact Finsupp.mem_support_iff.mp hrho hZrho
  have hfullSupport :
      Function.support (fun rho : ℂ => (m rho : ℂ) / (s - rho)) ⊆
        hm.toFinset := by
    intro rho hrho
    apply hm.mem_toFinset.mpr
    rw [Function.mem_support] at hrho ⊢
    exact fun hmrho => hrho (by simp [hmrho])
  have hfullSum :
      (∑ᶠ rho : ℂ, (m rho : ℂ) / (s - rho)) =
        ∑ rho ∈ hm.toFinset, (m rho : ℂ) / (s - rho) :=
    finsum_eq_sum_of_support_subset
      (fun rho : ℂ => (m rho : ℂ) / (s - rho)) hfullSupport
  rw [Finsupp.sum_of_support_subset Z hZsupport _ (by simp)]
  change (∑ rho ∈ hm.toFinset,
      (Z rho : ℝ) * ((s - rho)⁻¹).re) ≤
    (∑ᶠ rho : ℂ, (m rho : ℂ) / (s - rho)).re
  rw [hfullSum, Complex.re_sum]
  apply Finset.sum_le_sum
  intro rho _
  by_cases hmrho : m rho = 0
  · have hZrho : Z rho = 0 :=
      Nat.eq_zero_of_le_zero ((hZ rho).trans_eq hmrho)
    simp [hZrho, hmrho]
  · have hzero : DirichletCharacter.LFunction chi rho = 0 :=
      apply_eq_zero_of_analyticOrderNatAt_ne_zero (by
        dsimp [m] at hmrho
        split at hmrho
        · exact hmrho
        · exact False.elim (hmrho rfl))
    have hrho : rho.re < 1 :=
      LFunction_zero_re_lt_one_of_isPrimitive hq chi hchi hzero
    have hinv : 0 ≤ ((s - rho)⁻¹).re := by
      rw [Complex.inv_re]
      exact div_nonneg (by simp only [Complex.sub_re]; linarith)
        (Complex.normSq_nonneg _)
    have hcoeff : (Z rho : ℝ) ≤ (m rho : ℝ) := by
      exact_mod_cast hZ rho
    simpa [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_right hcoeff hinv

theorem exists_nat_selected_radiusSix_subdivisor_sum_sub_le_re_logDeriv_LFunction :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q], 1 < q →
        ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ (t sigma : ℝ) (Z : ℂ →₀ ℕ),
            1 ≤ sigma → sigma ≤ 2 →
              DirichletCharacter.LFunction chi
                  ((sigma : ℂ) + t * I) ≠ 0 →
                (∀ rho : ℂ,
                  Z rho ≤
                    if dist rho ((2 : ℂ) + t * I) ≤ 6 then
                      analyticOrderNatAt
                        (DirichletCharacter.LFunction chi) rho
                    else 0) →
                  Z.sum (fun rho m =>
                      (m : ℝ) *
                        ((((sigma : ℂ) + t * I) - rho)⁻¹).re) -
                      16 * ((A : ℝ) *
                        Real.log ((q : ℝ) * (|t| + 2))) / 3 ≤
                    (logDeriv (DirichletCharacter.LFunction chi)
                      ((sigma : ℂ) + t * I)).re := by
  obtain ⟨A, hA, hfixed⟩ :=
    exists_nat_norm_logDeriv_LFunction_sub_radiusSix_analyticOrder_finsum_le
  refine ⟨A, hA, ?_⟩
  intro q _ hq chi hchi t sigma Z hsigma1 hsigma2 hLs hZ
  let s : ℂ := (sigma : ℂ) + t * I
  let E : ℝ :=
    16 * ((A : ℝ) * Real.log ((q : ℝ) * (|t| + 2))) / 3
  let S : ℂ := ∑ᶠ rho : ℂ,
    ((if dist rho ((2 : ℂ) + t * I) ≤ 6 then
        analyticOrderNatAt (DirichletCharacter.LFunction chi) rho
      else 0 : ℕ) : ℂ) / (s - rho)
  have hsball : s ∈ closedBall ((2 : ℂ) + t * I) 3 := by
    rw [mem_closedBall, Complex.dist_eq]
    have hdiff :
        s - ((2 : ℂ) + t * I) = ((sigma - 2 : ℝ) : ℂ) := by
      simp [s]
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hsre : 1 ≤ s.re := by
    simpa [s] using hsigma1
  have hnorm :
      ‖logDeriv (DirichletCharacter.LFunction chi) s - S‖ ≤ E := by
    simpa [S, E] using
      hfixed q hq chi hchi t s hsball (by simpa [s] using hLs)
  have hselected :
      Z.sum (fun rho m =>
        (m : ℝ) * (((s - rho)⁻¹).re)) ≤ S.re := by
    simpa [S] using
      selected_radiusSix_subdivisor_sum_le_re_analyticOrder_finsum
        hq chi hchi t s hsre Z hZ
  have hnormSwap :
      ‖S - logDeriv (DirichletCharacter.LFunction chi) s‖ ≤ E := by
    rw [norm_sub_rev]
    exact hnorm
  have hreal :
      (S - logDeriv (DirichletCharacter.LFunction chi) s).re ≤
        ‖S - logDeriv (DirichletCharacter.LFunction chi) s‖ :=
    Complex.re_le_norm _
  have hresult :
      Z.sum (fun rho m =>
          (m : ℝ) * (((s - rho)⁻¹).re)) - E ≤
        (logDeriv (DirichletCharacter.LFunction chi) s).re := by
    rw [Complex.sub_re] at hreal
    linarith
  simpa [s, E] using hresult

theorem IsPrimitiveNontrivialLFunctionZero.LFunction_eq_zero
    {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q} {rho : ℂ}
    (hrho : (1 < q ∧ chi.IsPrimitive ∧
              DirichletCharacter.completedLFunction chi rho = 0)) :
    DirichletCharacter.LFunction chi rho = 0 := by
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor chi rho
    (.inr (Nat.ne_of_gt hrho.1)), hrho.2.2, zero_div]

theorem IsPrimitiveNontrivialLFunctionZero.re_pos
    {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q} {rho : ℂ}
    (hrho : (1 < q ∧ chi.IsPrimitive ∧
              DirichletCharacter.completedLFunction chi rho = 0)) :
    0 < rho.re := by
  by_contra hrhoRe
  have hchi_ne : chi ≠ 1 :=
    character_ne_one_of_isPrimitive hrho.1 chi hrho.2.1
  have hq0 : (q : ℂ) ≠ 0 := by
    exact_mod_cast NeZero.ne q
  have hroot : DirichletCharacter.rootNumber chi ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [norm_rootNumber_of_isPrimitive chi hrho.2.1]
    exact one_ne_zero
  have hfun := hrho.2.1.completedLFunction_one_sub (1 - rho)
  have hinvzero :
      DirichletCharacter.completedLFunction chi⁻¹ (1 - rho) = 0 := by
    rw [show 1 - (1 - rho) = rho by ring] at hfun
    rw [show 1 - rho - 1 / 2 = 1 / 2 - rho by ring] at hfun
    have hpow : (q : ℂ) ^ ((1 / 2 : ℂ) - rho) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (.inl hq0)
    exact (mul_eq_zero.mp (hfun.symm.trans hrho.2.2)).resolve_left
      (mul_ne_zero hpow hroot)
  have hLzero : DirichletCharacter.LFunction chi⁻¹ (1 - rho) = 0 := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor chi⁻¹
      (1 - rho) (.inr (Nat.ne_of_gt hrho.1)), hinvzero, zero_div]
  exact ((chi⁻¹).LFunction_ne_zero_of_one_le_re
    (.inl (inv_ne_one.mpr hchi_ne)) (by simp; linarith)) hLzero

theorem IsPrimitiveNontrivialLFunctionZero.re_lt_one
    {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q} {rho : ℂ}
    (hrho : (1 < q ∧ chi.IsPrimitive ∧
              DirichletCharacter.completedLFunction chi rho = 0)) :
    rho.re < 1 :=
  LFunction_zero_re_lt_one_of_isPrimitive hrho.1 chi hrho.2.1
    (IsPrimitiveNontrivialLFunctionZero.LFunction_eq_zero hrho)

theorem isPrimitiveNontrivialLFunctionZero_iff
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) (rho : ℂ) :
    (1 < q ∧ chi.IsPrimitive ∧
      DirichletCharacter.completedLFunction chi rho = 0) ↔
      1 < q ∧ chi.IsPrimitive ∧
        DirichletCharacter.LFunction chi rho = 0 ∧
          0 < rho.re ∧ rho.re < 1 := by
  constructor
  · intro hrho
    exact ⟨hrho.1, hrho.2.1, (IsPrimitiveNontrivialLFunctionZero.LFunction_eq_zero hrho),
      (IsPrimitiveNontrivialLFunctionZero.re_pos hrho),
      (IsPrimitiveNontrivialLFunctionZero.re_lt_one hrho)⟩
  · rintro ⟨hq, hchi, hL, hre0, hre1⟩
    refine ⟨hq, hchi, ?_⟩
    have hgamma := gammaFactor_ne_zero_of_re_pos chi hre0
    have hquot :
        DirichletCharacter.completedLFunction chi rho /
            DirichletCharacter.gammaFactor chi rho = 0 :=
      (DirichletCharacter.LFunction_eq_completed_div_gammaFactor chi rho
        (.inr (Nat.ne_of_gt hq))).symm.trans hL
    exact (div_eq_zero_iff.mp hquot).resolve_right hgamma

theorem IsPrimitiveNontrivialLFunctionZero.dist_two_add_mul_I_le_six
    {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q} {rho : ℂ}
    (hrho : (1 < q ∧ chi.IsPrimitive ∧
              DirichletCharacter.completedLFunction chi rho = 0))
    {t : ℝ} (hheight : |rho.im - t| ≤ 1) :
    dist rho ((2 : ℂ) + t * I) ≤ 6 := by
  have hre0 := IsPrimitiveNontrivialLFunctionZero.re_pos hrho
  have hre1 := IsPrimitiveNontrivialLFunctionZero.re_lt_one hrho
  have hre : |rho.re - 2| ≤ (2 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith only [hre0, hre1]
  have hn : ‖rho - ((2 : ℂ) + t * I)‖ ≤ |rho.re - 2| + |rho.im - t| := by
    simpa using Complex.norm_le_abs_re_add_abs_im (rho - ((2 : ℂ) + t * I))
  rw [Complex.dist_eq]
  linarith only [hn, hre, hheight]

theorem selectedPrimitiveNontrivialZeros_le_radiusSix_analyticOrder
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (t : ℝ) (Z : ℂ →₀ ℕ)
    (hZ : ∀ rho ∈ Z.support,
      (1 < q ∧ chi.IsPrimitive ∧
        DirichletCharacter.completedLFunction chi rho = 0) ∧
        |rho.im - t| ≤ 1)
    (hmult : ∀ rho : ℂ,
      Z rho ≤ analyticOrderNatAt
        (DirichletCharacter.LFunction chi) rho) :
    ∀ rho : ℂ,
      Z rho ≤
        if dist rho ((2 : ℂ) + t * I) ≤ 6 then
          analyticOrderNatAt (DirichletCharacter.LFunction chi) rho
        else 0 := by
  intro rho
  by_cases hzero : Z rho = 0
  · simp [hzero]
  · have hmem : rho ∈ Z.support := Finsupp.mem_support_iff.mpr hzero
    have hdisk : dist rho ((2 : ℂ) + t * I) ≤ 6 :=
      IsPrimitiveNontrivialLFunctionZero.dist_two_add_mul_I_le_six
        (hZ rho hmem).1 (hZ rho hmem).2
    rw [ite_eq_left hdisk]
    exact hmult rho

theorem exists_nat_selectedPrimitiveNontrivialZeros_sum_sub_le_re_logDeriv_LFunction :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q], 1 < q →
        ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ (t sigma : ℝ) (Z : ℂ →₀ ℕ),
            1 ≤ sigma → sigma ≤ 2 →
              DirichletCharacter.LFunction chi
                  ((sigma : ℂ) + t * I) ≠ 0 →
                (∀ rho ∈ Z.support,
                  (1 < q ∧ chi.IsPrimitive ∧
                    DirichletCharacter.completedLFunction chi rho = 0) ∧
                    |rho.im - t| ≤ 1) →
                  (∀ rho : ℂ,
                    Z rho ≤ analyticOrderNatAt
                      (DirichletCharacter.LFunction chi) rho) →
                    Z.sum (fun rho m =>
                        (m : ℝ) *
                          ((((sigma : ℂ) + t * I) - rho)⁻¹).re) -
                        16 * ((A : ℝ) *
                          Real.log ((q : ℝ) * (|t| + 2))) / 3 ≤
                      (logDeriv (DirichletCharacter.LFunction chi)
                        ((sigma : ℂ) + t * I)).re := by
  obtain ⟨A, hA, hselected⟩ :=
    exists_nat_selected_radiusSix_subdivisor_sum_sub_le_re_logDeriv_LFunction
  refine ⟨A, hA, ?_⟩
  intro q _ hq chi hchi t sigma Z hsigma1 hsigma2 hLs hZ hmult
  exact hselected q hq chi hchi t sigma Z hsigma1 hsigma2 hLs
    (selectedPrimitiveNontrivialZeros_le_radiusSix_analyticOrder
      chi t Z hZ hmult)

end

section
open Complex Set

section RiemannZetaHeightPole
theorem analyticOnNhd_riemannZeta₁ :
    AnalyticOnNhd ℂ riemannZeta₁ Set.univ :=
  differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ

theorem analyticOrderAt_riemannZeta₁_ne_top (s : ℂ) :
    analyticOrderAt riemannZeta₁ s ≠ ⊤ := by
  rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s
    (fun z => analyticOnNhd_riemannZeta₁ z (mem_univ z))]
  intro hzero
  have hone := congrFun hzero 1
  change riemannZeta₁ 1 = 0 at hone
  rw [riemannZeta₁_one] at hone
  exact one_ne_zero hone

theorem divisor_riemannZeta₁_radiusTwo_apply
    (t : ℝ) (rho : ℂ) :
    MeromorphicOn.divisor riemannZeta₁
        (closedBall ((2 : ℂ) + t * I) 2) rho =
      ((if dist rho ((2 : ℂ) + t * I) ≤ 2 then
          analyticOrderNatAt riemannZeta₁ rho
        else 0 : ℕ) : ℤ) := by
  by_cases hrho : dist rho ((2 : ℂ) + t * I) ≤ 2
  · rw [ite_eq_left hrho, MeromorphicOn.AnalyticOnNhd.divisor_apply
      (analyticOnNhd_riemannZeta₁.mono
        (Set.subset_univ (closedBall ((2 : ℂ) + t * I) 2)))
      (mem_closedBall.mpr hrho)]
    have hfinite := analyticOrderAt_riemannZeta₁_ne_top rho
    rw [← Nat.cast_analyticOrderNatAt hfinite, ENat.map_natCast,
      WithTop.untop₀_coe]
  · rw [ite_eq_right hrho,
      Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _
        (by simpa [mem_closedBall] using hrho)]
    norm_cast

theorem finsum_divisor_riemannZeta₁_radiusTwo_eq
    (t : ℝ) (s : ℂ) :
    (∑ᶠ rho : ℂ,
        ((MeromorphicOn.divisor riemannZeta₁
          (closedBall ((2 : ℂ) + t * I) 2)) rho : ℂ) / (s - rho)) =
      ∑ᶠ rho : ℂ,
        ((if dist rho ((2 : ℂ) + t * I) ≤ 2 then
            analyticOrderNatAt riemannZeta₁ rho
          else 0 : ℕ) : ℂ) / (s - rho) := by
  apply finsum_congr
  intro rho
  rw [divisor_riemannZeta₁_radiusTwo_apply t rho]
  norm_cast

end RiemannZetaHeightPole

theorem radiusTwoAnalyticOrder_hasFiniteSupport (t : ℝ) :
    Function.HasFiniteSupport fun rho : ℂ =>
      if dist rho ((2 : ℂ) + t * I) ≤ 2 then
        analyticOrderNatAt riemannZeta₁ rho
      else 0 := by
  have hfinite :
      (MeromorphicOn.divisor riemannZeta₁
        (closedBall ((2 : ℂ) + t * I) 2)).support.Finite :=
    (MeromorphicOn.divisor riemannZeta₁
      (closedBall ((2 : ℂ) + t * I) 2)).finiteSupport
        (isCompact_closedBall _ _)
  apply hfinite.subset
  intro rho hrho
  rw [Function.mem_support] at hrho ⊢
  rw [divisor_riemannZeta₁_radiusTwo_apply t rho]
  exact_mod_cast hrho

theorem riemannZeta₁_zero_re_lt_one
    {rho : ℂ} (hzero : riemannZeta₁ rho = 0) :
    rho.re < 1 := by
  have hrho1 : rho ≠ 1 := by
    intro h
    subst rho
    rw [riemannZeta₁_one] at hzero
    exact one_ne_zero hzero
  have hzeta : riemannZeta rho = 0 := by
    rw [riemannZeta_eq_inv_sub_mul hrho1, hzero, mul_zero]
  by_contra hrho
  exact (riemannZeta_ne_zero_of_one_le_re (le_of_not_gt hrho)) hzeta

theorem exists_nat_norm_logDeriv_riemannZeta₁_sub_radiusTwo_finsum_le :
    ∃ A : ℕ, 1 ≤ A ∧
      ∀ (t : ℝ) (s : ℂ),
        s ∈ closedBall ((2 : ℂ) + t * I) 1 →
          riemannZeta₁ s ≠ 0 →
            ‖logDeriv riemannZeta₁ s -
                ∑ᶠ rho : ℂ,
                  ((if dist rho ((2 : ℂ) + t * I) ≤ 2 then
                      analyticOrderNatAt riemannZeta₁ rho
                    else 0 : ℕ) : ℂ) / (s - rho)‖ ≤
              16 * (A : ℝ) * Real.log (|t| + 2) := by
  obtain ⟨A, hA, hgrowth⟩ :=
    exists_nat_norm_riemannZeta₁_radiusFourSphere_le_exp_mul_center
  refine ⟨A, hA, ?_⟩
  intro t s hs hfs
  let c : ℂ := (2 : ℂ) + t * I
  let T : ℝ := |t| + 2
  let M : ℝ := (A : ℝ) * Real.log T
  have hT2 : (2 : ℝ) ≤ T := by dsimp [T]; linarith [abs_nonneg t]
  have hM : 0 ≤ M :=
    mul_nonneg (Nat.cast_nonneg A) (Real.log_nonneg (by linarith))
  have hf : AnalyticOnNhd ℂ riemannZeta₁ (closedBall c (4 * (1 : ℝ))) :=
    analyticOnNhd_riemannZeta₁.mono
      (Set.subset_univ (closedBall c (4 * (1 : ℝ))))
  have hc1 : c ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [c] at this
  have hzeta : riemannZeta c ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simp [c])
  have hc : riemannZeta₁ c ≠ 0 := by
    intro hzero
    have hfactor := riemannZeta_eq_inv_sub_mul hc1
    rw [hzero, mul_zero] at hfactor
    exact hzeta hfactor
  have hbound : ∀ z ∈ sphere c (4 * (1 : ℝ)),
      ‖riemannZeta₁ z‖ ≤ Real.exp M * ‖riemannZeta₁ c‖ := by
    intro z hz
    norm_num at hz
    simpa [c, M, T] using
      hgrowth t z (by simpa [c] using hz)
  have hfixed := norm_logDeriv_sub_divisor_finsum_le
    (f := riemannZeta₁) (c := c) (s := s) (R := (1 : ℝ)) (M := M)
    (by norm_num) hM hf hc hbound (by simpa [c] using hs) hfs
  rw [show (2 : ℝ) * 1 = 2 by norm_num,
    finsum_divisor_riemannZeta₁_radiusTwo_eq t s] at hfixed
  simpa [M, T, mul_assoc] using hfixed

theorem neg_logDeriv_riemannZeta_eq_pole_sub_regularized
    (s : ℂ) (hs : 1 ≤ s.re) (hs1 : s ≠ 1) :
    -logDeriv riemannZeta s =
      (s - 1)⁻¹ - logDeriv riemannZeta₁ s := by
  have hzeta : riemannZeta s ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re hs
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hzeta1 : riemannZeta₁ s ≠ 0 := by
    intro hzero
    have hfactor := riemannZeta_eq_inv_sub_mul hs1
    rw [hzero, mul_zero] at hfactor
    exact hzeta hfactor
  rw [logDeriv_apply, logDeriv_apply,
    deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1,
    riemannZeta_eq_inv_sub_mul hs1]
  field_simp [hsub, hzeta1]
  ring

section RiemannZetaHeightPole
theorem radiusTwoAnalyticOrder_finsum_re_nonneg
    (t : ℝ) (s : ℂ) (hs : 1 ≤ s.re) :
    0 ≤ (∑ᶠ rho : ℂ,
      ((if dist rho ((2 : ℂ) + t * I) ≤ 2 then
          analyticOrderNatAt riemannZeta₁ rho
        else 0 : ℕ) : ℂ) / (s - rho)).re := by
  let m : ℂ → ℕ := fun rho =>
    if dist rho ((2 : ℂ) + t * I) ≤ 2 then
      analyticOrderNatAt riemannZeta₁ rho
    else 0
  have hm : (Function.support m).Finite :=
    radiusTwoAnalyticOrder_hasFiniteSupport t
  have hsupport :
      Function.support (fun rho : ℂ => (m rho : ℂ) / (s - rho)) ⊆
        hm.toFinset := by
    intro rho hrho
    apply hm.mem_toFinset.mpr
    rw [Function.mem_support] at hrho ⊢
    exact fun hmrho => hrho (by simp [hmrho])
  rw [finsum_eq_sum_of_support_subset _ hsupport, Complex.re_sum]
  apply Finset.sum_nonneg
  intro rho _
  by_cases hmrho : m rho = 0
  · simp [hmrho]
  · have hzero : riemannZeta₁ rho = 0 :=
      apply_eq_zero_of_analyticOrderNatAt_ne_zero (by
        dsimp [m] at hmrho
        split at hmrho
        · exact hmrho
        · exact False.elim (hmrho rfl))
    have hrho : rho.re < 1 := riemannZeta₁_zero_re_lt_one hzero
    have hinv : 0 ≤ ((s - rho)⁻¹).re := by
      rw [Complex.inv_re]
      exact div_nonneg (by simp only [Complex.sub_re]; linarith)
        (Complex.normSq_nonneg _)
    simpa [div_eq_mul_inv] using
      mul_nonneg (show (0 : ℝ) ≤ m rho by positivity) hinv

end RiemannZetaHeightPole

theorem exists_nat_neg_logDeriv_riemannZeta_re_le_pole_add_log :
    ∃ A : ℕ, 1 ≤ A ∧
      ∀ s : ℂ, 1 ≤ s.re → s.re ≤ 2 → s ≠ 1 →
        (-logDeriv riemannZeta s).re ≤
          ((s - 1)⁻¹).re +
            16 * (A : ℝ) * Real.log (|s.im| + 2) := by
  obtain ⟨A, hA, hfixed⟩ :=
    exists_nat_norm_logDeriv_riemannZeta₁_sub_radiusTwo_finsum_le
  refine ⟨A, hA, ?_⟩
  intro s hs1 hs2 hsne
  let t : ℝ := s.im
  let S : ℂ := ∑ᶠ rho : ℂ,
    ((if dist rho ((2 : ℂ) + t * I) ≤ 2 then
        analyticOrderNatAt riemannZeta₁ rho
      else 0 : ℕ) : ℂ) / (s - rho)
  let E : ℝ := 16 * (A : ℝ) * Real.log (|t| + 2)
  have hsball : s ∈ closedBall ((2 : ℂ) + t * I) 1 := by
    rw [mem_closedBall, Complex.dist_eq]
    have hdiff : s - ((2 : ℂ) + t * I) = ((s.re - 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [t]
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hzeta : riemannZeta s ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re hs1
  have hzeta1 : riemannZeta₁ s ≠ 0 := by
    intro hzero
    have hfactor := riemannZeta_eq_inv_sub_mul hsne
    rw [hzero, mul_zero] at hfactor
    exact hzeta hfactor
  have hnorm : ‖logDeriv riemannZeta₁ s - S‖ ≤ E := by
    simpa [S, E, t] using hfixed t s hsball hzeta1
  have hsum : 0 ≤ S.re := by
    simpa [S] using radiusTwoAnalyticOrder_finsum_re_nonneg t s hs1
  have hswap : ‖S - logDeriv riemannZeta₁ s‖ ≤ E := by
    rw [norm_sub_rev]
    exact hnorm
  have hreal :
      (S - logDeriv riemannZeta₁ s).re ≤
        ‖S - logDeriv riemannZeta₁ s‖ :=
    Complex.re_le_norm _
  have hregular : -(logDeriv riemannZeta₁ s).re ≤ E := by
    rw [Complex.sub_re] at hreal
    linarith
  have hpole := congrArg Complex.re
    (neg_logDeriv_riemannZeta_eq_pole_sub_regularized s hs1 hsne)
  simp only [Complex.sub_re] at hpole
  simpa [E, t] using (show
    (-logDeriv riemannZeta s).re ≤ ((s - 1)⁻¹).re + E by linarith)

end

section
open Complex

theorem selected_radiusTwo_riemannZeta₁_subdivisor_sum_le_re_analyticOrder_finsum
    (t : ℝ) (s : ℂ) (hs : 1 ≤ s.re) (Z : ℂ →₀ ℕ)
    (hZ : ∀ rho : ℂ,
      Z rho ≤
        if dist rho ((2 : ℂ) + t * I) ≤ 2 then
          analyticOrderNatAt riemannZeta₁ rho
        else 0) :
    Z.sum (fun rho m =>
        (m : ℝ) * (((s - rho)⁻¹).re)) ≤
      (∑ᶠ rho : ℂ,
        ((if dist rho ((2 : ℂ) + t * I) ≤ 2 then
            analyticOrderNatAt riemannZeta₁ rho
          else 0 : ℕ) : ℂ) / (s - rho)).re := by
  let m : ℂ → ℕ := fun rho =>
    if dist rho ((2 : ℂ) + t * I) ≤ 2 then
      analyticOrderNatAt riemannZeta₁ rho
    else 0
  have hm : (Function.support m).Finite :=
    radiusTwoAnalyticOrder_hasFiniteSupport t
  have hZsupport : Z.support ⊆ hm.toFinset := by
    intro rho hrho
    apply hm.mem_toFinset.mpr
    rw [Function.mem_support]
    intro hmrho
    have hZrho : Z rho = 0 :=
      Nat.eq_zero_of_le_zero ((hZ rho).trans_eq hmrho)
    exact Finsupp.mem_support_iff.mp hrho hZrho
  have hfullSupport :
      Function.support (fun rho : ℂ => (m rho : ℂ) / (s - rho)) ⊆
        hm.toFinset := by
    intro rho hrho
    apply hm.mem_toFinset.mpr
    rw [Function.mem_support] at hrho ⊢
    exact fun hmrho => hrho (by simp [hmrho])
  have hfullSum :
      (∑ᶠ rho : ℂ, (m rho : ℂ) / (s - rho)) =
        ∑ rho ∈ hm.toFinset, (m rho : ℂ) / (s - rho) :=
    finsum_eq_sum_of_support_subset
      (fun rho : ℂ => (m rho : ℂ) / (s - rho)) hfullSupport
  rw [Finsupp.sum_of_support_subset Z hZsupport _ (by simp)]
  change (∑ rho ∈ hm.toFinset,
      (Z rho : ℝ) * ((s - rho)⁻¹).re) ≤
    (∑ᶠ rho : ℂ, (m rho : ℂ) / (s - rho)).re
  rw [hfullSum, Complex.re_sum]
  apply Finset.sum_le_sum
  intro rho _
  by_cases hmrho : m rho = 0
  · have hZrho : Z rho = 0 :=
      Nat.eq_zero_of_le_zero ((hZ rho).trans_eq hmrho)
    simp [hZrho, hmrho]
  · have hzero : riemannZeta₁ rho = 0 :=
      apply_eq_zero_of_analyticOrderNatAt_ne_zero (by
        dsimp [m] at hmrho
        split at hmrho
        · exact hmrho
        · exact False.elim (hmrho rfl))
    have hrho : rho.re < 1 := riemannZeta₁_zero_re_lt_one hzero
    have hinv : 0 ≤ ((s - rho)⁻¹).re := by
      rw [Complex.inv_re]
      exact div_nonneg (by simp only [Complex.sub_re]; linarith)
        (Complex.normSq_nonneg _)
    have hcoeff : (Z rho : ℝ) ≤ (m rho : ℝ) := by
      exact_mod_cast hZ rho
    simpa [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_right hcoeff hinv

theorem exists_nat_selected_radiusTwo_subdivisor_sum_sub_le_re_logDeriv_riemannZeta₁ :
    ∃ A : ℕ, 1 ≤ A ∧
      ∀ (t sigma : ℝ) (Z : ℂ →₀ ℕ),
        1 ≤ sigma → sigma ≤ 2 →
          riemannZeta₁ ((sigma : ℂ) + t * I) ≠ 0 →
            (∀ rho : ℂ,
              Z rho ≤
                if dist rho ((2 : ℂ) + t * I) ≤ 2 then
                  analyticOrderNatAt riemannZeta₁ rho
                else 0) →
              Z.sum (fun rho m =>
                  (m : ℝ) *
                    ((((sigma : ℂ) + t * I) - rho)⁻¹).re) -
                  16 * (A : ℝ) * Real.log (|t| + 2) ≤
                (logDeriv riemannZeta₁
                  ((sigma : ℂ) + t * I)).re := by
  obtain ⟨A, hA, hfixed⟩ :=
    exists_nat_norm_logDeriv_riemannZeta₁_sub_radiusTwo_finsum_le
  refine ⟨A, hA, ?_⟩
  intro t sigma Z hsigma1 hsigma2 hzs hZ
  let s : ℂ := (sigma : ℂ) + t * I
  let E : ℝ := 16 * (A : ℝ) * Real.log (|t| + 2)
  let S : ℂ := ∑ᶠ rho : ℂ,
    ((if dist rho ((2 : ℂ) + t * I) ≤ 2 then
        analyticOrderNatAt riemannZeta₁ rho
      else 0 : ℕ) : ℂ) / (s - rho)
  have hsball : s ∈ closedBall ((2 : ℂ) + t * I) 1 := by
    rw [mem_closedBall, Complex.dist_eq]
    have hdiff : s - ((2 : ℂ) + t * I) = ((sigma - 2 : ℝ) : ℂ) := by
      simp [s]
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hsre : 1 ≤ s.re := by
    simpa [s] using hsigma1
  have hnorm : ‖logDeriv riemannZeta₁ s - S‖ ≤ E := by
    simpa [S, E, s] using hfixed t s hsball (by simpa [s] using hzs)
  have hselected :
      Z.sum (fun rho m =>
        (m : ℝ) * (((s - rho)⁻¹).re)) ≤ S.re := by
    simpa [S] using
      selected_radiusTwo_riemannZeta₁_subdivisor_sum_le_re_analyticOrder_finsum
        t s hsre Z hZ
  have hnormSwap : ‖S - logDeriv riemannZeta₁ s‖ ≤ E := by
    rw [norm_sub_rev]
    exact hnorm
  have hreal :
      (S - logDeriv riemannZeta₁ s).re ≤
        ‖S - logDeriv riemannZeta₁ s‖ :=
    Complex.re_le_norm _
  have hresult :
      Z.sum (fun rho m =>
          (m : ℝ) * (((s - rho)⁻¹).re)) - E ≤
        (logDeriv riemannZeta₁ s).re := by
    rw [Complex.sub_re] at hreal
    linarith
  simpa [s, E] using hresult

theorem exists_nat_selected_radiusTwo_subdivisor_sum_sub_pole_le_re_logDeriv_riemannZeta :
    ∃ A : ℕ, 1 ≤ A ∧
      ∀ (t sigma : ℝ) (Z : ℂ →₀ ℕ),
        1 < sigma → sigma ≤ 2 →
          (∀ rho : ℂ,
            Z rho ≤
              if dist rho ((2 : ℂ) + t * I) ≤ 2 then
                analyticOrderNatAt riemannZeta₁ rho
              else 0) →
            Z.sum (fun rho m =>
                (m : ℝ) *
                  ((((sigma : ℂ) + t * I) - rho)⁻¹).re) -
                ((((sigma : ℂ) + t * I) - 1)⁻¹).re -
                16 * (A : ℝ) * Real.log (|t| + 2) ≤
              (logDeriv riemannZeta
                ((sigma : ℂ) + t * I)).re := by
  obtain ⟨A, hA, hselected⟩ :=
    exists_nat_selected_radiusTwo_subdivisor_sum_sub_le_re_logDeriv_riemannZeta₁
  refine ⟨A, hA, ?_⟩
  intro t sigma Z hsigma1 hsigma2 hZ
  let s : ℂ := (sigma : ℂ) + t * I
  have hsre : 1 ≤ s.re := by simp [s]; linarith
  have hsne : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [s] at this
    linarith
  have hzeta : riemannZeta s ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re hsre
  have hzeta₁ : riemannZeta₁ s ≠ 0 := by
    intro hzero
    have hfactor := riemannZeta_eq_inv_sub_mul hsne
    rw [hzero, mul_zero] at hfactor
    exact hzeta hfactor
  have hlower := hselected t sigma Z hsigma1.le hsigma2 hzeta₁ hZ
  have hpole := congrArg Complex.re
    (neg_logDeriv_riemannZeta_eq_pole_sub_regularized s hsre hsne)
  simp only [Complex.neg_re, Complex.sub_re] at hpole
  simpa [s] using (show
    Z.sum (fun rho m =>
        (m : ℝ) * (((s - rho)⁻¹).re)) - ((s - 1)⁻¹).re -
          16 * (A : ℝ) * Real.log (|t| + 2) ≤
        (logDeriv riemannZeta s).re by linarith)

end

section
open ArithmeticFunction

theorem norm_neg_logDeriv_LSeries_le_vonMangoldt_tsum
    {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    ‖-logDeriv (LSeries (fun n : ℕ => χ n)) s‖ ≤
      ∑' n : ℕ, vonMangoldt n / (n : ℝ) ^ s.re := by
  rw [logDeriv_apply, ← neg_div,
    ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs]
  let f : ℕ → ℂ :=
    (fun n : ℕ => χ n) * fun n => (vonMangoldt n : ℂ)
  let g : ℕ → ℂ := fun n => (vonMangoldt n : ℂ)
  change ‖LSeries f s‖ ≤ ∑' n : ℕ, vonMangoldt n / (n : ℝ) ^ s.re
  have hf : LSeriesSummable f s := by
    simpa [f] using
      (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs)
  have hg : LSeriesSummable g (s.re : ℂ) := by
    simpa [g] using
      (LSeriesSummable_vonMangoldt (s := (s.re : ℂ)) hs)
  have hcoeff (n : ℕ) : ‖f n‖ ≤ ‖g n‖ := by
    simp only [f, g, Pi.mul_apply, norm_mul]
    exact (mul_le_mul_of_nonneg_right (χ.norm_le_one (n : ZMod N))
      (norm_nonneg _)).trans_eq (one_mul _)
  have hterm (n : ℕ) :
      ‖LSeries.term f s n‖ ≤ ‖LSeries.term g (s.re : ℂ) n‖ := by
    calc
      ‖LSeries.term f s n‖ ≤ ‖LSeries.term g s n‖ :=
        LSeries.norm_term_le s (hcoeff n)
      _ = ‖LSeries.term g (s.re : ℂ) n‖ := by
        simp only [LSeries.norm_term_eq, Complex.ofReal_re]
  calc
    ‖LSeries f s‖ ≤ ∑' n, ‖LSeries.term f s n‖ :=
      norm_tsum_le_tsum_norm hf.norm
    _ ≤ ∑' n, ‖LSeries.term g (s.re : ℂ) n‖ :=
      Summable.tsum_le_tsum hterm hf.norm hg.norm
    _ = ∑' n : ℕ, vonMangoldt n / (n : ℝ) ^ s.re := by
      apply tsum_congr
      intro n
      rw [LSeries.norm_term_eq]
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte, g, Complex.ofReal_re]
        rw [Complex.norm_of_nonneg vonMangoldt_nonneg]

end

section
open ArithmeticFunction Set

theorem ofReal_vonMangoldt_tsum_eq_neg_logDeriv_riemannZeta
    {sigma : ℝ} (hsigma : 1 < sigma) :
    (((∑' n : ℕ,
      ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ sigma) : ℝ) : ℂ) =
      -logDeriv riemannZeta (sigma : ℂ) := by
  rw [logDeriv_apply, ← neg_div,
    ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
      (s := (sigma : ℂ)) (by simpa using hsigma)]
  rw [LSeries, Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n
    simp
  · rw [LSeries.term_of_ne_zero hn]
    push_cast
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n) sigma]
    norm_cast

theorem exists_pos_vonMangoldt_tsum_lt_inv_sub_one_add :
    ∃ C : ℝ, 0 < C ∧ ∀ sigma : ℝ, 1 < sigma → sigma < 2 →
      (∑' n : ℕ,
        ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ sigma) <
        (sigma - 1)⁻¹ + C := by
  have hzeta1 {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
      riemannZeta₁ (x : ℂ) ≠ 0 := by
    by_cases h : x = 1
    · subst x
      simp
    · have hx' : 1 < x := lt_of_le_of_ne hx.1 (Ne.symm h)
      intro hz
      have hzeta := riemannZeta_ne_zero_of_one_lt_re
        (s := (x : ℂ)) (by simpa using hx')
      rw [riemannZeta_eq_inv_sub_mul (by exact_mod_cast h), hz, mul_zero] at hzeta
      exact hzeta rfl
  have hcont : ContinuousOn
      (fun x : ℝ =>
        ‖deriv riemannZeta₁ (x : ℂ) / riemannZeta₁ (x : ℂ)‖)
      (Icc (1 : ℝ) 2) :=
    (ContinuousOn.div
      (differentiable_riemannZeta₁.deriv.continuous.comp
        Complex.continuous_ofReal |>.continuousOn)
      (differentiable_riemannZeta₁.continuous.comp
        Complex.continuous_ofReal |>.continuousOn)
      (fun x hx => hzeta1 hx)).norm
  obtain ⟨c, hc⟩ := bddAbove_def.mp
    (IsCompact.bddAbove_image isCompact_Icc hcont)
  let C : ℝ := max c 0 + 1
  have hC : 0 < C := by
    dsimp [C]
    linarith [le_max_right c 0]
  refine ⟨C, hC, ?_⟩
  intro sigma hsigma hsigma_two
  have hsigma_icc : sigma ∈ Icc (1 : ℝ) 2 :=
    ⟨hsigma.le, hsigma_two.le⟩
  have hresidual :
      ‖deriv riemannZeta₁ (sigma : ℂ) /
          riemannZeta₁ (sigma : ℂ)‖ ≤ max c 0 :=
    (hc _ (mem_image_of_mem _ hsigma_icc)).trans (le_max_left _ _)
  have hzeta1_sigma := hzeta1 hsigma_icc
  have hsigma_ne : (sigma : ℂ) ≠ 1 := by
    exact_mod_cast ne_of_gt hsigma
  have hsub_ne : (sigma : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hsigma_ne
  have hzeta_sigma := riemannZeta_ne_zero_of_one_lt_re
    (s := (sigma : ℂ)) (by simpa using hsigma)
  have hlog :
      deriv riemannZeta (sigma : ℂ) / riemannZeta (sigma : ℂ) =
        -((sigma : ℂ) - 1)⁻¹ +
          deriv riemannZeta₁ (sigma : ℂ) / riemannZeta₁ (sigma : ℂ) := by
    rw [deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hsigma_ne,
      riemannZeta_eq_inv_sub_mul hsigma_ne]
    field_simp
  have hsum_nonneg :
      0 ≤ ∑' n : ℕ, vonMangoldt n / (n : ℝ) ^ sigma :=
    tsum_nonneg fun n => div_nonneg vonMangoldt_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  calc
    (∑' n : ℕ, vonMangoldt n / (n : ℝ) ^ sigma) =
        ‖((∑' n : ℕ, vonMangoldt n / (n : ℝ) ^ sigma : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsum_nonneg]
    _ = ‖-logDeriv riemannZeta (sigma : ℂ)‖ := by
      rw [ofReal_vonMangoldt_tsum_eq_neg_logDeriv_riemannZeta hsigma]
    _ = ‖((sigma : ℂ) - 1)⁻¹ -
          deriv riemannZeta₁ (sigma : ℂ) / riemannZeta₁ (sigma : ℂ)‖ := by
      rw [logDeriv_apply, hlog]
      ring_nf
    _ ≤ ‖((sigma : ℂ) - 1)⁻¹‖ +
          ‖deriv riemannZeta₁ (sigma : ℂ) / riemannZeta₁ (sigma : ℂ)‖ :=
      norm_sub_le _ _
    _ = (sigma - 1)⁻¹ +
          ‖deriv riemannZeta₁ (sigma : ℂ) / riemannZeta₁ (sigma : ℂ)‖ := by
      have hcast : ((sigma : ℂ) - 1)⁻¹ =
          (((sigma - 1)⁻¹ : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (sub_pos.mpr hsigma))]
    _ ≤ (sigma - 1)⁻¹ + max c 0 := add_le_add (le_refl _) hresidual
    _ < (sigma - 1)⁻¹ + C := by
      dsimp [C]
      linarith

theorem exists_pos_neg_logDeriv_riemannZeta_re_lt_inv_sub_one_add :
    ∃ C : ℝ, 0 < C ∧ ∀ sigma : ℝ, 1 < sigma → sigma < 2 →
      (-logDeriv riemannZeta (sigma : ℂ)).re < (sigma - 1)⁻¹ + C := by
  rcases exists_pos_vonMangoldt_tsum_lt_inv_sub_one_add with ⟨C, hC, hbound⟩
  refine ⟨C, hC, ?_⟩
  intro sigma hsigma hsigma_two
  rw [← ofReal_vonMangoldt_tsum_eq_neg_logDeriv_riemannZeta hsigma]
  simpa using hbound sigma hsigma hsigma_two

end

section
open ArithmeticFunction Complex

theorem three_four_one_unit_circle_identity {z : ℂ} (hz : ‖z‖ = 1) :
    3 + 4 * z.re + (z ^ 2).re = 2 * (1 + z.re) ^ 2 := by
  rw [pow_two, Complex.mul_re]
  have hnorm : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := congrArg (fun r : ℝ => r ^ 2) hz
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    simpa [pow_two] using h
  nlinarith

section ThreeFourOne
theorem three_four_one_unit_circle_nonneg {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  rw [three_four_one_unit_circle_identity hz]
  positivity

theorem re_twist_vonMangoldt_term_eq_phase
    {N n : ℕ} (chi : DirichletCharacter ℂ N) (sigma t : ℝ) :
    (LSeries.term
      ((fun m : ℕ => chi m) * fun m => (vonMangoldt m : ℂ))
      ((sigma : ℂ) + I * t) n).re =
      vonMangoldt n * (n : ℝ) ^ (-sigma) *
        (chi n * (n : ℂ) ^ (-(I * t))).re := by
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.term_of_ne_zero hn]
  simp only [Pi.mul_apply]
  rw [div_eq_mul_inv, ← Complex.cpow_neg]
  rw [neg_add, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
    ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, add_zero, sub_zero]
  ring

end ThreeFourOne

theorem three_four_one_character_phase_nonneg
    {N n : ℕ} (chi : DirichletCharacter ℂ N) (hn : n ≠ 0) (t : ℝ) :
    0 ≤ 3 * ((1 : DirichletCharacter ℂ N) n).re +
      4 * (chi n * (n : ℂ) ^ (-(I * t))).re +
      ((chi ^ 2) n * (n : ℂ) ^ (-(I * (2 * t : ℝ)))).re := by
  by_cases hunit : IsUnit (n : ZMod N)
  · let z : ℂ := chi n * (n : ℂ) ^ (-(I * t))
    have hz : ‖z‖ = 1 := by
      dsimp [z]
      rw [norm_mul, ← hunit.unit_spec,
        DirichletCharacter.unit_norm_eq_one chi hunit.unit,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      simp
    have hsquare :
        (chi ^ 2) n * (n : ℂ) ^ (-(I * (2 * t : ℝ))) = z ^ 2 := by
      dsimp [z]
      rw [chi.pow_apply' two_ne_zero]
      rw [show -(I * ((2 * t : ℝ) : ℂ)) = (2 : ℕ) * -(I * t) by
          push_cast
          ring,
        Complex.cpow_nat_mul, mul_pow]
    rw [MulChar.one_apply hunit, hsquare]
    simp only [one_re, mul_one]
    change 0 ≤ 3 + 4 * z.re + (z ^ 2).re
    exact three_four_one_unit_circle_nonneg hz
  · simp [MulChar.map_nonunit, hunit]

theorem summable_vonMangoldt_rpow_mul_character_phase
    {N : ℕ} (chi : DirichletCharacter ℂ N) {sigma : ℝ}
    (hsigma : 1 < sigma) (t : ℝ) :
    Summable fun n : ℕ => vonMangoldt n * (n : ℝ) ^ (-sigma) *
      (chi n * (n : ℂ) ^ (-(I * t))).re := by
  have hs : 1 < ((sigma : ℂ) + I * t).re := by simpa
  refine (Complex.reCLM.summable
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt chi hs)).congr ?_
  intro n
  simpa using re_twist_vonMangoldt_term_eq_phase chi sigma t (n := n)

theorem re_neg_logDeriv_LSeries_eq_phase_tsum
    {N : ℕ} (chi : DirichletCharacter ℂ N) {sigma : ℝ}
    (hsigma : 1 < sigma) (t : ℝ) :
    (-logDeriv (LSeries (fun n : ℕ => chi n))
      ((sigma : ℂ) + I * t)).re =
      ∑' n : ℕ, vonMangoldt n * (n : ℝ) ^ (-sigma) *
        (chi n * (n : ℂ) ^ (-(I * t))).re := by
  have hs : 1 < ((sigma : ℂ) + I * t).re := by simpa
  have hsum := DirichletCharacter.LSeriesSummable_twist_vonMangoldt chi hs
  rw [logDeriv_apply, ← neg_div,
    ← DirichletCharacter.LSeries_twist_vonMangoldt_eq chi hs]
  rw [LSeries, Complex.re_tsum hsum]
  apply tsum_congr
  intro n
  exact re_twist_vonMangoldt_term_eq_phase chi sigma t

theorem three_four_one_neg_logDeriv_LSeries_nonneg
    {N : ℕ} (chi : DirichletCharacter ℂ N) {sigma : ℝ}
    (hsigma : 1 < sigma) (t : ℝ) :
    0 ≤ 3 * (-logDeriv (LSeries (fun n : ℕ =>
        (1 : DirichletCharacter ℂ N) n)) (sigma : ℂ)).re +
      4 * (-logDeriv (LSeries (fun n : ℕ => chi n))
        ((sigma : ℂ) + I * t)).re +
      (-logDeriv (LSeries (fun n : ℕ => (chi ^ 2) n))
        ((sigma : ℂ) + I * (2 * t : ℝ))).re := by
  have hzero := re_neg_logDeriv_LSeries_eq_phase_tsum
    (1 : DirichletCharacter ℂ N) hsigma 0
  have hzero' :
      (-logDeriv (LSeries (fun n : ℕ =>
        (1 : DirichletCharacter ℂ N) n)) (sigma : ℂ)).re =
        ∑' n : ℕ, vonMangoldt n * (n : ℝ) ^ (-sigma) *
          ((1 : DirichletCharacter ℂ N) n *
            (n : ℂ) ^ (-(I * (0 : ℝ)))).re := by
    simpa using hzero
  rw [hzero', re_neg_logDeriv_LSeries_eq_phase_tsum chi hsigma t,
    re_neg_logDeriv_LSeries_eq_phase_tsum (chi ^ 2) hsigma (2 * t)]
  have hsum0 := summable_vonMangoldt_rpow_mul_character_phase
    (1 : DirichletCharacter ℂ N) hsigma 0
  have hsum1 := summable_vonMangoldt_rpow_mul_character_phase chi hsigma t
  have hsum2 := summable_vonMangoldt_rpow_mul_character_phase
    (chi ^ 2) hsigma (2 * t)
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← (hsum0.mul_left 3).tsum_add (hsum1.mul_left 4),
    ← ((hsum0.mul_left 3).add (hsum1.mul_left 4)).tsum_add hsum2]
  refine tsum_nonneg fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  have hweight : 0 ≤ vonMangoldt n * (n : ℝ) ^ (-sigma) :=
    mul_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hphase := three_four_one_character_phase_nonneg chi hn t
  calc
    0 ≤ (vonMangoldt n * (n : ℝ) ^ (-sigma)) *
        (3 * ((1 : DirichletCharacter ℂ N) n).re +
          4 * (chi n * (n : ℂ) ^ (-(I * t))).re +
          ((chi ^ 2) n *
            (n : ℂ) ^ (-(I * (2 * t : ℝ)))).re) :=
      mul_nonneg hweight hphase
    _ = 3 * (vonMangoldt n * (n : ℝ) ^ (-sigma) *
          ((1 : DirichletCharacter ℂ N) n * (n : ℂ) ^ (-(I * 0))).re) +
        4 * (vonMangoldt n * (n : ℝ) ^ (-sigma) *
          (chi n * (n : ℂ) ^ (-(I * t))).re) +
        vonMangoldt n * (n : ℝ) ^ (-sigma) *
          ((chi ^ 2) n *
            (n : ℂ) ^ (-(I * (2 * t : ℝ)))).re := by
      simp
      ring

theorem neg_logDeriv_principal_LSeries_re_le_riemannZeta
    {N : ℕ} {sigma : ℝ} (hsigma : 1 < sigma) :
    (-logDeriv (LSeries (fun n : ℕ =>
      (1 : DirichletCharacter ℂ N) n)) (sigma : ℂ)).re ≤
      (-logDeriv riemannZeta (sigma : ℂ)).re := by
  calc
    (-logDeriv (LSeries (fun n : ℕ =>
        (1 : DirichletCharacter ℂ N) n)) (sigma : ℂ)).re ≤
        ‖-logDeriv (LSeries (fun n : ℕ =>
          (1 : DirichletCharacter ℂ N) n)) (sigma : ℂ)‖ :=
      Complex.re_le_norm _
    _ ≤ ∑' n : ℕ, vonMangoldt n / (n : ℝ) ^ sigma :=
      norm_neg_logDeriv_LSeries_le_vonMangoldt_tsum
        (1 : DirichletCharacter ℂ N) (by simpa using hsigma)
    _ = (-logDeriv riemannZeta (sigma : ℂ)).re := by
      have h := congrArg Complex.re
        (ofReal_vonMangoldt_tsum_eq_neg_logDeriv_riemannZeta hsigma)
      simpa using h

theorem three_four_one_zeta_neg_logDeriv_LSeries_nonneg
    {N : ℕ} (chi : DirichletCharacter ℂ N) {sigma : ℝ}
    (hsigma : 1 < sigma) (t : ℝ) :
    0 ≤ 3 * (-logDeriv riemannZeta (sigma : ℂ)).re +
      4 * (-logDeriv (LSeries (fun n : ℕ => chi n))
        ((sigma : ℂ) + I * t)).re +
      (-logDeriv (LSeries (fun n : ℕ => (chi ^ 2) n))
        ((sigma : ℂ) + I * (2 * t : ℝ))).re := by
  have hpos := three_four_one_neg_logDeriv_LSeries_nonneg chi hsigma t
  have hle := neg_logDeriv_principal_LSeries_re_le_riemannZeta
    (N := N) hsigma
  linarith

theorem neg_logDeriv_LFunction_eq_LSeries
    {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    -logDeriv (DirichletCharacter.LFunction chi) s =
      -logDeriv (LSeries (fun n : ℕ => chi n)) s := by
  rw [logDeriv_apply,
    DirichletCharacter.deriv_LFunction_eq_deriv_LSeries chi hs,
    DirichletCharacter.LFunction_eq_LSeries chi hs, ← logDeriv_apply]

theorem three_four_one_zeta_neg_logDeriv_LFunction_nonneg
    {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N) {sigma : ℝ}
    (hsigma : 1 < sigma) (t : ℝ) :
    0 ≤ 3 * (-logDeriv riemannZeta (sigma : ℂ)).re +
      4 * (-logDeriv (DirichletCharacter.LFunction chi)
        ((sigma : ℂ) + I * t)).re +
      (-logDeriv (DirichletCharacter.LFunction (chi ^ 2))
        ((sigma : ℂ) + I * (2 * t : ℝ))).re := by
  rw [neg_logDeriv_LFunction_eq_LSeries chi (by simpa using hsigma),
    neg_logDeriv_LFunction_eq_LSeries (chi ^ 2) (by simpa using hsigma)]
  exact three_four_one_zeta_neg_logDeriv_LSeries_nonneg chi hsigma t

end

theorem two_le_level_height
    {q : ℕ} [NeZero q] (t : ℝ) :
    (2 : ℝ) ≤ (q : ℝ) * (|t| + 2) := by
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast NeZero.pos q
  have ht : (2 : ℝ) ≤ |t| + 2 := by
    linarith [abs_nonneg t]
  simpa using mul_le_mul hq ht (by norm_num : (0 : ℝ) ≤ 2)
    (zero_le_one.trans hq)

theorem doubled_height_scale_le_sq
    {q : ℕ} [NeZero q] (t : ℝ) :
    (q : ℝ) * (|2 * t| + 2) ≤
      ((q : ℝ) * (|t| + 2)) ^ 2 := by
  let Q : ℝ := (q : ℝ) * (|t| + 2)
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hQ2 : (2 : ℝ) ≤ Q := by
    simpa [Q] using two_le_level_height (q := q) t
  have hfirst : (q : ℝ) * (|2 * t| + 2) ≤ 2 * Q := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp [Q]
    nlinarith
  have hsecond : 2 * Q ≤ Q ^ 2 := by
    have hprod : 0 ≤ Q * (Q - 2) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  exact hfirst.trans hsecond

theorem log_doubled_height_le_two_mul_log
    {q : ℕ} [NeZero q] (t : ℝ) :
    Real.log ((q : ℝ) * (|2 * t| + 2)) ≤
      2 * Real.log ((q : ℝ) * (|t| + 2)) := by
  have hqpos : (0 : ℝ) < q := by
    exact_mod_cast NeZero.pos q
  have hleftpos : (0 : ℝ) < (q : ℝ) * (|2 * t| + 2) :=
    mul_pos hqpos (by linarith [abs_nonneg (2 * t)])
  calc
    Real.log ((q : ℝ) * (|2 * t| + 2)) ≤
        Real.log (((q : ℝ) * (|t| + 2)) ^ 2) :=
      Real.log_le_log hleftpos (doubled_height_scale_le_sq (q := q) t)
    _ = 2 * Real.log ((q : ℝ) * (|t| + 2)) := by
      rw [Real.log_pow]
      norm_num

theorem mul_sub_one_le_inv_one_add_inv_sub
    {m L beta : ℝ} (hm : 2 ≤ m) (hL : 0 < L)
    (hbeta : 1 - 1 / (m ^ 2 * L) ≤ beta) (hbeta_one : beta < 1) :
    (m - 1) * L ≤ (1 + 1 / (m * L) - beta)⁻¹ := by
  have hm0 : 0 < m := by linarith
  have hdelta : 0 < 1 + 1 / (m * L) - beta := by
    have := one_div_pos.mpr (mul_pos hm0 hL)
    linarith
  have hmul : 0 ≤ (m - 1) * L := mul_nonneg (by linarith) hL.le
  rw [inv_eq_one_div, le_div_iff₀ hdelta]
  calc
    _ ≤ (m - 1) * L * (1 / (m * L) + 1 / (m ^ 2 * L)) := by
      gcongr
      linarith
    _ = 1 - 1 / m ^ 2 := by field_simp [hm0.ne', hL.ne']; ring
    _ ≤ 1 := sub_le_self _ (by positivity)

section
open Complex Set

section RiemannZetaZeroFree
theorem riemannZeta_zero_regularized
    {rho : ℂ} (hzero : riemannZeta rho = 0) :
    riemannZeta₁ rho = 0 := by
  have hrho1 : rho ≠ 1 := by
    intro h
    subst rho
    exact riemannZeta_one_ne_zero hzero
  have hfactor := riemannZeta_eq_inv_sub_mul hrho1
  rw [hzero] at hfactor
  exact (mul_eq_zero.mp hfactor.symm).resolve_left
    (inv_ne_zero (sub_ne_zero.mpr hrho1))

theorem analyticOrderAt_riemannZeta₁_ne_top_zeroFree (rho : ℂ) :
    analyticOrderAt riemannZeta₁ rho ≠ ⊤ :=
  analyticOrderAt_riemannZeta₁_ne_top rho

theorem one_le_analyticOrderNatAt_riemannZeta₁_of_zero
    {rho : ℂ} (hzero : riemannZeta₁ rho = 0) :
    1 ≤ analyticOrderNatAt riemannZeta₁ rho := by
  have horder : analyticOrderAt riemannZeta₁ rho ≠ 0 :=
    (differentiable_riemannZeta₁.analyticAt rho).analyticOrderAt_ne_zero.mpr hzero
  have hfinite := analyticOrderAt_riemannZeta₁_ne_top_zeroFree rho
  have hcast : (1 : ℕ∞) ≤ analyticOrderAt riemannZeta₁ rho :=
    Order.one_le_iff_ne_zero.mpr horder
  rw [← Nat.cast_analyticOrderNatAt hfinite] at hcast
  exact_mod_cast hcast

theorem dist_sq_riemannZeta_zero_one
    {rho : ℂ} :
    dist rho 1 ^ 2 = (1 - rho.re) ^ 2 + rho.im ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, sub_zero]
  ring

theorem re_inv_same_height (sigma : ℝ) (rho : ℂ) :
    (((((sigma : ℂ) + rho.im * I) - rho)⁻¹).re) =
      (sigma - rho.re)⁻¹ := by
  have heq : (sigma : ℂ) + rho.im * I - rho = (sigma - rho.re : ℝ) := by
    apply Complex.ext <;> simp
  rw [heq, ← Complex.ofReal_inv, Complex.ofReal_re]

theorem pole_re_le_of_im_ge
    {a gamma delta : ℝ} (ha : 0 ≤ a) (ha_one : a ≤ 1) (hdelta : 0 < delta)
    (hgamma : delta / 2 ≤ |gamma|) :
    (((a : ℂ) + gamma * I)⁻¹).re ≤ 4 / delta ^ 2 := by
  have hsq : delta ^ 2 ≤ 4 * gamma ^ 2 := by
    have := (sq_le_sq₀ (by positivity : 0 ≤ delta / 2) (abs_nonneg gamma)).2 hgamma
    nlinarith [sq_abs gamma]
  have hden : delta ^ 2 / 4 ≤ a ^ 2 + gamma ^ 2 := by nlinarith [sq_nonneg a]
  have hfrac := div_le_div_of_nonneg_left ha (by positivity : 0 < delta ^ 2 / 4) hden
  calc
    _ ≤ a / (delta ^ 2 / 4) := by
      simpa [Complex.inv_re, Complex.normSq_apply, pow_two] using hfrac
    _ ≤ 4 / delta ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right ha_one (sq_nonneg delta)]

end RiemannZetaZeroFree

theorem exists_nat_riemannZeta_zero_re_lt :
    ∃ M : ℕ, 2 ≤ M ∧
      ∀ rho : ℂ,
        riemannZeta rho = 0 →
          rho.re <
            1 - 1 / ((M : ℝ) ^ 2 *
              Real.log (|rho.im| + 2)) := by
  obtain ⟨Aselect, hAselect, hselected⟩ :=
    exists_nat_selected_radiusTwo_subdivisor_sum_sub_pole_le_re_logDeriv_riemannZeta
  obtain ⟨Azeta, hAzeta, hzetaBound⟩ :=
    exists_nat_neg_logDeriv_riemannZeta_re_le_pole_add_log
  have hlogTwo : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hnear : {s : ℂ | riemannZeta s ≠ 0} ∈ nhds (1 : ℂ) := by
    simpa only [Filter.eventually_iff] using
      riemannZeta_eventually_ne_zero_nhds_one
  obtain ⟨delta, hdelta, hdeltaBall⟩ := Metric.mem_nhds_iff.mp hnear
  let d : ℝ := min delta 1
  have hdpos : 0 < d := lt_min hdelta zero_lt_one
  have hdle_one : d ≤ 1 := min_le_right _ _
  have hdle_delta : d ≤ delta := min_le_left _ _
  let P : ℝ := 4 / d ^ 2
  let E : ℝ := 64 * (Aselect : ℝ) +
    80 * (Azeta : ℝ) + 5 * P / Real.log 2
  let B : ℝ := max 2 (max (2 / (d * Real.log 2)) (4 + E))
  obtain ⟨M, hM⟩ := exists_nat_gt B
  let m : ℝ := M
  have hMtwoReal : (2 : ℝ) < m := by
    dsimp [m]
    exact (show (2 : ℝ) ≤ B from le_max_left _ _).trans_lt hM
  have hMtwo : 2 ≤ M := by
    have hcast : (2 : ℝ) ≤ (M : ℝ) := by
      simpa [m] using hMtwoReal.le
    exact_mod_cast hcast
  have hMsmall : 2 / (d * Real.log 2) < m := by
    dsimp [m]
    have hle : 2 / (d * Real.log 2) ≤ B :=
      (le_max_left (2 / (d * Real.log 2)) (4 + E)).trans
        (le_max_right 2 _)
    exact hle.trans_lt hM
  have hMcoef : 4 + E < m := by
    dsimp [m]
    have hle : 4 + E ≤ B :=
      (le_max_right (2 / (d * Real.log 2)) (4 + E)).trans
        (le_max_right 2 _)
    exact hle.trans_lt hM
  refine ⟨M, hMtwo, ?_⟩
  intro rho hzero
  have hregularized : riemannZeta₁ rho = 0 :=
    riemannZeta_zero_regularized hzero
  have hbetaOne : rho.re < 1 :=
    riemannZeta₁_zero_re_lt_one hregularized
  let L : ℝ := Real.log (|rho.im| + 2)
  have hLlog : Real.log 2 ≤ L := by
    dsimp [L]
    exact Real.log_le_log (by positivity) (by linarith [abs_nonneg rho.im])
  have hLpos : 0 < L := hlogTwo.trans_le hLlog
  have hdmLogTwo : 2 < d * m * Real.log 2 := by
    have hprodpos : 0 < d * Real.log 2 := mul_pos hdpos hlogTwo
    have hmul := mul_lt_mul_of_pos_right hMsmall hprodpos
    have hcancel :
        (2 / (d * Real.log 2)) * (d * Real.log 2) = 2 := by
      field_simp [ne_of_gt hprodpos]
    rw [hcancel] at hmul
    nlinarith [hmul]
  have hmLogTwo : 1 < m * Real.log 2 := by
    have hnonneg : 0 ≤ m * Real.log 2 := by positivity
    have hle : d * (m * Real.log 2) ≤ 1 * (m * Real.log 2) :=
      mul_le_mul_of_nonneg_right hdle_one hnonneg
    rw [one_mul] at hle
    nlinarith [hdmLogTwo, hle]
  by_cases hsmall : |rho.im| < d / 2
  · have hdist : d ≤ dist rho (1 : ℂ) := by
      by_contra hnot
      have hltD : dist rho (1 : ℂ) < d := lt_of_not_ge hnot
      have hlt : dist rho (1 : ℂ) < delta :=
        hltD.trans_le hdle_delta
      exact (hdeltaBall (by simpa [Metric.mem_ball] using hlt)) hzero
    have hdistNonneg : 0 ≤ dist rho (1 : ℂ) := dist_nonneg
    have hdistSq : d ^ 2 ≤ dist rho (1 : ℂ) ^ 2 :=
      (sq_le_sq₀ (by positivity) hdistNonneg).2 hdist
    have hgap : d / 2 < 1 - rho.re := by
      have himsq : rho.im ^ 2 < (d / 2) ^ 2 := by
        simpa [sq_abs] using
          ((sq_lt_sq₀ (abs_nonneg rho.im) (by positivity)).2 hsmall)
      rw [dist_sq_riemannZeta_zero_one] at hdistSq
      nlinarith
    have hden : 0 < (m : ℝ) ^ 2 * Real.log (|rho.im| + 2) := by
      positivity
    have hrecip :
        1 / (m ^ 2 * Real.log (|rho.im| + 2)) < d / 2 := by
      have hlog : Real.log 2 ≤ Real.log (|rho.im| + 2) := hLlog
      have hmul : 2 < d * (m ^ 2 * Real.log (|rho.im| + 2)) := by
        have hmone : 1 ≤ m := by linarith
        have hmsq : m ≤ m ^ 2 := by nlinarith
        have hml : m * Real.log 2 ≤ m ^ 2 *
            Real.log (|rho.im| + 2) := by
          have hfirst : m * Real.log 2 ≤ m *
              Real.log (|rho.im| + 2) :=
            mul_le_mul_of_nonneg_left hlog (zero_le_one.trans hmone)
          have hsecond : m * Real.log (|rho.im| + 2) ≤
              m ^ 2 * Real.log (|rho.im| + 2) :=
            mul_le_mul_of_nonneg_right hmsq hLpos.le
          exact hfirst.trans hsecond
        have hprod : d * m * Real.log 2 ≤
            d * (m ^ 2 * Real.log (|rho.im| + 2)) := by
          simpa [mul_assoc] using
            (mul_le_mul_of_nonneg_left hml hdpos.le)
        exact hdmLogTwo.trans_le hprod
      have hpos : 0 < d * (m ^ 2 * Real.log (|rho.im| + 2)) := by positivity
      apply (div_lt_iff₀ hden).2
      nlinarith
    have hgap' :
        1 / (m ^ 2 * Real.log (|rho.im| + 2)) < 1 - rho.re :=
      hrecip.trans hgap
    dsimp [m] at hgap'
    linarith
  · have hlarge : d / 2 ≤ |rho.im| := le_of_not_gt hsmall
    let a : ℝ := 1 / (m * L)
    let sigma : ℝ := 1 + a
    have hmpos : 0 < m := by linarith
    have hmLpos : 0 < m * L := mul_pos hmpos hLpos
    have hmLone : 1 < m * L :=
      hmLogTwo.trans_le (mul_le_mul_of_nonneg_left hLlog hmpos.le)
    have haPos : 0 < a := by
      dsimp [a]
      exact one_div_pos.mpr hmLpos
    have haLtOne : a < 1 := by
      dsimp [a]
      rw [one_div]
      exact (inv_lt_one₀ hmLpos).2 hmLone
    have hsigmaOne : 1 < sigma := by
      dsimp [sigma]
      linarith
    have hsigmaTwo : sigma < 2 := by
      dsimp [sigma]
      linarith
    by_contra hcontra
    have hbeta : 1 - 1 / (m ^ 2 * L) ≤ rho.re := by
      simpa [m, L] using le_of_not_gt hcontra
    have hreciprocal :
        (m - 1) * L ≤ (sigma - rho.re)⁻¹ := by
      simpa [sigma, a] using mul_sub_one_le_inv_one_add_inv_sub
        (m := m) (L := L) (beta := rho.re) hMtwoReal.le hLpos
          hbeta hbetaOne
    have hmSqLone : 1 < m ^ 2 * L := by
      have hprod : 0 < (m - 1) * (m * L - 1) :=
        mul_pos (by linarith) (by linarith)
      nlinarith
    have hbetaPos : 0 < rho.re := by
      have hinv : 1 / (m ^ 2 * L) < 1 := by
        rw [one_div]
        exact (inv_lt_one₀ (by positivity)).2 hmSqLone
      linarith
    let Z : ℂ →₀ ℕ := Finsupp.single rho 1
    have horder : 1 ≤ analyticOrderNatAt riemannZeta₁ rho :=
      one_le_analyticOrderNatAt_riemannZeta₁_of_zero hregularized
    have hdistCenter :
        dist rho ((2 : ℂ) + rho.im * I) ≤ 2 := by
      have heq :
          dist rho ((2 : ℂ) + rho.im * I) = |rho.re - 2| := by
        rw [Complex.dist_eq]
        have hdiff : rho - ((2 : ℂ) + rho.im * I) =
            ((rho.re - 2 : ℝ) : ℂ) := by
          apply Complex.ext <;> simp
        rw [hdiff, norm_real, Real.norm_eq_abs]
      rw [heq, abs_of_nonpos (by linarith)]
      linarith
    have hZmult :
        ∀ z : ℂ,
          Z z ≤ if dist z ((2 : ℂ) + rho.im * I) ≤ 2 then
            analyticOrderNatAt riemannZeta₁ z else 0 := by
      intro z
      by_cases hz : z = rho
      · subst z
        rw [ite_eq_left hdistCenter]
        simpa [Z] using horder
      · simp [Z, hz]
    have hselectedRaw := hselected rho.im sigma Z
      hsigmaOne hsigmaTwo.le hZmult
    have hZsum :
        Z.sum (fun z n =>
          (n : ℝ) *
            (((((sigma : ℂ) + rho.im * I) - z)⁻¹).re)) =
          (sigma - rho.re)⁻¹ := by
      calc
        _ = ((1 : ℕ) : ℝ) *
            (((((sigma : ℂ) + rho.im * I) - rho)⁻¹).re) := by
          dsimp [Z]
          exact Finsupp.sum_single_index (a := rho) (b := 1)
            (h := fun (z : ℂ) (n : ℕ) =>
              (n : ℝ) *
                (((((sigma : ℂ) + rho.im * I) - z)⁻¹).re))
            (by norm_num)
        _ = (sigma - rho.re)⁻¹ := by
          rw [Nat.cast_one, one_mul, re_inv_same_height]
    let sOne : ℂ := (sigma : ℂ) + rho.im * I
    have hsOneSub : sOne - 1 = (a : ℂ) + rho.im * I := by
      apply Complex.ext <;> simp [sOne, sigma]
    have hpoleOne : ((sOne - 1)⁻¹).re ≤ P := by
      rw [hsOneSub]
      dsimp [P]
      exact pole_re_le_of_im_ge haPos.le haLtOne.le hdpos hlarge
    change Z.sum (fun z n =>
        (n : ℝ) * (((((sigma : ℂ) + rho.im * I) - z)⁻¹).re)) -
        ((sOne - 1)⁻¹).re - 16 * (Aselect : ℝ) * L ≤
      (logDeriv riemannZeta sOne).re at hselectedRaw
    rw [hZsum] at hselectedRaw
    have hmiddle :
        (-logDeriv riemannZeta sOne).re ≤
          P - (sigma - rho.re)⁻¹ + 16 * (Aselect : ℝ) * L := by
      simp only [Complex.neg_re]
      linarith
    have hpoleSigma : (sigma - 1)⁻¹ = m * L := by
      have heq : sigma - 1 = (m * L)⁻¹ := by
        dsimp [sigma, a]
        rw [one_div]
        ring
      rw [heq, inv_inv]
    have hrealRaw := hzetaBound (sigma : ℂ)
      (by simpa using hsigmaOne.le) (by simpa using hsigmaTwo.le)
      (by exact_mod_cast ne_of_gt hsigmaOne)
    have hsubSigma : (sigma : ℂ) - 1 = ((sigma - 1 : ℝ) : ℂ) := by
      norm_cast
    rw [hsubSigma, ← Complex.ofReal_inv, Complex.ofReal_re] at hrealRaw
    simp only [Complex.ofReal_im, abs_zero, zero_add] at hrealRaw
    rw [hpoleSigma] at hrealRaw
    have hreal :
        (-logDeriv riemannZeta (sigma : ℂ)).re ≤
          m * L + 16 * (Azeta : ℝ) * L := by
      have herror := mul_le_mul_of_nonneg_left hLlog
        (by positivity : 0 ≤ 16 * (Azeta : ℝ))
      linarith
    let sTwo : ℂ := (sigma : ℂ) + (2 * rho.im : ℝ) * I
    have hsTwoSub : sTwo - 1 = (a : ℂ) + (2 * rho.im : ℝ) * I := by
      apply Complex.ext <;> simp [sTwo, sigma]
    have hlargeTwo : d / 2 ≤ |2 * rho.im| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [abs_nonneg rho.im]
    have hpoleTwo : ((sTwo - 1)⁻¹).re ≤ P := by
      rw [hsTwoSub]
      dsimp [P]
      exact pole_re_le_of_im_ge haPos.le haLtOne.le hdpos hlargeTwo
    have hsTwoNe : sTwo ≠ 1 := by
      intro heq
      have hre := congrArg Complex.re heq
      simp [sTwo] at hre
      linarith
    have hdoubleRaw := hzetaBound sTwo
      (by simpa [sTwo] using hsigmaOne.le)
      (by simpa [sTwo] using hsigmaTwo.le) hsTwoNe
    have hdoubleLog :
        Real.log (|2 * rho.im| + 2) ≤ 2 * L := by
      simpa [L] using
        log_doubled_height_le_two_mul_log (q := 1) rho.im
    have hdouble :
        (-logDeriv riemannZeta sTwo).re ≤
          P + 32 * (Azeta : ℝ) * L := by
      have hsTwoIm : sTwo.im = 2 * rho.im := by simp [sTwo]
      rw [hsTwoIm] at hdoubleRaw
      have herror := mul_le_mul_of_nonneg_left hdoubleLog
        (by positivity : 0 ≤ 16 * (Azeta : ℝ))
      calc
        _ ≤ P + (16 * (Azeta : ℝ)) * (2 * L) :=
          hdoubleRaw.trans (add_le_add hpoleTwo herror)
        _ = _ := by ring
    have hphase := three_four_one_zeta_neg_logDeriv_LFunction_nonneg
      (1 : DirichletCharacter ℂ 1) hsigmaOne rho.im
    simp only [DirichletCharacter.LFunction_modOne_eq] at hphase
    have hevalOne :
        (sigma : ℂ) + I * rho.im = sOne := by
      dsimp [sOne]
      ring
    have hevalTwo :
        (sigma : ℂ) + I * (2 * rho.im : ℝ) = sTwo := by
      dsimp [sTwo]
      ring
    rw [hevalOne, hevalTwo] at hphase
    have hupper :
        4 * (sigma - rho.re)⁻¹ ≤
          3 * m * L +
            (64 * (Aselect : ℝ) + 80 * (Azeta : ℝ)) * L + 5 * P := by
      nlinarith only [hphase, hreal, hmiddle, hdouble]
    have hPnonneg : 0 ≤ P := by
      dsimp [P]
      positivity
    have hPabsorb :
        5 * P ≤ (5 * P / Real.log 2) * L := by
      calc
        5 * P = (5 * P / Real.log 2) * Real.log 2 := by
          field_simp [hlogTwo.ne']
        _ ≤ (5 * P / Real.log 2) * L :=
          mul_le_mul_of_nonneg_left hLlog (by positivity)
    have hupperE :
        4 * (sigma - rho.re)⁻¹ ≤ 3 * m * L + E * L := by
      dsimp [E]
      nlinarith only [hupper, hPabsorb]
    have hlower := mul_le_mul_of_nonneg_left hreciprocal
      (by norm_num : (0 : ℝ) ≤ 4)
    have hineq : 4 * ((m - 1) * L) ≤ 3 * m * L + E * L :=
      hlower.trans hupperE
    have hcoef : 0 < m - 4 - E := by
      linarith only [hMcoef]
    have hmargin : 0 < (m - 4 - E) * L := mul_pos hcoef hLpos
    nlinarith only [hineq, hmargin]

end

section
open Complex

section PrincipalLFunctionZeroTransport
theorem norm_natCast_cpow_neg_lt_one
    (p : ℕ) (hp : p.Prime) (s : ℂ) (hs : 0 < s.re) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos hs)

theorem principalEulerFactor_ne_zero_of_re_pos
    (p : ℕ) (hp : p.Prime) (s : ℂ) (hs : 0 < s.re) :
    (1 : ℂ) - (p : ℂ) ^ (-s) ≠ 0 := by
  intro hzero
  have hpow : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hzero).symm
  have hnorm := norm_natCast_cpow_neg_lt_one p hp s hs
  rw [hpow, norm_one] at hnorm
  exact (lt_irrefl 1) hnorm

theorem principalEulerProduct_ne_zero_of_re_pos
    (q : ℕ) (s : ℂ) (hs : 0 < s.re) :
    (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact principalEulerFactor_ne_zero_of_re_pos p
    (Nat.prime_of_mem_primeFactors hp) s hs

end PrincipalLFunctionZeroTransport

theorem principal_LFunction_eq_zero_iff_riemannZeta_eq_zero_of_re_pos_of_ne_one
    {q : ℕ} [NeZero q] {rho : ℂ}
    (hrho : 0 < rho.re) (hrho_one : rho ≠ 1) :
    DirichletCharacter.LFunction
        (1 : DirichletCharacter ℂ q) rho = 0 ↔
      riemannZeta rho = 0 := by
  have hproduct :
      (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-rho))) ≠ 0 :=
    principalEulerProduct_ne_zero_of_re_pos q rho hrho
  change DirichletCharacter.LFunctionTrivChar q rho = 0 ↔ _
  rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hrho_one,
    mul_eq_zero]
  simp only [hproduct, false_or]

theorem exists_nat_principal_LFunction_openStrip_zero_re_lt :
    ∃ M : ℕ, 2 ≤ M ∧
      ∀ (q : ℕ) [NeZero q] (rho : ℂ),
        0 < rho.re → rho.re < 1 →
          DirichletCharacter.LFunction
              (1 : DirichletCharacter ℂ q) rho = 0 →
            rho.re <
              1 - 1 / ((M : ℝ) ^ 2 *
                Real.log (|rho.im| + 2)) := by
  obtain ⟨M, hM, hzeta⟩ := exists_nat_riemannZeta_zero_re_lt
  refine ⟨M, hM, ?_⟩
  intro q _ rho hrho0 hrho1 hzero
  have hrho_one : rho ≠ 1 := by
    intro hrho
    have hre := congrArg Complex.re hrho
    norm_num at hre
    linarith
  exact hzeta rho
    ((principal_LFunction_eq_zero_iff_riemannZeta_eq_zero_of_re_pos_of_ne_one
      hrho0 hrho_one).mp hzero)

end

section
open Complex Set

section DirichletGoodHeightZeroCoverage
local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi

end DirichletGoodHeightZeroCoverage
end

section
open Complex Set

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi

section DirichletGoodHeightZeroCoverage
theorem gammaFactor_ne_zero_of_im_ne_zero
    {q : ℕ} (chi : DirichletCharacter ℂ q) {rho : ℂ}
    (him : rho.im ≠ 0) :
    DirichletCharacter.gammaFactor chi rho ≠ 0 := by
  rcases chi.even_or_odd with heven | hodd
  · rw [heven.gammaFactor_def, ne_eq, Gammaℝ_eq_zero_iff, not_exists]
    intro n hn
    have himEq := congrArg Complex.im hn
    norm_num at himEq
    exact him himEq
  · rw [hodd.gammaFactor_def, ne_eq, Gammaℝ_eq_zero_iff, not_exists]
    intro n hn
    have himEq := congrArg Complex.im hn
    norm_num at himEq
    exact him himEq

theorem primitive_LFunction_zero_re_pos_of_im_ne_zero
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    {rho : ℂ} (him : rho.im ≠ 0)
    (hzero : DirichletCharacter.LFunction chi rho = 0) :
    0 < rho.re := by
  by_contra hre
  have hre0 : rho.re ≤ 0 := le_of_not_gt hre
  have hrho0 : rho ≠ 0 := by
    intro hrho
    apply him
    rw [hrho]
    rfl
  have hrho1 : rho ≠ 1 := by
    intro hrho
    apply him
    rw [hrho]
    rfl
  have hgamma : DirichletCharacter.gammaFactor chi rho ≠ 0 :=
    gammaFactor_ne_zero_of_im_ne_zero chi him
  have hcompleted :
      DirichletCharacter.completedLFunction chi rho = 0 := by
    have hquot := DirichletCharacter.LFunction_eq_completed_div_gammaFactor
      chi rho (.inl hrho0)
    rw [hzero] at hquot
    exact (div_eq_zero_iff.mp hquot.symm).resolve_right hgamma
  have hfun := hchi.completedLFunction_one_sub (1 - rho)
  have hbase : (q : ℂ) ^ ((1 - rho) - 1 / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))
  have hroot : DirichletCharacter.rootNumber chi ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [norm_rootNumber_of_isPrimitive chi hchi]
    exact one_ne_zero
  have hreflectedCompleted :
      DirichletCharacter.completedLFunction chi⁻¹ (1 - rho) = 0 := by
    rw [show 1 - (1 - rho) = rho by ring, hcompleted] at hfun
    exact (mul_eq_zero.mp hfun.symm).resolve_left (mul_ne_zero hbase hroot)
  have hreflectedL :
      DirichletCharacter.LFunction chi⁻¹ (1 - rho) = 0 := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor chi⁻¹
      (1 - rho) (.inl (sub_ne_zero.mpr (Ne.symm hrho1))),
      hreflectedCompleted, zero_div]
  have hreflectedGuard : chi⁻¹ ≠ 1 ∨ (1 - rho) ≠ 1 := by
    refine .inr ?_
    intro h
    apply hrho0
    linear_combination -h
  exact (chi⁻¹).LFunction_ne_zero_of_one_le_re hreflectedGuard
    (by simp; linarith) hreflectedL

theorem LFunction_zero_re_lt_one_of_im_ne_zero
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) {rho : ℂ}
    (him : rho.im ≠ 0)
    (hzero : DirichletCharacter.LFunction chi rho = 0) :
    rho.re < 1 := by
  by_contra hre
  have hguard : chi ≠ 1 ∨ rho ≠ 1 := by
    refine .inr ?_
    intro hrho
    apply him
    rw [hrho]
    rfl
  exact chi.LFunction_ne_zero_of_one_le_re hguard (le_of_not_gt hre) hzero

theorem isPrimitiveNontrivialLFunctionZero_of_nonreal_zero
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    {rho : ℂ} (him : rho.im ≠ 0)
    (hzero : DirichletCharacter.LFunction chi rho = 0) :
    (1 < q ∧ chi.IsPrimitive ∧
      DirichletCharacter.completedLFunction chi rho = 0) := by
  refine ⟨hq, hchi, ?_⟩
  have hgamma : DirichletCharacter.gammaFactor chi rho ≠ 0 :=
    gammaFactor_ne_zero_of_im_ne_zero chi him
  have hquot := DirichletCharacter.LFunction_eq_completed_div_gammaFactor
    chi rho (.inr (Nat.ne_of_gt hq))
  rw [hzero] at hquot
  exact (div_eq_zero_iff.mp hquot.symm).resolve_right hgamma

theorem mem_support_divisor_riemannZetaOne_of_zero
    {U : Set ℂ} {rho : ℂ} (hrhoU : rho ∈ U)
    (hzero : riemannZeta₁ rho = 0) :
    rho ∈ (MeromorphicOn.divisor riemannZeta₁ U).support := by
  have hA : AnalyticOnNhd ℂ riemannZeta₁ U :=
    fun z _ => differentiable_riemannZeta₁.analyticAt z
  have htop : analyticOrderAt riemannZeta₁ rho ≠ ⊤ := by
    rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero rho
      (fun z => differentiable_riemannZeta₁.analyticAt z)]
    intro hzeroFunction
    have hone := congrFun hzeroFunction 1
    rw [riemannZeta₁_one] at hone
    exact one_ne_zero hone
  rw [Function.mem_support,
    MeromorphicOn.AnalyticOnNhd.divisor_apply hA hrhoU]
  lift analyticOrderAt riemannZeta₁ rho to ℕ using htop with n hn
  simp only [ENat.map_natCast, WithTop.untop₀_coe]
  have horder : analyticOrderAt riemannZeta₁ rho ≠ 0 :=
    (differentiable_riemannZeta₁.analyticAt rho
      |>.analyticOrderAt_ne_zero).mpr hzero
  rw [← hn] at horder
  exact_mod_cast horder

theorem riemannZetaOne_eq_zero_of_riemannZeta_eq_zero
    {rho : ℂ} (hzero : riemannZeta rho = 0) :
    riemannZeta₁ rho = 0 :=
  riemannZeta_zero_regularized hzero

theorem mem_closedBall_three_of_openStrip_of_localHeight
    {rho : ℂ} {t : ℝ}
    (hre0 : 0 < rho.re) (hre1 : rho.re < 1)
    (hheight : |rho.im - t| ≤ 1) :
    rho ∈ closedBall ((2 : ℂ) + t * I) 3 := by
  have hre : |rho.re - 2| ≤ (2 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith only [hre0, hre1]
  have hn : ‖rho - ((2 : ℂ) + t * I)‖ ≤ |rho.re - 2| + |rho.im - t| := by
    simpa using Complex.norm_le_abs_re_add_abs_im (rho - ((2 : ℂ) + t * I))
  apply Metric.mem_closedBall.mpr
  rw [Complex.dist_eq]
  linarith only [hn, hre, hheight]

end DirichletGoodHeightZeroCoverage
end

section
open Complex Set

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
noncomputable local instance (q : ℕ) : DecidableEq (DirichletCharacter ℂ q) :=
  characterDecidableEq q

section DirichletGoodHeightZeroCoverage
theorem im_mem_dirichletLocalBadOrdinates_of_LFunction_eq_zero
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) {rho : ℂ} (t : ℝ)
    (hguard : rho ≠ 1 ∨ chi ≠ 1)
    (hzero : DirichletCharacter.LFunction chi rho = 0)
    (him : rho.im ≠ 0) (hheight : |rho.im - t| ≤ 1) :
    rho.im ∈ ((if (chi) = 1 then
                 Complex.im ''
                   (MeromorphicOn.divisor riemannZeta₁
                     (closedBall ((2 : ℂ) + (t) * I) 3)).support
               else
                 Complex.im ''
                   (MeromorphicOn.divisor
                     (DirichletCharacter.LFunction (chi).primitiveCharacter)
                     (closedBall ((2 : ℂ) + (t) * I) 6)).support) ∪
                ({pntOrdinate |
                   inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                     |pntOrdinate - (t)| ≤ 1})) := by
  have hzeroOriginal := hzero
  rw [LFunction_eq_inducingPrimitive_mul_inducingEulerProduct chi
    hguard.symm] at hzero
  rcases mul_eq_zero.mp hzero with hbase | hproduct
  · apply Set.mem_union_left
    split_ifs with hchi
    · subst chi
      refine ⟨rho, ?_, rfl⟩
      have hre0 := primitive_LFunction_zero_re_pos_of_im_ne_zero
        (1 : DirichletCharacter ℂ q).primitiveCharacter
          (1 : DirichletCharacter ℂ q).primitiveCharacter_isPrimitive him hbase
      have hre1 := LFunction_zero_re_lt_one_of_im_ne_zero
        (1 : DirichletCharacter ℂ q).primitiveCharacter him hbase
      apply mem_support_divisor_riemannZetaOne_of_zero
        (mem_closedBall_three_of_openStrip_of_localHeight hre0 hre1 hheight)
      apply riemannZetaOne_eq_zero_of_riemannZeta_eq_zero
      exact (principal_LFunction_eq_zero_iff_riemannZeta_eq_zero_of_re_pos_of_ne_one
        hre0 (by
          intro hrho
          apply him
          rw [hrho]
          rfl)).mp hzeroOriginal
    · refine ⟨rho, ?_, rfl⟩
      have hprimitiveNe : chi.primitiveCharacter ≠ 1 := by
        intro hp
        apply hchi
        rw [← chi.changeLevel_primitiveCharacter, hp]
        exact DirichletCharacter.changeLevel_one chi.conductor_dvd_level
      have hd : 1 < chi.conductor := by
        have hd0 := chi.conductor_ne_zero
        have hd1 : chi.conductor ≠ 1 := by
          intro hd
          exact hchi (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hd)
        omega
      have hnontrivial :=
        isPrimitiveNontrivialLFunctionZero_of_nonreal_zero
          hd chi.primitiveCharacter chi.primitiveCharacter_isPrimitive him hbase
      apply (mem_support_divisor_LFunction_iff hprimitiveNe ?_).2 hbase
      exact mem_closedBall.mpr
        (IsPrimitiveNontrivialLFunctionZero.dist_two_add_mul_I_le_six
          hnontrivial hheight)
  · apply Set.mem_union_right
    refine ⟨?_, hheight⟩
    have hre := re_eq_zero_of_inducingEulerProduct_eq_zero chi hproduct
    have hrho : rho = (rho.im : ℂ) * I := by
      apply Complex.ext
      · simp [hre]
      · simp
    rw [hrho] at hproduct
    exact hproduct

end DirichletGoodHeightZeroCoverage
end

section
open Complex Set

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
noncomputable local instance (q : ℕ) : DecidableEq (DirichletCharacter ℂ q) :=
  characterDecidableEq q
theorem guardedLFunctionZero_twoSidedBadHeights_coverage
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (T : ℝ) (hT : 2 ≤ T) {rho : ℂ}
    (hguard : rho ≠ 1 ∨ chi ≠ 1)
    (hzero : DirichletCharacter.LFunction chi rho = 0) :
    (|rho.im - (T + 1 / 2)| ≤ 1 →
      rho.im ∈ (let pntMidpoint := (T) + 1 / 2
                ((if (chi) = 1 then
                    Complex.im ''
                      (MeromorphicOn.divisor riemannZeta₁
                        (closedBall ((2 : ℂ) + pntMidpoint * I) 3)).support
                  else
                    Complex.im ''
                      (MeromorphicOn.divisor
                        (DirichletCharacter.LFunction (chi).primitiveCharacter)
                        (closedBall ((2 : ℂ) + pntMidpoint * I) 6)).support) ∪
                   ({pntOrdinate |
                      inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                        |pntOrdinate - pntMidpoint| ≤ 1})) ∪
                  (fun pntOrdinate : ℝ => -pntOrdinate) ''
                    ((if (chi) = 1 then
                        Complex.im ''
                          (MeromorphicOn.divisor riemannZeta₁
                            (closedBall ((2 : ℂ) + (-pntMidpoint) * I) 3)).support
                      else
                        Complex.im ''
                          (MeromorphicOn.divisor
                            (DirichletCharacter.LFunction (chi).primitiveCharacter)
                            (closedBall ((2 : ℂ) + (-pntMidpoint) * I) 6)).support) ∪
                       ({pntOrdinate |
                          inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                            |pntOrdinate - (-pntMidpoint)| ≤ 1})))) ∧
    (|rho.im + (T + 1 / 2)| ≤ 1 →
      -rho.im ∈ (let pntMidpoint := (T) + 1 / 2
                 ((if (chi) = 1 then
                     Complex.im ''
                       (MeromorphicOn.divisor riemannZeta₁
                         (closedBall ((2 : ℂ) + pntMidpoint * I) 3)).support
                   else
                     Complex.im ''
                       (MeromorphicOn.divisor
                         (DirichletCharacter.LFunction (chi).primitiveCharacter)
                         (closedBall ((2 : ℂ) + pntMidpoint * I) 6)).support) ∪
                    ({pntOrdinate |
                       inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                         |pntOrdinate - pntMidpoint| ≤ 1})) ∪
                   (fun pntOrdinate : ℝ => -pntOrdinate) ''
                     ((if (chi) = 1 then
                         Complex.im ''
                           (MeromorphicOn.divisor riemannZeta₁
                             (closedBall ((2 : ℂ) + (-pntMidpoint) * I) 3)).support
                       else
                         Complex.im ''
                           (MeromorphicOn.divisor
                             (DirichletCharacter.LFunction (chi).primitiveCharacter)
                             (closedBall ((2 : ℂ) + (-pntMidpoint) * I) 6)).support) ∪
                        ({pntOrdinate |
                           inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                             |pntOrdinate - (-pntMidpoint)| ≤ 1})))) := by
  constructor
  · intro hheight
    have him : rho.im ≠ 0 := by
      intro him
      rw [him, zero_sub, abs_neg,
        abs_of_nonneg (by linarith [hT])] at hheight
      linarith [hT]
    apply Set.mem_union_left
    exact im_mem_dirichletLocalBadOrdinates_of_LFunction_eq_zero
      chi (T + 1 / 2) hguard hzero him hheight
  · intro hheight
    have him : rho.im ≠ 0 := by
      intro him
      rw [him, zero_add, abs_of_nonneg (by linarith [hT])] at hheight
      linarith [hT]
    apply Set.mem_union_right
    refine ⟨rho.im, ?_, rfl⟩
    have hwindow : |rho.im - (-(T + 1 / 2))| ≤ 1 := by
      simpa only [sub_neg_eq_add] using hheight
    have h :=
      im_mem_dirichletLocalBadOrdinates_of_LFunction_eq_zero
        chi (-(T + 1 / 2)) hguard hzero him hwindow
    rw [Complex.ofReal_neg] at h
    exact h

theorem exists_nat_guardedLFunctionZero_twoSided_clearance :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q) (T : ℝ),
          2 ≤ T →
            ∃ T' : ℝ, T' ∈ Icc T (T + 1) ∧
              ∀ rho : ℂ,
                (rho ≠ 1 ∨ chi ≠ 1) →
                  DirichletCharacter.LFunction chi rho = 0 →
                    (1 / ((C : ℝ) *
                        Real.log ((q : ℝ) * (T + 2))) ≤
                      |T' - rho.im|) ∧
                    (1 / ((C : ℝ) *
                        Real.log ((q : ℝ) * (T + 2))) ≤
                      |T' + rho.im|) := by
  obtain ⟨C, hC, hselect⟩ :=
    exists_nat_dirichletTwoSidedBadHeights_clearance
  refine ⟨C, hC, ?_⟩
  intro q _ chi T hT
  obtain ⟨T', hT', hclear⟩ := hselect q chi T hT
  refine ⟨T', hT', ?_⟩
  let L := Real.log ((q : ℝ) * (T + 2))
  let delta := 1 / ((C : ℝ) * L)
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hscale : (4 : ℝ) ≤ (q : ℝ) * (T + 2) := by
    nlinarith [mul_le_mul hq (show (4 : ℝ) ≤ T + 2 by linarith)
      (by norm_num : (0 : ℝ) ≤ 4) (by positivity : (0 : ℝ) ≤ q)]
  have hlogFour : (1 : ℝ) < Real.log 4 := by
    rw [Real.log_four_eq]
    nlinarith [Real.log_two_gt_d9]
  have hLone : (1 : ℝ) ≤ L := by
    have hlogScale : Real.log 4 ≤ L := by
      dsimp [L]
      exact Real.log_le_log (by norm_num) hscale
    exact hlogFour.le.trans hlogScale
  have hCreal : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hden : (2 : ℝ) ≤ (C : ℝ) * L := by
    nlinarith [mul_le_mul hCreal hLone (by norm_num : (0 : ℝ) ≤ 1)
      (by positivity : (0 : ℝ) ≤ C)]
  have hdeltaHalf : delta ≤ 1 / 2 := by
    dsimp [delta]
    exact one_div_le_one_div_of_le (by norm_num) hden
  intro rho hguard hzero
  constructor
  · by_contra hdistance
    have hlt : |T' - rho.im| < delta := lt_of_not_ge hdistance
    have hmid : |T' - (T + 1 / 2)| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith [hT'.1, hT'.2]
    have hheight : |rho.im - (T + 1 / 2)| ≤ 1 := by
      have htri : |rho.im - (T + 1 / 2)| ≤
          |rho.im - T'| + |T' - (T + 1 / 2)| := by
        calc
          |rho.im - (T + 1 / 2)| =
              |(rho.im - T') + (T' - (T + 1 / 2))| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      have hlt' : |rho.im - T'| < 1 / 2 := by
        have := hlt.trans_le hdeltaHalf
        simpa only [abs_sub_comm] using this
      linarith
    have hbad : rho.im ∈ (let pntMidpoint := (T) + 1 / 2
                          ((if (chi) = 1 then
                              Complex.im ''
                                (MeromorphicOn.divisor riemannZeta₁
                                  (closedBall ((2 : ℂ) + pntMidpoint * I) 3)).support
                            else
                              Complex.im ''
                                (MeromorphicOn.divisor
                                  (DirichletCharacter.LFunction (chi).primitiveCharacter)
                                  (closedBall ((2 : ℂ) + pntMidpoint * I) 6)).support) ∪
                             ({pntOrdinate |
                                inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                                  |pntOrdinate - pntMidpoint| ≤ 1})) ∪
                            (fun pntOrdinate : ℝ => -pntOrdinate) ''
                              ((if (chi) = 1 then
                                  Complex.im ''
                                    (MeromorphicOn.divisor riemannZeta₁
                                      (closedBall ((2 : ℂ) + (-pntMidpoint) * I) 3)).support
                                else
                                  Complex.im ''
                                    (MeromorphicOn.divisor
                                      (DirichletCharacter.LFunction (chi).primitiveCharacter)
                                      (closedBall ((2 : ℂ) + (-pntMidpoint) * I) 6)).support) ∪
                                 ({pntOrdinate |
                                    inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                                      |pntOrdinate - (-pntMidpoint)| ≤ 1}))) :=
      (guardedLFunctionZero_twoSidedBadHeights_coverage
        chi T hT hguard hzero).1 hheight
    exact (not_lt_of_ge (by simpa [delta, L] using hclear rho.im hbad)) hlt
  · by_contra hdistance
    have hlt : |T' + rho.im| < delta := lt_of_not_ge hdistance
    have hmid : |(T + 1 / 2) - T'| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith [hT'.1, hT'.2]
    have hheight : |rho.im + (T + 1 / 2)| ≤ 1 := by
      have htri : |rho.im + (T + 1 / 2)| ≤
          |rho.im + T'| + |(T + 1 / 2) - T'| := by
        calc
          |rho.im + (T + 1 / 2)| =
              |(rho.im + T') + ((T + 1 / 2) - T')| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      have hlt' : |rho.im + T'| < 1 / 2 := by
        have := hlt.trans_le hdeltaHalf
        simpa only [add_comm] using this
      linarith
    have hbad : -rho.im ∈ (let pntMidpoint := (T) + 1 / 2
                           ((if (chi) = 1 then
                               Complex.im ''
                                 (MeromorphicOn.divisor riemannZeta₁
                                   (closedBall ((2 : ℂ) + pntMidpoint * I) 3)).support
                             else
                               Complex.im ''
                                 (MeromorphicOn.divisor
                                   (DirichletCharacter.LFunction (chi).primitiveCharacter)
                                   (closedBall ((2 : ℂ) + pntMidpoint * I) 6)).support) ∪
                              ({pntOrdinate |
                                 inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                                   |pntOrdinate - pntMidpoint| ≤ 1})) ∪
                             (fun pntOrdinate : ℝ => -pntOrdinate) ''
                               ((if (chi) = 1 then
                                   Complex.im ''
                                     (MeromorphicOn.divisor riemannZeta₁
                                       (closedBall ((2 : ℂ) + (-pntMidpoint) * I) 3)).support
                                 else
                                   Complex.im ''
                                     (MeromorphicOn.divisor
                                       (DirichletCharacter.LFunction (chi).primitiveCharacter)
                                       (closedBall ((2 : ℂ) + (-pntMidpoint) * I) 6)).support) ∪
                                  ({pntOrdinate |
                                     inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                                       |pntOrdinate - (-pntMidpoint)| ≤ 1}))) :=
      (guardedLFunctionZero_twoSidedBadHeights_coverage
        chi T hT hguard hzero).2 hheight
    exact (not_lt_of_ge (by
      simpa only [sub_neg_eq_add, delta, L] using hclear (-rho.im) hbad)) hlt

end

section
open Complex Set

theorem
    dirichletExplicitFormulaCandidateSingularities_subset_interior_of_clearance
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    {x T U : ℝ} (N C : ℕ)
    (hx : 1 < x) (hT : 2 ≤ T) (hU : U ∈ Set.Icc T (T + 1))
    (hC : 2 ≤ C)
    (hclear : ∀ rho : ℂ,
      (rho ≠ 1 ∨ chi ≠ 1) →
        DirichletCharacter.LFunction chi rho = 0 →
          (1 / ((C : ℝ) * Real.log ((q : ℝ) * (T + 2))) ≤
              |U - rho.im|) ∧
          (1 / ((C : ℝ) * Real.log ((q : ℝ) * (T + 2))) ≤
              |U + rho.im|)) :
    ({pntCandidate |
      pntCandidate ∈ Complex.Rectangle
        ((((-(N : ℝ) - 1 / 2 : ℝ) : ℂ) - U * Complex.I))
        ((((1 + 1 / Real.log x : ℝ) : ℂ) + U * Complex.I)) ∧
       (((chi) = 1 ∧ pntCandidate = 1) ∨
         ((pntCandidate ≠ 1 ∨ (chi) ≠ 1) ∧
           DirichletCharacter.LFunction (chi) pntCandidate = 0))}) ⊆
      interior (Complex.Rectangle
        (((-(N : ℝ) - 1 / 2 : ℝ) : ℂ) - U * Complex.I)
        (((1 + 1 / Real.log x : ℝ) : ℂ) + U * Complex.I)) := by
  have hUpos : 0 < U := by linarith [hT, hU.1]
  have himEdges : -U ≤ U := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hreEdges : -(N : ℝ) - 1 / 2 ≤ 1 + 1 / Real.log x := by
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith [one_div_pos.mpr hlogx]
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hscale : (1 : ℝ) < (q : ℝ) * (T + 2) := by
    have hq0 : (0 : ℝ) ≤ q := zero_le_one.trans hq
    nlinarith [mul_le_mul hq (show (4 : ℝ) ≤ T + 2 by linarith)
      (by norm_num : (0 : ℝ) ≤ 4) hq0]
  have hlogScale : 0 < Real.log ((q : ℝ) * (T + 2)) :=
    Real.log_pos hscale
  have hCreal : (0 : ℝ) < C := by exact_mod_cast (by omega : 0 < C)
  have hdelta :
      0 < 1 / ((C : ℝ) * Real.log ((q : ℝ) * (T + 2))) :=
    one_div_pos.mpr (mul_pos hCreal hlogScale)
  intro rho hrho
  rw [mem_dirichletExplicitFormulaCandidateSingularities_iff] at hrho
  have hrect := hrho.1
  rw [Complex.Rectangle, Complex.mem_reProdIm] at hrect
  norm_num at hrect
  have hreEdges' : -(N : ℝ) - 1 / 2 ≤ 1 + (Real.log x)⁻¹ := by
    simpa only [one_div] using hreEdges
  rw [uIcc_of_le hreEdges', uIcc_of_le himEdges] at hrect
  have hrealNe : rho.re ≠ -(N : ℝ) - 1 / 2 ∧
      rho.re ≠ 1 + 1 / Real.log x := by
    rcases hrho.2 with hpole | hzero
    · rcases hpole with ⟨_, rfl⟩
      constructor
      · have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        norm_num
        linarith
      · intro h
        have hinv : 0 < 1 / Real.log x := one_div_pos.mpr hlogx
        change (1 : ℝ) = 1 + 1 / Real.log x at h
        linarith
    · have hvert := LFunction_ne_zero_on_dirichletExplicitFormulaVerticalEdges
          chi x hx N rho.im
      constructor
      · intro hre
        apply hvert.1
        have hrhoEq :
            (((-(N : ℝ) - 1 / 2 : ℝ) : ℂ) + rho.im * I) = rho := by
          apply Complex.ext
          · simpa using hre.symm
          · simp
        rw [hrhoEq]
        exact hzero.2
      · intro hre
        apply hvert.2
        have hrhoEq :
            (((1 + 1 / Real.log x : ℝ) : ℂ) + rho.im * I) = rho := by
          apply Complex.ext
          · simpa using hre.symm
          · simp
        rw [hrhoEq]
        exact hzero.2
  have himNe : rho.im ≠ -U ∧ rho.im ≠ U := by
    rcases hrho.2 with hpole | hzero
    · rcases hpole with ⟨_, rfl⟩
      constructor <;> norm_num <;> linarith
    · have hc := hclear rho hzero.1 hzero.2
      constructor
      · intro him
        rw [him, add_neg_cancel, abs_zero] at hc
        linarith [hc.2]
      · intro him
        rw [him, sub_self, abs_zero] at hc
        linarith [hc.1]
  have hright : rho.re ≤ 1 + 1 / Real.log x := by
    simpa only [one_div] using hrect.1.2
  have hcoordinates :
      rho.re ∈ Ioo (-(N : ℝ) - 1 / 2) (1 + 1 / Real.log x) ∧
        rho.im ∈ Ioo (-U) U :=
    ⟨⟨lt_of_le_of_ne hrect.1.1 hrealNe.1.symm,
        lt_of_le_of_ne hright hrealNe.2⟩,
      ⟨lt_of_le_of_ne hrect.2.1 himNe.1.symm,
        lt_of_le_of_ne hrect.2.2 himNe.2⟩⟩
  rw [Complex.Rectangle, Complex.interior_reProdIm]
  norm_num
  rw [uIcc_of_le hreEdges', uIcc_of_le himEdges,
    interior_Icc, interior_Icc, Complex.mem_reProdIm]
  simpa only [one_div] using hcoordinates

theorem norm_finsum_intCast_div_sub_le
    (D : ℂ → ℤ) (hfinite : D.support.Finite) (hnonneg : 0 ≤ D)
    {s : ℂ} {delta : ℝ} (hdelta : 0 < delta)
    (hsep : ∀ rho ∈ D.support, delta ≤ ‖s - rho‖) :
    ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
      ((∑ᶠ rho : ℂ, D rho : ℤ) : ℝ) / delta := by
  classical
  have hsupp : Function.support (fun rho : ℂ => (D rho : ℂ) / (s - rho)) ⊆
      hfinite.toFinset := by
    intro rho h
    apply hfinite.mem_toFinset.mpr
    exact fun hzero => (div_ne_zero_iff.mp h).1 (by simp [hzero])
  rw [finsum_eq_sum_of_support_subset _ hsupp, finsum_eq_sum D hfinite,
    Int.cast_sum, Finset.sum_div]
  refine norm_sum_le_of_le _ fun rho hrho => ?_
  have hD : (0 : ℝ) ≤ D rho := by exact_mod_cast hnonneg rho
  rw [norm_div, Complex.norm_intCast, abs_of_nonneg hD]
  exact div_le_div_of_nonneg_left hD hdelta (hsep rho (hfinite.mem_toFinset.mp hrho))

end

section
open Set

noncomputable def dirichletExplicitFormulaKernel (x : ℝ) (rho : ℂ) : ℂ :=
  dslope (fun s : ℂ => Complex.exp (s * (Real.log x : ℂ))) 0 rho

@[simp]
theorem dirichletExplicitFormulaKernel_zero (x : ℝ) :
    dirichletExplicitFormulaKernel x 0 = (Real.log x : ℂ) := by
  rw [dirichletExplicitFormulaKernel, dslope_same]
  rw [Complex.exp_eq_exp_ℂ]
  change deriv (fun s : ℂ => NormedSpace.exp (s • (Real.log x : ℂ))) 0 = _
  rw [(hasDerivAt_exp_smul_const (Real.log x : ℂ) (0 : ℂ)).deriv]
  simp

theorem mul_dirichletExplicitFormulaKernel (x : ℝ) (rho : ℂ) :
    rho * dirichletExplicitFormulaKernel x rho =
      Complex.exp (rho * (Real.log x : ℂ)) - 1 := by
  simpa [dirichletExplicitFormulaKernel, smul_eq_mul] using
    (sub_smul_dslope
      (fun s : ℂ => Complex.exp (s * (Real.log x : ℂ))) (0 : ℂ) rho)

theorem dirichletExplicitFormulaKernel_eq_cpow_sub_one_div
    {x : ℝ} (hx : 0 < x) {rho : ℂ} (hrho : rho ≠ 0) :
    dirichletExplicitFormulaKernel x rho =
      ((x : ℂ) ^ rho - 1) / rho := by
  rw [dirichletExplicitFormulaKernel, dslope_of_ne _ hrho]
  simp only [slope, sub_zero, vsub_eq_sub, smul_eq_mul]
  rw [zero_mul, Complex.exp_zero]
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')]
  rw [← Complex.ofReal_log hx.le, div_eq_mul_inv]
  ring_nf

theorem differentiable_dirichletExplicitFormulaKernel (x : ℝ) :
    Differentiable ℂ (dirichletExplicitFormulaKernel x) := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).2 <| by
    rw [Complex.exp_eq_exp_ℂ]
    simpa only [smul_eq_mul] using
      (differentiable_exp_smul_const ℂ (Real.log x : ℂ)).differentiableOn

end

section
open Set

section LocalLogarithmicResidue
theorem logDeriv_sub_pow_mul
    {rho z : ℂ} {g : ℂ -> ℂ} (m : ℕ)
    (hz : z ≠ rho) (hg0 : g z ≠ 0) (hg : DifferentiableAt ℂ g z) :
    logDeriv (fun w : ℂ => (w - rho) ^ m * g w) z =
      (m : ℂ) / (z - rho) + logDeriv g z := by
  rw [logDeriv_fun_mul (f := fun w : ℂ => (w - rho) ^ m) (g := g) z
    (pow_ne_zero m (sub_ne_zero.mpr hz)) hg0 (by fun_prop) hg,
    logDeriv_fun_pow (by fun_prop)]
  simp [logDeriv_apply, div_eq_mul_inv]

end LocalLogarithmicResidue

theorem AnalyticAt.exists_eventually_logDeriv_eq_order_div_add
    {f : ℂ -> ℂ} {rho : ℂ} (hf : AnalyticAt ℂ f rho)
    (hfinite : analyticOrderAt f rho ≠ ⊤) :
    ∃ g : ℂ -> ℂ,
      AnalyticAt ℂ g rho ∧ g rho ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] rho,
        logDeriv f z =
          (analyticOrderNatAt f rho : ℂ) / (z - rho) + logDeriv g z := by
  obtain ⟨g, hg, hg0, hfactor⟩ := hf.analyticOrderAt_ne_top.mp hfinite
  have hfactor' : f =ᶠ[𝓝 rho] fun z =>
      (z - rho) ^ analyticOrderNatAt f rho * g z := by
    simpa [smul_eq_mul] using hfactor
  refine ⟨g, hg, hg0, ?_⟩
  filter_upwards [(logDeriv_congr_nhds hfactor').filter_mono nhdsWithin_le_nhds,
    (hg.continuousAt.eventually_ne hg0).filter_mono nhdsWithin_le_nhds,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with z hlog hgne hgdiff hz
  rw [hlog]
  exact logDeriv_sub_pow_mul _ (by simpa using hz) hgne hgdiff.differentiableAt

theorem AnalyticAt.tendsto_sub_mul_logDeriv
    {f : ℂ -> ℂ} {rho : ℂ} (hf : AnalyticAt ℂ f rho)
    (hfinite : analyticOrderAt f rho ≠ ⊤) :
    Tendsto (fun z => (z - rho) * logDeriv f z) (𝓝[≠] rho)
      (𝓝 (analyticOrderNatAt f rho : ℂ)) := by
  obtain ⟨g, hg, hg0, hexpansion⟩ :=
    AnalyticAt.exists_eventually_logDeriv_eq_order_div_add
      hf hfinite
  have hlog : ContinuousAt (logDeriv g) rho :=
    hg.deriv.continuousAt.div hg.continuousAt hg0
  have hsub : Tendsto (fun z : ℂ => z - rho) (𝓝[≠] rho) (𝓝 0) := by
    have h :=
      (show ContinuousAt (fun z : ℂ => z - rho) rho by fun_prop).tendsto
        |>.mono_left (show 𝓝[≠] rho ≤ 𝓝 rho from nhdsWithin_le_nhds)
    simpa using h
  have hrem :
      Tendsto (fun z => (z - rho) * logDeriv g z) (𝓝[≠] rho) (𝓝 0) := by
    simpa using hsub.mul (hlog.tendsto.mono_left nhdsWithin_le_nhds)
  apply Tendsto.congr'
    (hexpansion.and self_mem_nhdsWithin |>.mono fun z hz => by
      have hne : z - rho ≠ 0 := sub_ne_zero.mpr (by simpa using hz.2)
      rw [hz.1, mul_add, ← mul_div_assoc, mul_div_cancel_left₀ _ hne])
  simpa using tendsto_const_nhds.add hrem

theorem tendsto_sub_mul_logDeriv_LFunction
    {N : ℕ} [NeZero N] {chi : DirichletCharacter ℂ N}
    (hchi : chi ≠ 1) (rho : ℂ) :
    Tendsto
      (fun z => (z - rho) *
        logDeriv (DirichletCharacter.LFunction chi) z)
      (𝓝[≠] rho)
      (𝓝 (analyticOrderNatAt
        (DirichletCharacter.LFunction chi) rho : ℂ)) :=
  AnalyticAt.tendsto_sub_mul_logDeriv
    ((DirichletCharacter.differentiable_LFunction hchi).analyticAt rho)
    (analyticOrderAt_LFunction_ne_top hchi rho)

noncomputable def dirichletExplicitFormulaIntegrand
    {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N)
    (x : ℝ) (s : ℂ) : ℂ :=
  -logDeriv (DirichletCharacter.LFunction chi) s *
    dirichletExplicitFormulaKernel x s

noncomputable def dirichletExplicitFormulaZeroResidue
    {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N)
    (x : ℝ) (rho : ℂ) : ℂ :=
  -(analyticOrderNatAt (DirichletCharacter.LFunction chi) rho : ℂ) *
    dirichletExplicitFormulaKernel x rho

@[simp]
theorem dirichletExplicitFormulaZeroResidue_zero
    {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N) (x : ℝ) :
    dirichletExplicitFormulaZeroResidue chi x 0 =
      -(analyticOrderNatAt
          (DirichletCharacter.LFunction chi) 0 : ℂ) *
        (Real.log x : ℂ) := by
  simp [dirichletExplicitFormulaZeroResidue]

theorem tendsto_sub_mul_dirichletExplicitFormulaIntegrand
    {N : ℕ} [NeZero N] {chi : DirichletCharacter ℂ N}
    (hchi : chi ≠ 1) (x : ℝ) (rho : ℂ) :
    Tendsto
      (fun s => (s - rho) * dirichletExplicitFormulaIntegrand chi x s)
      (𝓝[≠] rho)
      (𝓝 (dirichletExplicitFormulaZeroResidue chi x rho)) := by
  have hkernel : Tendsto
      (dirichletExplicitFormulaKernel x) (𝓝[≠] rho)
      (𝓝 (dirichletExplicitFormulaKernel x rho)) :=
    (differentiable_dirichletExplicitFormulaKernel x).continuous
      |>.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlimit :=
    (tendsto_sub_mul_logDeriv_LFunction hchi rho).neg.mul hkernel
  rw [dirichletExplicitFormulaZeroResidue]
  exact hlimit.congr' (Filter.Eventually.of_forall fun s => by
    simp only [dirichletExplicitFormulaIntegrand]
    ring)

theorem differentiableAt_dirichletExplicitFormulaIntegrand_of_ne_zero
    {N : ℕ} [NeZero N] {chi : DirichletCharacter ℂ N}
    (hchi : chi ≠ 1) (x : ℝ) {s : ℂ}
    (hs : DirichletCharacter.LFunction chi s ≠ 0) :
    DifferentiableAt ℂ (dirichletExplicitFormulaIntegrand chi x) s := by
  have hL : AnalyticAt ℂ (DirichletCharacter.LFunction chi) s :=
    (DirichletCharacter.differentiable_LFunction hchi).analyticAt s
  have hLog : AnalyticAt ℂ
      (logDeriv (DirichletCharacter.LFunction chi)) s := by
    change AnalyticAt ℂ
      (fun z => deriv (DirichletCharacter.LFunction chi) z /
        DirichletCharacter.LFunction chi z) s
    exact hL.deriv.div hL hs
  exact hLog.differentiableAt.neg.mul
    (differentiable_dirichletExplicitFormulaKernel x s)

noncomputable def dirichletExplicitFormulaPrincipalPoleResidue
    (x : ℝ) : ℂ :=
  dirichletExplicitFormulaKernel x 1

theorem dirichletExplicitFormulaPrincipalPoleResidue_eq_sub_one
    {x : ℝ} (hx : 0 < x) :
    dirichletExplicitFormulaPrincipalPoleResidue x = (x : ℂ) - 1 := by
  simpa [dirichletExplicitFormulaPrincipalPoleResidue] using
    (dirichletExplicitFormulaKernel_eq_cpow_sub_one_div
      hx (rho := (1 : ℂ)) one_ne_zero)

theorem tendsto_sub_one_mul_neg_logDeriv_principal_LFunction
    {N : ℕ} [NeZero N] :
    Tendsto
      (fun s => (s - 1) *
        (-logDeriv (DirichletCharacter.LFunction
          (1 : DirichletCharacter ℂ N)) s))
      (nhdsWithin (1 : ℂ) {1}ᶜ)
      (𝓝 1) := by
  let L : ℂ → ℂ :=
    DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)
  let G : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar₁ N
  have hGdiff : Differentiable ℂ G := by
    simpa [G] using DirichletCharacter.differentiable_LFunctionTrivChar₁ N
  have hGone : G 1 ≠ 0 := by
    simpa [G] using
      DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero N
  have hGreg : Tendsto (fun s => logDeriv G s) (𝓝 (1 : ℂ))
      (𝓝 (logDeriv G 1)) := by
    have hderiv : Continuous (deriv G) :=
      hGdiff.contDiff.continuous_deriv le_rfl
    change Tendsto (deriv G / G) (𝓝 (1 : ℂ))
      (𝓝 ((deriv G / G) 1))
    exact (hderiv.continuousAt.div
      hGdiff.continuous.continuousAt hGone).tendsto
  have hGregNeg : Tendsto (fun s => -logDeriv G s) (𝓝 (1 : ℂ))
      (𝓝 (-logDeriv G 1)) :=
    hGreg.neg
  have hzero : Tendsto (fun s : ℂ => s - 1)
      (nhdsWithin (1 : ℂ) {1}ᶜ) (𝓝 0) := by
    have hid : Tendsto (fun s : ℂ => s)
        (nhdsWithin (1 : ℂ) {1}ᶜ) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hone : Tendsto (fun _ : ℂ => (1 : ℂ))
        (nhdsWithin (1 : ℂ) {1}ᶜ) (𝓝 1) :=
      tendsto_const_nhds
    simpa using hid.sub hone
  have hlimit : Tendsto
      (fun s => (s - 1) * (-logDeriv G s) + 1)
      (nhdsWithin (1 : ℂ) {1}ᶜ) (𝓝 1) := by
    simpa using
      (hzero.mul (hGregNeg.mono_left nhdsWithin_le_nhds)).add
        tendsto_const_nhds
  have hGne : ∀ᶠ s in 𝓝 (1 : ℂ), G s ≠ 0 :=
    hGdiff.continuous.continuousAt.eventually_ne hGone
  refine hlimit.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    hGne.filter_mono nhdsWithin_le_nhds] with s hs hGs
  have hsOne : s ≠ 1 := by simpa using hs
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hsOne
  have hregularized : G s = (s - 1) * L s := by
    dsimp only [G, L]
    rw [DirichletCharacter.LFunctionTrivChar₁,
      Function.update_of_ne hsOne]
  have hL : L s ≠ 0 := by
    intro hzeroL
    rw [hzeroL, mul_zero] at hregularized
    exact hGs hregularized
  have hderivRegularized :
      deriv G s = (s - 1) * deriv L s + L s := by
    simpa [G, L] using
      DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one N hsOne
  have hrelation :
      -logDeriv L s = -logDeriv G s + 1 / (s - 1) := by
    rw [logDeriv_apply, logDeriv_apply, hderivRegularized,
      hregularized]
    field_simp [hsub, hL]
    ring
  rw [hrelation]
  field_simp [hsub]

theorem tendsto_sub_one_mul_dirichletExplicitFormulaIntegrand_one
    {N : ℕ} [NeZero N] (x : ℝ) :
    Tendsto
      (fun s => (s - 1) *
        dirichletExplicitFormulaIntegrand
          (1 : DirichletCharacter ℂ N) x s)
      (nhdsWithin (1 : ℂ) {1}ᶜ)
      (𝓝 (dirichletExplicitFormulaPrincipalPoleResidue x)) := by
  have hkernel : Tendsto
      (dirichletExplicitFormulaKernel x)
      (nhdsWithin (1 : ℂ) {1}ᶜ)
      (𝓝 (dirichletExplicitFormulaKernel x 1)) :=
    (differentiable_dirichletExplicitFormulaKernel x).continuous
      |>.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa [dirichletExplicitFormulaIntegrand,
    dirichletExplicitFormulaPrincipalPoleResidue, mul_assoc] using
    (tendsto_sub_one_mul_neg_logDeriv_principal_LFunction
      (N := N)).mul hkernel

theorem differentiableAt_dirichletExplicitFormulaIntegrand_one_of_ne_one_of_ne_zero
    {N : ℕ} [NeZero N] (x : ℝ) {s : ℂ} (hsOne : s ≠ 1)
    (hs : DirichletCharacter.LFunction
      (1 : DirichletCharacter ℂ N) s ≠ 0) :
    DifferentiableAt ℂ
      (dirichletExplicitFormulaIntegrand
        (1 : DirichletCharacter ℂ N) x) s := by
  have hLDiff : DifferentiableOn ℂ
      (DirichletCharacter.LFunction
        (1 : DirichletCharacter ℂ N)) ({1}ᶜ : Set ℂ) := by
    intro z hz
    exact (DirichletCharacter.differentiableAt_LFunction
      (1 : DirichletCharacter ℂ N) z
        (.inl (by simpa using hz))).differentiableWithinAt
  have hL : AnalyticAt ℂ
      (DirichletCharacter.LFunction
        (1 : DirichletCharacter ℂ N)) s :=
    (hLDiff.analyticOnNhd isOpen_compl_singleton) s (by simpa)
  have hLog : AnalyticAt ℂ
      (logDeriv (DirichletCharacter.LFunction
        (1 : DirichletCharacter ℂ N))) s := by
    change AnalyticAt ℂ
      (fun z => deriv (DirichletCharacter.LFunction
          (1 : DirichletCharacter ℂ N)) z /
        DirichletCharacter.LFunction
          (1 : DirichletCharacter ℂ N) z) s
    exact hL.deriv.div hL hs
  exact hLog.differentiableAt.neg.mul
    (differentiable_dirichletExplicitFormulaKernel x s)

theorem tendsto_sub_mul_dirichletExplicitFormulaIntegrand_one_of_ne_one
    {N : ℕ} [NeZero N] (x : ℝ) (rho : ℂ) (hrho : rho ≠ 1) :
    Tendsto
      (fun s => (s - rho) *
        dirichletExplicitFormulaIntegrand
          (1 : DirichletCharacter ℂ N) x s)
      (𝓝[≠] rho)
      (𝓝 (dirichletExplicitFormulaZeroResidue
        (1 : DirichletCharacter ℂ N) x rho)) := by
  let L : ℂ → ℂ :=
    DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)
  have hL : AnalyticOnNhd ℂ L ({1}ᶜ : Set ℂ) := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_)
      isOpen_compl_singleton
    exact (DirichletCharacter.differentiableAt_LFunction
      (1 : DirichletCharacter ℂ N) z
        (.inl (by simpa using hz))).differentiableWithinAt
  have htwoMem : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have hrhoMem : rho ∈ ({1}ᶜ : Set ℂ) := by simpa
  have htwo : L (2 : ℂ) ≠ 0 := by
    dsimp only [L]
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re
      (1 : DirichletCharacter ℂ N) (.inr (by norm_num)) (by norm_num)
  have htwoFinite : analyticOrderAt L (2 : ℂ) ≠ ⊤ := by
    rw [(hL 2 htwoMem).analyticOrderAt_eq_zero.mpr htwo]
    exact WithTop.zero_ne_top
  have hfinite : analyticOrderAt L rho ≠ ⊤ :=
    hL.analyticOrderAt_ne_top_of_isPreconnected
      (isConnected_compl_singleton_of_one_lt_rank
        (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 1).isPreconnected
      htwoMem hrhoMem htwoFinite
  have hlog : Tendsto
      (fun s => (s - rho) * logDeriv L s)
      (𝓝[≠] rho)
      (𝓝 (analyticOrderNatAt L rho : ℂ)) :=
    AnalyticAt.tendsto_sub_mul_logDeriv
      (hL rho hrhoMem) hfinite
  have hkernel : Tendsto
      (dirichletExplicitFormulaKernel x) (𝓝[≠] rho)
      (𝓝 (dirichletExplicitFormulaKernel x rho)) :=
    (differentiable_dirichletExplicitFormulaKernel x).continuous
      |>.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlimit := hlog.neg.mul hkernel
  rw [dirichletExplicitFormulaZeroResidue]
  exact hlimit.congr' (Filter.Eventually.of_forall fun s => by
    dsimp only [L]
    simp only [dirichletExplicitFormulaIntegrand]
    ring)

end

section
open Complex Set

noncomputable def dirichletExplicitFormulaCandidateContribution
    {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N)
    (x : ℝ) (rho : ℂ) : ℂ := by
  classical
  exact if chi = 1 ∧ rho = 1 then
      dirichletExplicitFormulaPrincipalPoleResidue x
    else
      dirichletExplicitFormulaZeroResidue chi x rho

noncomputable def dirichletExplicitFormulaCandidateSingularitiesFinset
    {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N)
    (z w : ℂ) : Finset ℂ :=
  (dirichletExplicitFormulaCandidateSingularities_finite chi z w).toFinset

@[simp]
theorem mem_dirichletExplicitFormulaCandidateSingularitiesFinset_iff
    {N : ℕ} [NeZero N] {chi : DirichletCharacter ℂ N}
    {z w rho : ℂ} :
    rho ∈ dirichletExplicitFormulaCandidateSingularitiesFinset chi z w ↔
      rho ∈ ({pntCandidate | pntCandidate ∈ Complex.Rectangle (z) (w) ∧
               (((chi) = 1 ∧ pntCandidate = 1) ∨
                 ((pntCandidate ≠ 1 ∨ (chi) ≠ 1) ∧
                   DirichletCharacter.LFunction (chi) pntCandidate = 0))}) := by
  simp [dirichletExplicitFormulaCandidateSingularitiesFinset]

end

section
open Complex

section ImprimitiveLFunctionTransport
local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi

end ImprimitiveLFunctionTransport
end

section
open Complex

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi

section ImprimitiveLFunctionTransport

theorem one_lt_conductor_of_ne_one
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (hchi : chi ≠ 1) :
    1 < chi.conductor := by
  have := chi.conductor_ne_zero
  have := mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hchi
  omega

theorem norm_character_mul_cpow_neg_le_half
    {d : ℕ} (psi : DirichletCharacter ℂ d)
    (p : ℕ) (hp : p.Prime) (s : ℂ) (hs : 1 ≤ s.re) :
    ‖psi p * (p : ℂ) ^ (-s)‖ ≤ (1 / 2 : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (1 : ℝ) ≤ p := one_le_two.trans hp2
  have hpow : (2 : ℝ) ≤ (p : ℝ) ^ s.re := by
    calc
      (2 : ℝ) ≤ p := hp2
      _ = (p : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ (p : ℝ) ^ s.re :=
        Real.rpow_le_rpow_of_exponent_le hp1 hs
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, neg_re,
    Real.rpow_neg (Nat.cast_nonneg p)]
  calc
    ‖psi p‖ * ((p : ℝ) ^ s.re)⁻¹ ≤
        1 * ((p : ℝ) ^ s.re)⁻¹ :=
      mul_le_mul_of_nonneg_right (psi.norm_le_one p)
        (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg p) _))
    _ ≤ (1 / 2 : ℝ) := by
      simpa [one_div] using
        (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hpow)

theorem norm_logDeriv_inducingEulerFactor_le_log
    {d : ℕ} (psi : DirichletCharacter ℂ d)
    (p : ℕ) (hp : p.Prime) (s : ℂ) (hs : 1 ≤ s.re) :
    ‖logDeriv (fun z : ℂ =>
        1 - psi p * (p : ℂ) ^ (-z)) s‖ ≤ Real.log p := by
  let w : ℂ := psi p * (p : ℂ) ^ (-s)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hwNorm : ‖w‖ ≤ (1 / 2 : ℝ) :=
    norm_character_mul_cpow_neg_le_half psi p hp s hs
  have hden : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - w‖ := by
    have hreverse := norm_sub_norm_le (1 : ℂ) w
    norm_num at hreverse
    linarith
  have hdenPos : 0 < ‖(1 : ℂ) - w‖ := by linarith
  have hpowDeriv :=
    (hasDerivAt_neg' s).const_cpow (c := (p : ℂ))
      (Or.inl (Nat.cast_ne_zero.mpr hp.ne_zero))
  have hfactorDeriv := (hasDerivAt_const s (1 : ℂ)).sub
    (hpowDeriv.const_mul (psi p))
  have hderiv :
      deriv (fun z : ℂ => 1 - psi p * (p : ℂ) ^ (-z)) s =
        psi p * (p : ℂ) ^ (-s) * Complex.log p := by
    have hd := hfactorDeriv.deriv
    change deriv (fun z : ℂ => 1 - psi p * (p : ℂ) ^ (-z)) s = _ at hd
    calc
      _ = 0 - psi p * ((p : ℂ) ^ (-s) * Complex.log p * -1) := hd
      _ = _ := by ring
  have hlogNorm : ‖Complex.log (p : ℂ)‖ = Real.log p := by
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast,
      ← Complex.ofReal_log (Nat.cast_nonneg p), Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg]
    exact Real.log_nonneg hp1
  rw [logDeriv_apply, hderiv, norm_div, norm_mul, hlogNorm]
  change ‖w‖ * Real.log p / ‖(1 : ℂ) - w‖ ≤ Real.log p
  apply (div_le_iff₀ hdenPos).2
  have hwDen : ‖w‖ ≤ ‖(1 : ℂ) - w‖ := hwNorm.trans hden
  simpa [mul_comm] using
    mul_le_mul_of_nonneg_right hwDen (Real.log_nonneg hp1)

theorem norm_logDeriv_inducingEulerProduct_le_log
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (s : ℂ) (hs : 1 ≤ s.re) :
    ‖logDeriv (inducingEulerProduct chi) s‖ ≤ Real.log q := by
  change ‖logDeriv (fun z : ℂ =>
    ∏ p ∈ q.primeFactors,
      (1 - chi.primitiveCharacter p * (p : ℂ) ^ (-z))) s‖ ≤ _
  rw [logDeriv_fun_prod]
  · calc
      _ ≤ ∑ p ∈ q.primeFactors, Real.log p :=
        norm_sum_le_of_le _ fun p hp =>
          norm_logDeriv_inducingEulerFactor_le_log
            chi.primitiveCharacter p (Nat.prime_of_mem_primeFactors hp) s hs
      _ = Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) := by
        rw [Real.log_prod]
        intro p hp
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      _ ≤ Real.log q := by
        let P : ℕ := ∏ p ∈ q.primeFactors, p
        have hPpos : 0 < P := by
          dsimp [P]
          exact Finset.prod_pos fun p hp =>
            (Nat.prime_of_mem_primeFactors hp).pos
        have hPle : P ≤ q :=
          Nat.le_of_dvd (NeZero.pos q)
            (by simpa [P] using Nat.prod_primeFactors_dvd q)
        have hcast : (P : ℝ) =
            ∏ p ∈ q.primeFactors, (p : ℝ) := by
          simp [P]
        rw [← hcast]
        exact Real.log_le_log (by exact_mod_cast hPpos)
          (by exact_mod_cast hPle)
  · intro p hp
    exact inducingEulerFactor_ne_zero_of_re_pos chi.primitiveCharacter p
      (Nat.prime_of_mem_primeFactors hp) s (zero_lt_one.trans_le hs)
  · intro p hp
    exact differentiableAt_inducingEulerFactor chi.primitiveCharacter p
      (Nat.prime_of_mem_primeFactors hp) s

end ImprimitiveLFunctionTransport
end

section
open Complex

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
theorem isNonprincipalNontrivialLFunctionZero_iff
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (rho : ℂ) :
    (chi ≠ 1 ∧
      DirichletCharacter.completedLFunction chi.primitiveCharacter rho = 0) ↔
      chi ≠ 1 ∧
        DirichletCharacter.LFunction chi rho = 0 ∧
          0 < rho.re ∧ rho.re < 1 := by
  constructor
  · rintro ⟨hchi, hcompleted⟩
    have hprimitive :
        (1 < chi.conductor ∧ chi.primitiveCharacter.IsPrimitive ∧
          DirichletCharacter.completedLFunction chi.primitiveCharacter rho = 0) :=
      ⟨one_lt_conductor_of_ne_one chi hchi,
        chi.primitiveCharacter_isPrimitive, hcompleted⟩
    have hordinary :=
      (isPrimitiveNontrivialLFunctionZero_iff
        chi.primitiveCharacter rho).1 hprimitive
    refine ⟨hchi, ?_, hordinary.2.2.2.1, hordinary.2.2.2.2⟩
    rw [LFunction_eq_inducingPrimitive_mul_inducingEulerProduct chi
      (.inl hchi),
      hordinary.2.2.1, zero_mul]
  · rintro ⟨hchi, hzero, hre0, hre1⟩
    have hprimitiveZero :
        DirichletCharacter.LFunction chi.primitiveCharacter rho = 0 := by
      rw [LFunction_eq_inducingPrimitive_mul_inducingEulerProduct chi
        (.inl hchi)] at hzero
      exact (mul_eq_zero.mp hzero).resolve_right
        (inducingEulerProduct_ne_zero_of_re_pos chi hre0)
    have hprimitive :
        (1 < chi.conductor ∧ chi.primitiveCharacter.IsPrimitive ∧
          DirichletCharacter.completedLFunction chi.primitiveCharacter rho = 0) :=
      (isPrimitiveNontrivialLFunctionZero_iff
        chi.primitiveCharacter rho).2
          ⟨one_lt_conductor_of_ne_one chi hchi,
            chi.primitiveCharacter_isPrimitive,
            hprimitiveZero, hre0, hre1⟩
    exact ⟨hchi, hprimitive.2.2⟩

theorem norm_logDeriv_LFunction_sub_inducingPrimitive_le_log
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (hchi : chi ≠ 1)
    {s : ℂ} (hs : 1 ≤ s.re) :
    ‖logDeriv (DirichletCharacter.LFunction chi) s -
        logDeriv
          (DirichletCharacter.LFunction chi.primitiveCharacter) s‖ ≤
      Real.log (q : ℝ) := by
  let P : ℂ → ℂ := inducingEulerProduct chi
  have heq : DirichletCharacter.LFunction chi =ᶠ[𝓝 s]
      fun z => DirichletCharacter.LFunction chi.primitiveCharacter z * P z :=
    Eventually.of_forall fun z => by
      simpa [P] using
        LFunction_eq_inducingPrimitive_mul_inducingEulerProduct chi
          (.inl hchi)
  have hPne : P s ≠ 0 := by
    simpa [P] using inducingEulerProduct_ne_zero_of_re_pos chi
      (zero_lt_one.trans_le hs)
  have hpsiNe :
      DirichletCharacter.LFunction chi.primitiveCharacter s ≠ 0 :=
    chi.primitiveCharacter.LFunction_ne_zero_of_one_le_re
      (.inl (primitiveCharacter_ne_one_of_ne_one chi hchi)) hs
  have hlog :
      logDeriv (DirichletCharacter.LFunction chi) s =
        logDeriv (DirichletCharacter.LFunction chi.primitiveCharacter) s +
          logDeriv P s := by
    calc
      logDeriv (DirichletCharacter.LFunction chi) s =
          logDeriv (fun z =>
            DirichletCharacter.LFunction chi.primitiveCharacter z * P z) s := by
        rw [logDeriv_apply, logDeriv_apply, heq.deriv_eq,
          heq.self_of_nhds]
      _ = logDeriv
            (DirichletCharacter.LFunction chi.primitiveCharacter) s +
          logDeriv P s :=
        logDeriv_mul s hpsiNe hPne
          (DirichletCharacter.differentiable_LFunction
            (primitiveCharacter_ne_one_of_ne_one chi hchi) s)
          (by simpa [P] using differentiable_inducingEulerProduct chi s)
  rw [hlog, add_sub_cancel_left]
  simpa [P] using norm_logDeriv_inducingEulerProduct_le_log chi s hs

end

section
open Complex Set

section DirichletNontrivialZeroTransport
local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi

end DirichletNontrivialZeroTransport
end

section
open Complex Set

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi

end

section
open Complex Set

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
theorem isDirichletNontrivialLFunctionZero_iff_inducingPrimitive
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (rho : ℂ) :
    (DirichletCharacter.LFunction chi rho = 0 ∧
      0 < rho.re ∧ rho.re < 1) ↔
      (DirichletCharacter.LFunction chi.primitiveCharacter rho = 0 ∧
        0 < rho.re ∧ rho.re < 1) := by
  by_cases hrhoOne : rho = 1
  · subst rho
    simp
  · constructor
    · rintro ⟨hzero, hre0, hre1⟩
      have hfactor :=
        LFunction_eq_inducingPrimitive_mul_inducingEulerProduct chi
          (.inr hrhoOne)
      rw [hfactor] at hzero
      exact ⟨(mul_eq_zero.mp hzero).resolve_right
        (inducingEulerProduct_ne_zero_of_re_pos chi hre0), hre0, hre1⟩
    · rintro ⟨hzero, hre0, hre1⟩
      refine ⟨?_, hre0, hre1⟩
      rw [LFunction_eq_inducingPrimitive_mul_inducingEulerProduct chi
        (.inr hrhoOne), hzero, zero_mul]

theorem
    analyticOrderNatAt_LFunction_eq_inducingPrimitive_of_re_pos_of_guard
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) {rho : ℂ}
    (hguard : chi ≠ 1 ∨ rho ≠ 1) (hrho : 0 < rho.re) :
    analyticOrderNatAt (DirichletCharacter.LFunction chi) rho =
      analyticOrderNatAt
        (DirichletCharacter.LFunction chi.primitiveCharacter) rho := by
  let P : ℂ → ℂ := inducingEulerProduct chi
  have heq : DirichletCharacter.LFunction chi =ᶠ[𝓝 rho]
      fun z => DirichletCharacter.LFunction chi.primitiveCharacter z * P z := by
    rcases hguard with hchi | hrhoOne
    · exact Eventually.of_forall fun z => by
        simpa [P] using
          LFunction_eq_inducingPrimitive_mul_inducingEulerProduct chi
            (.inl hchi)
    · filter_upwards [eventually_ne_nhds hrhoOne] with z hz
      simpa [P] using
        LFunction_eq_inducingPrimitive_mul_inducingEulerProduct chi
          (.inr hz)
  have hprimitiveGuard : rho ≠ 1 ∨ chi.primitiveCharacter ≠ 1 := by
    rcases hguard with hchi | hrhoOne
    · exact .inr (primitiveCharacter_ne_one_of_ne_one chi hchi)
    · exact .inl hrhoOne
  have hprimitive : AnalyticAt ℂ
      (DirichletCharacter.LFunction chi.primitiveCharacter) rho := by
    rcases hprimitiveGuard with hrhoOne | hpsi
    · have hdiff : DifferentiableOn ℂ
          (DirichletCharacter.LFunction chi.primitiveCharacter) ({1}ᶜ : Set ℂ) := by
        intro z hz
        exact (DirichletCharacter.differentiableAt_LFunction
          chi.primitiveCharacter z (.inl (by simpa using hz))).differentiableWithinAt
      exact hdiff.analyticAt
        (isOpen_compl_singleton.mem_nhds (by simpa using hrhoOne))
    · exact (DirichletCharacter.differentiable_LFunction hpsi).analyticAt rho
  have hP : AnalyticAt ℂ P rho := by
    simpa [P] using (differentiable_inducingEulerProduct chi).analyticAt rho
  have hPne : P rho ≠ 0 := by
    simpa [P] using inducingEulerProduct_ne_zero_of_re_pos chi hrho
  apply congrArg ENat.toNat
  rw [analyticOrderAt_congr heq]
  change analyticOrderAt (DirichletCharacter.LFunction chi.primitiveCharacter * P) rho = _
  rw [analyticOrderAt_mul hprimitive hP, hP.analyticOrderAt_eq_zero.mpr hPne, add_zero]

noncomputable def dirichletNontrivialLFunctionZerosFinset
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (T : ℝ) : Finset ℂ := by
  classical
  exact (dirichletExplicitFormulaCandidateSingularitiesFinset chi
    ((0 : ℂ) - |T| * I) ((1 : ℂ) + |T| * I)).filter
      (fun rho : ℂ =>
        DirichletCharacter.LFunction chi rho = 0 ∧
          0 < rho.re ∧ rho.re < 1)

@[simp]
theorem mem_dirichletNontrivialLFunctionZerosFinset_iff
    {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q}
    {T : ℝ} {rho : ℂ} :
    rho ∈ dirichletNontrivialLFunctionZerosFinset chi T ↔
      (DirichletCharacter.LFunction (chi) (rho) = 0 ∧
         0 < (rho).re ∧ (rho).re < 1) ∧
        |rho.im| ≤ |T| := by
  classical
  rw [dirichletNontrivialLFunctionZerosFinset, Finset.mem_filter,
    mem_dirichletExplicitFormulaCandidateSingularitiesFinset_iff,
    mem_dirichletExplicitFormulaCandidateSingularities_iff]
  constructor
  · rintro ⟨⟨hrect, _⟩, hzero⟩
    rw [Complex.Rectangle, Complex.mem_reProdIm] at hrect
    norm_num at hrect
    exact ⟨hzero, (abs_le.mpr hrect.2)⟩
  · rintro ⟨hzero, hheight⟩
    have hrhoOne : rho ≠ 1 := by
      intro hrho
      have hre := congrArg Complex.re hrho
      simp only [one_re] at hre
      exact (lt_irrefl 1) (hre ▸ hzero.2.2)
    refine ⟨⟨?_, Or.inr ⟨Or.inl hrhoOne, hzero.1⟩⟩, hzero⟩
    rw [Complex.Rectangle, Complex.mem_reProdIm]
    norm_num
    exact ⟨⟨hzero.2.1.le, hzero.2.2.le⟩, abs_le.mp hheight⟩

theorem dirichletNontrivialLFunctionZerosFinset_eq_inducingPrimitive
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (T : ℝ) :
    dirichletNontrivialLFunctionZerosFinset chi T =
      dirichletNontrivialLFunctionZerosFinset chi.primitiveCharacter T := by
  classical
  ext rho
  rw [mem_dirichletNontrivialLFunctionZerosFinset_iff,
    mem_dirichletNontrivialLFunctionZerosFinset_iff,
    isDirichletNontrivialLFunctionZero_iff_inducingPrimitive]

noncomputable def dirichletNontrivialZeroKernelSum
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (x T : ℝ) : ℂ :=
  ∑ rho ∈ dirichletNontrivialLFunctionZerosFinset chi T,
    (analyticOrderNatAt
      (DirichletCharacter.LFunction chi) rho : ℂ) *
        dirichletExplicitFormulaKernel x rho

theorem dirichletNontrivialZeroKernelSum_eq_inducingPrimitive
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (x T : ℝ) :
    dirichletNontrivialZeroKernelSum chi x T =
      dirichletNontrivialZeroKernelSum chi.primitiveCharacter x T := by
  classical
  rw [dirichletNontrivialZeroKernelSum,
    dirichletNontrivialZeroKernelSum,
    dirichletNontrivialLFunctionZerosFinset_eq_inducingPrimitive chi T]
  apply Finset.sum_congr rfl
  intro rho hrho
  have hzero :=
    (mem_dirichletNontrivialLFunctionZerosFinset_iff.mp hrho).1
  have hrhoOne : rho ≠ 1 := by
    intro hrho
    have hre := congrArg Complex.re hrho
    simp only [one_re] at hre
    exact (lt_irrefl 1) (hre ▸ hzero.2.2)
  rw [analyticOrderNatAt_LFunction_eq_inducingPrimitive_of_re_pos_of_guard
    chi (.inr hrhoOne) hzero.2.1]

end

section
open Complex

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
theorem analyticOrderNatAt_LFunction_eq_inducingPrimitive_of_re_pos
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (hchi : chi ≠ 1)
    {rho : ℂ} (hrho : 0 < rho.re) :
    analyticOrderNatAt (DirichletCharacter.LFunction chi) rho =
      analyticOrderNatAt
        (DirichletCharacter.LFunction chi.primitiveCharacter) rho :=
  analyticOrderNatAt_LFunction_eq_inducingPrimitive_of_re_pos_of_guard chi (.inl hchi) hrho

theorem exists_nat_selectedNonprincipalNontrivialZeros_sum_sub_le_re_logDeriv_LFunction :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q), chi ≠ 1 →
          ∀ (t sigma : ℝ) (Z : ℂ →₀ ℕ),
            1 ≤ sigma → sigma ≤ 2 →
              (∀ rho ∈ Z.support,
                (chi ≠ 1 ∧
                  DirichletCharacter.completedLFunction chi.primitiveCharacter rho = 0) ∧
                  |rho.im - t| ≤ 1) →
                (∀ rho : ℂ,
                  Z rho ≤ analyticOrderNatAt
                    (DirichletCharacter.LFunction chi) rho) →
                  Z.sum (fun rho m =>
                      (m : ℝ) *
                        ((((sigma : ℂ) + t * Complex.I) - rho)⁻¹).re) -
                    (16 * (A : ℝ) + 3) *
                        Real.log ((q : ℝ) * (|t| + 2)) / 3 ≤
                    (logDeriv (DirichletCharacter.LFunction chi)
                      ((sigma : ℂ) + t * Complex.I)).re := by
  obtain ⟨A, hA, hprimitive⟩ :=
    exists_nat_selectedPrimitiveNontrivialZeros_sum_sub_le_re_logDeriv_LFunction
  refine ⟨A, hA, ?_⟩
  intro q _ chi hchi t sigma Z hsigma1 hsigma2 hZ hmult
  let s : ℂ := (sigma : ℂ) + t * I
  let T : ℝ := |t| + 2
  let d : ℕ := chi.conductor
  let D : ℂ := logDeriv (DirichletCharacter.LFunction chi) s -
    logDeriv (DirichletCharacter.LFunction chi.primitiveCharacter) s
  have hd1 : 1 < d := by
    simpa [d] using one_lt_conductor_of_ne_one chi hchi
  have hZprimitive :
      ∀ rho ∈ Z.support,
        (1 < chi.conductor ∧ chi.primitiveCharacter.IsPrimitive ∧
          DirichletCharacter.completedLFunction chi.primitiveCharacter rho = 0) ∧
          |rho.im - t| ≤ 1 := by
    intro rho hrho
    exact ⟨⟨hd1, chi.primitiveCharacter_isPrimitive,
      (hZ rho hrho).1.2⟩, (hZ rho hrho).2⟩
  have hmultPrimitive :
      ∀ rho : ℂ,
        Z rho ≤ analyticOrderNatAt
          (DirichletCharacter.LFunction chi.primitiveCharacter) rho := by
    intro rho
    by_cases hz : Z rho = 0
    · simp [hz]
    · have hrho : rho ∈ Z.support := Finsupp.mem_support_iff.mpr hz
      have hre0 : 0 < rho.re :=
        ((isNonprincipalNontrivialLFunctionZero_iff chi rho).1
          (hZ rho hrho).1).2.2.1
      rw [← analyticOrderNatAt_LFunction_eq_inducingPrimitive_of_re_pos
        chi hchi hre0]
      exact hmult rho
  have hsre : 1 ≤ s.re := by simpa [s] using hsigma1
  have hpsiNe :
      DirichletCharacter.LFunction chi.primitiveCharacter s ≠ 0 :=
    chi.primitiveCharacter.LFunction_ne_zero_of_one_le_re
      (.inl (primitiveCharacter_ne_one_of_ne_one chi hchi)) hsre
  have hprimitiveBound := hprimitive d hd1 chi.primitiveCharacter
    chi.primitiveCharacter_isPrimitive t sigma Z hsigma1 hsigma2 hpsiNe
    hZprimitive hmultPrimitive
  have hcomparison : ‖D‖ ≤ Real.log (q : ℝ) := by
    simpa [D] using
      norm_logDeriv_LFunction_sub_inducingPrimitive_le_log chi hchi hsre
  have hDre : -Real.log (q : ℝ) ≤ D.re := by
    have habs : |D.re| ≤ ‖D‖ := Complex.abs_re_le_norm D
    have hnegabs : -|D.re| ≤ D.re := neg_abs_le D.re
    linarith
  have hidentity :
      (logDeriv (DirichletCharacter.LFunction chi) s).re =
        (logDeriv
          (DirichletCharacter.LFunction chi.primitiveCharacter) s).re +
            D.re := by
    simp only [D, Complex.sub_re]
    ring
  have hT2 : (2 : ℝ) ≤ T := by
    dsimp [T]
    linarith [abs_nonneg t]
  have hTpos : 0 < T := zero_lt_two.trans_le hT2
  have hqpos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hdpos : (0 : ℝ) < d := by
    exact_mod_cast (zero_lt_one.trans hd1)
  have hdqNat : d ≤ q := by
    dsimp [d]
    exact Nat.le_of_dvd (NeZero.pos q) chi.conductor_dvd_level
  have hdq : (d : ℝ) ≤ q := by exact_mod_cast hdqNat
  have hprod : (d : ℝ) * T ≤ (q : ℝ) * T :=
    mul_le_mul_of_nonneg_right hdq hTpos.le
  have hlogProd :
      Real.log ((d : ℝ) * T) ≤ Real.log ((q : ℝ) * T) :=
    Real.log_le_log (mul_pos hdpos hTpos) hprod
  have hTone : (1 : ℝ) ≤ T := one_le_two.trans hT2
  have hqT : (q : ℝ) ≤ (q : ℝ) * T := by
    simpa using mul_le_mul_of_nonneg_left hTone hqpos.le
  have hlogq :
      Real.log (q : ℝ) ≤ Real.log ((q : ℝ) * T) :=
    Real.log_le_log hqpos hqT
  have hscaled :
      16 * ((A : ℝ) * Real.log ((d : ℝ) * T)) / 3 +
          Real.log (q : ℝ) ≤
        (16 * (A : ℝ) + 3) * Real.log ((q : ℝ) * T) / 3 := by
    have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    have hmul := mul_le_mul_of_nonneg_left hlogProd
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hA0)
    nlinarith
  have hprim :
      Z.sum (fun rho m =>
        (m : ℝ) * (((s - rho)⁻¹).re)) -
          16 * ((A : ℝ) * Real.log ((d : ℝ) * T)) / 3 ≤
        (logDeriv
          (DirichletCharacter.LFunction chi.primitiveCharacter) s).re := by
    simpa [s, d, T] using hprimitiveBound
  change Z.sum (fun rho m =>
      (m : ℝ) * (((s - rho)⁻¹).re)) -
      (16 * (A : ℝ) + 3) * Real.log ((q : ℝ) * T) / 3 ≤
    (logDeriv (DirichletCharacter.LFunction chi) s).re
  rw [hidentity]
  linarith

end

section
open Complex Set

section DirichletPrimitiveShallowZeros
theorem primitive_LFunction_zero_forces_gammaFactor_zero
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    {rho : ℂ} (hright : rho.re ≤ 0)
    (hzero : DirichletCharacter.LFunction chi rho = 0) :
    DirichletCharacter.gammaFactor chi rho = 0 := by
  by_contra hgamma
  have hrelationGuard : rho ≠ 0 ∨ q ≠ 1 := by
    by_cases hrho : rho = 0
    · right
      intro hq
      subst q
      rw [hrho, DirichletCharacter.LFunction_modOne_eq,
        riemannZeta_zero] at hzero
      norm_num at hzero
    · exact .inl hrho
  have hcompleted :
      DirichletCharacter.completedLFunction chi rho = 0 := by
    have hquot := DirichletCharacter.LFunction_eq_completed_div_gammaFactor
      chi rho hrelationGuard
    rw [hzero] at hquot
    exact (div_eq_zero_iff.mp hquot.symm).resolve_right hgamma
  have hqzero : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hbase : (q : ℂ) ^ ((1 - rho) - 1 / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl hqzero)
  have hroot : DirichletCharacter.rootNumber chi ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [norm_rootNumber_of_isPrimitive chi hchi]
    exact one_ne_zero
  have hfun := hchi.completedLFunction_one_sub (1 - rho)
  have hreflectedCompleted :
      DirichletCharacter.completedLFunction chi⁻¹ (1 - rho) = 0 := by
    rw [show 1 - (1 - rho) = rho by ring, hcompleted] at hfun
    exact (mul_eq_zero.mp hfun.symm).resolve_left (mul_ne_zero hbase hroot)
  have hrhoOne : rho ≠ 1 := by
    intro hrho
    have hre := congrArg Complex.re hrho
    norm_num at hre
    linarith
  have hreflectedL :
      DirichletCharacter.LFunction chi⁻¹ (1 - rho) = 0 := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor chi⁻¹
      (1 - rho) (.inl (sub_ne_zero.mpr (Ne.symm hrhoOne))),
      hreflectedCompleted, zero_div]
  have hreflectedGuard : chi⁻¹ ≠ 1 ∨ (1 - rho) ≠ 1 := by
    by_cases hrho : rho = 0
    · left
      apply inv_ne_one.mpr
      have hq : 1 < q := by
        have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
        have hqne : q ≠ 1 := hrelationGuard.resolve_left (not_ne_iff.mpr hrho)
        omega
      exact character_ne_one_of_isPrimitive hq chi hchi
    · right
      intro h
      apply hrho
      linear_combination -h
  exact (chi⁻¹).LFunction_ne_zero_of_one_le_re hreflectedGuard
    (by simp; linarith) hreflectedL

end DirichletPrimitiveShallowZeros

theorem
    one_half_le_norm_neg_half_add_mul_I_sub_of_LFunction_eq_zero_of_isPrimitive
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (t : ℝ) {rho : ℂ}
    (hzero : DirichletCharacter.LFunction chi rho = 0) :
    (1 / 2 : ℝ) ≤
      ‖(((-1 / 2 : ℝ) : ℂ) + t * Complex.I) - rho‖ := by
  by_contra hsep
  rw [not_le] at hsep
  let s : ℂ := ((-1 / 2 : ℝ) : ℂ) + t * I
  have hreNorm : |(-1 / 2 : ℝ) - rho.re| ≤ ‖s - rho‖ := by
    have h := Complex.abs_re_le_norm (s - rho)
    simpa [s] using h
  have hreAbs : |(-1 / 2 : ℝ) - rho.re| < 1 / 2 :=
    hreNorm.trans_lt (by simpa [s] using hsep)
  rw [abs_lt] at hreAbs
  have hrhoLower : (-1 : ℝ) < rho.re := by linarith [hreAbs.1]
  have hrhoUpper : rho.re < 0 := by linarith [hreAbs.2]
  have hgamma := primitive_LFunction_zero_forces_gammaFactor_zero
    chi hchi hrhoUpper.le hzero
  rcases chi.even_or_odd with heven | hodd
  · rw [heven.gammaFactor_def, Gammaℝ_eq_zero_iff] at hgamma
    obtain ⟨n, hn⟩ := hgamma
    have hre := congrArg Complex.re hn
    norm_num at hre
    have hnnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    by_cases hnzero : n = 0
    · subst n
      norm_num at hre
      linarith
    · have hnOne : (1 : ℝ) ≤ n := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hnzero
      linarith
  · rw [hodd.gammaFactor_def, Gammaℝ_eq_zero_iff] at hgamma
    obtain ⟨n, hn⟩ := hgamma
    have hre := congrArg Complex.re hn
    norm_num at hre
    have hnnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

theorem
    primitive_LFunction_eq_zero_iff_origin_of_neg_half_lt_re_of_re_nonpos
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    {rho : ℂ} (hleft : -(1 / 2 : ℝ) < rho.re)
    (hright : rho.re ≤ 0) :
    DirichletCharacter.LFunction chi rho = 0 ↔
      rho = 0 ∧ chi ≠ 1 ∧ chi.Even := by
  constructor
  · intro hzero
    have hgamma := primitive_LFunction_zero_forces_gammaFactor_zero
      chi hchi hright hzero
    rcases chi.even_or_odd with heven | hodd
    · have hrho : rho = 0 := by
        rw [heven.gammaFactor_def, Gammaℝ_eq_zero_iff] at hgamma
        obtain ⟨n, hn⟩ := hgamma
        by_cases hnzero : n = 0
        · subst n
          simpa using hn
        · have hnOne : (1 : ℝ) ≤ n := by
            exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hnzero)
          have hre := congrArg Complex.re hn
          norm_num at hre
          have hrhoLe : rho.re ≤ -2 := by
            rw [hre]
            linarith [hnOne]
          linarith
      refine ⟨hrho, ?_, heven⟩
      intro hchiOne
      have hconductorOne : chi.conductor = 1 :=
        DirichletCharacter.eq_one_iff_conductor_eq_one.mp hchiOne
      have hconductorLevel : chi.conductor = q := hchi
      have hq : q = 1 := hconductorLevel.symm.trans hconductorOne
      subst q
      rw [hrho, DirichletCharacter.LFunction_modOne_eq,
        riemannZeta_zero] at hzero
      norm_num at hzero
    · rw [hodd.gammaFactor_def, Gammaℝ_eq_zero_iff] at hgamma
      obtain ⟨n, hn⟩ := hgamma
      have hnnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hre := congrArg Complex.re hn
      norm_num at hre
      linarith
  · rintro ⟨rfl, hchi, heven⟩
    have hq : q ≠ 1 := fun hq => hchi (chi.level_one' hq)
    change ZMod.LFunction chi 0 = 0
    rw [ZMod.LFunction_apply_zero_of_even heven.to_fun, chi.map_zero' hq,
      neg_zero, zero_div]

theorem analyticOrderNatAt_LFunction_zero_eq_one_of_isPrimitive_even
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (heven : chi.Even) :
    analyticOrderNatAt (DirichletCharacter.LFunction chi) 0 = 1 := by
  let L : ℂ → ℂ := DirichletCharacter.LFunction chi
  let A : ℂ → ℂ := fun s =>
    (q : ℂ) ^ ((1 - s) - 1 / 2) *
      DirichletCharacter.rootNumber chi *
        DirichletCharacter.completedLFunction chi⁻¹ (1 - s)
  have hqne : q ≠ 1 := Nat.ne_of_gt hq
  have hchiNe : chi ≠ 1 := character_ne_one_of_isPrimitive hq chi hchi
  have hinvNe : chi⁻¹ ≠ 1 := inv_ne_one.mpr hchiNe
  have hqzero : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hroot : DirichletCharacter.rootNumber chi ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [norm_rootNumber_of_isPrimitive chi hchi]
    exact one_ne_zero
  have hcompletedOne :
      DirichletCharacter.completedLFunction chi⁻¹ 1 ≠ 0 := by
    intro hzero
    have hrelation :=
      DirichletCharacter.LFunction_eq_completed_div_gammaFactor
        chi⁻¹ 1 (.inr hqne)
    rw [hzero, zero_div] at hrelation
    exact (DirichletCharacter.LFunction_apply_one_ne_zero hinvNe) hrelation
  have hAZero : A 0 ≠ 0 := by
    dsimp only [A]
    simpa using
      (mul_ne_zero
        (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl hqzero)) hroot)
        hcompletedOne)
  have hAContinuous : ContinuousAt A 0 := by
    have hpow : ContinuousAt
        (fun s : ℂ => (q : ℂ) ^ ((1 - s) - 1 / 2)) 0 :=
      (by
        change ContinuousAt
          ((fun z : ℂ => (q : ℂ) ^ z) ∘
            (fun s : ℂ => (1 - s) - 1 / 2)) 0
        exact (continuousAt_const_cpow hqzero).comp (by fun_prop))
    have hcompleted : ContinuousAt
        (fun s : ℂ =>
          DirichletCharacter.completedLFunction chi⁻¹ (1 - s)) 0 :=
      (by
        change ContinuousAt
          (DirichletCharacter.completedLFunction chi⁻¹ ∘
            (fun s : ℂ => 1 - s)) 0
        exact
          ((DirichletCharacter.differentiable_completedLFunction hinvNe).continuous
            |>.continuousAt).comp (by fun_prop))
    exact (hpow.mul continuousAt_const).mul hcompleted
  have hLZero : L 0 = 0 := by
    change ZMod.LFunction chi 0 = 0
    rw [ZMod.LFunction_apply_zero_of_even heven.to_fun, chi.map_zero' hqne,
      neg_zero, zero_div]
  have hratio : Tendsto (fun s => A s / (s * Gammaℝ s))
      (nhdsWithin 0 {0}ᶜ) (nhds (A 0 / 2)) :=
    (hAContinuous.tendsto.mono_left nhdsWithin_le_nhds).div
      Gammaℝ_residue_zero two_ne_zero
  have hslope : Tendsto
      (fun t : ℂ => t⁻¹ • (L (0 + t) - L 0))
      (nhdsWithin 0 {0}ᶜ) (nhds (A 0 / 2)) := by
    apply hratio.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htZero : t ≠ 0 := by simpa using ht
    have hcompleted :
        DirichletCharacter.completedLFunction chi t = A t := by
      have hfun := hchi.completedLFunction_one_sub (1 - t)
      rw [show 1 - (1 - t) = t by ring] at hfun
      simpa only [A] using hfun
    rw [zero_add, hLZero, sub_zero, smul_eq_mul]
    change A t / (t * Gammaℝ t) = t⁻¹ * L t
    rw [show L t = DirichletCharacter.LFunction chi t by rfl,
      DirichletCharacter.LFunction_eq_completed_div_gammaFactor
        chi t (.inr hqne), heven.gammaFactor_def, hcompleted]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hderiv : HasDerivAt L (A 0 / 2) 0 :=
    hasDerivAt_iff_tendsto_slope_zero.mpr hslope
  have hLAnalytic : AnalyticAt ℂ L 0 :=
    (DirichletCharacter.differentiable_LFunction hchiNe).analyticAt 0
  have horder : analyticOrderAt L 0 = 1 :=
    hLAnalytic.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hLZero (by
      rw [hderiv.deriv]
      exact div_ne_zero hAZero two_ne_zero)
  change (analyticOrderAt L 0).toNat = 1
  rw [horder]
  rfl

end

section
open Complex Set

noncomputable local instance primitiveShallowCandidateDecidable
    (p : Prop) : Decidable p :=
  Classical.propDecidable p

end

section
open Complex Set

noncomputable local instance (p : Prop) : Decidable p :=
  PrimeGap186.primitiveShallowCandidateDecidable p

noncomputable def dirichletExplicitFormulaShallowCandidateSingularitiesFinset
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (x T : ℝ) : Finset ℂ :=
  dirichletExplicitFormulaCandidateSingularitiesFinset chi
    ((-(1 / 2 : ℝ) : ℂ) - |T| * Complex.I)
    (((1 + 1 / Real.log x : ℝ) : ℂ) + |T| * Complex.I)

end

section
open Complex Set

noncomputable local instance (p : Prop) : Decidable p :=
  PrimeGap186.primitiveShallowCandidateDecidable p
local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
theorem
    mem_dirichletExplicitFormulaShallowCandidateSingularitiesFinset_iff_of_isPrimitive
    {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q}
    (hchi : chi.IsPrimitive) {x T : ℝ} (hx : 1 < x) {rho : ℂ} :
    rho ∈ dirichletExplicitFormulaShallowCandidateSingularitiesFinset
        chi x T ↔
      (chi = 1 ∧ rho = 1) ∨
        ((DirichletCharacter.LFunction (chi) (rho) = 0 ∧
            0 < (rho).re ∧ (rho).re < 1) ∧
          |rho.im| ≤ |T|) ∨
        (rho = 0 ∧ chi ≠ 1 ∧ chi.Even) := by
  classical
  rw [dirichletExplicitFormulaShallowCandidateSingularitiesFinset,
    mem_dirichletExplicitFormulaCandidateSingularitiesFinset_iff,
    mem_dirichletExplicitFormulaCandidateSingularities_iff]
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hright : 1 < 1 + 1 / Real.log x := by
    linarith [one_div_pos.mpr hlog]
  have hright' : 1 < 1 + (Real.log x)⁻¹ := by
    simpa [one_div] using hright
  have hedges : -(1 / 2 : ℝ) < 1 + 1 / Real.log x := by
    linarith
  have hedges' : -(1 / 2 : ℝ) ≤ 1 + (Real.log x)⁻¹ := by
    simpa [one_div] using hedges.le
  constructor
  · rintro ⟨hrect, hpole | hzero⟩
    · exact .inl hpole
    rw [Complex.Rectangle, Complex.mem_reProdIm] at hrect
    norm_num at hrect
    rw [uIcc_of_le hedges'] at hrect
    have hheight : |rho.im| ≤ |T| := abs_le.mpr hrect.2
    by_cases hre : 0 < rho.re
    · have hreOne : rho.re < 1 := by
        by_contra hnot
        have hone : 1 ≤ rho.re := le_of_not_gt hnot
        have hguard : chi ≠ 1 ∨ rho ≠ 1 := hzero.1.symm
        exact (chi.LFunction_ne_zero_of_one_le_re hguard hone) hzero.2
      exact .inr (.inl ⟨⟨hzero.2, hre, hreOne⟩, hheight⟩)
    · have hreNonpos : rho.re ≤ 0 := le_of_not_gt hre
      have hleft : -(1 / 2 : ℝ) < rho.re := by
        rcases hrect.1.1.lt_or_eq with hlt | heq
        · exact hlt
        · exfalso
          have hboundary :=
            (LFunction_ne_zero_on_dirichletExplicitFormulaVerticalEdges
              chi x hx 0 rho.im).1
          apply hboundary
          have hrhoEq :
              (((-((0 : ℕ) : ℝ) - 1 / 2 : ℝ) : ℂ) +
                rho.im * I) = rho := by
            apply Complex.ext
            · simpa using heq
            · simp
          rw [hrhoEq]
          exact hzero.2
      exact .inr (.inr
        ((primitive_LFunction_eq_zero_iff_origin_of_neg_half_lt_re_of_re_nonpos
          chi hchi hleft hreNonpos).mp hzero.2))
  · intro hrhs
    rw [Complex.Rectangle, Complex.mem_reProdIm]
    norm_num
    rw [uIcc_of_le hedges']
    rcases hrhs with hpole | hnontriv | horigin
    · rcases hpole with ⟨rfl, rfl⟩
      exact ⟨⟨⟨by norm_num, hright'.le⟩, by simp⟩, .inl ⟨rfl, rfl⟩⟩
    · rcases hnontriv with ⟨⟨hzero, hre0, hre1⟩, hheight⟩
      have hrhoOne : rho ≠ 1 := by
        intro hrho
        have hre := congrArg Complex.re hrho
        norm_num at hre
        linarith
      exact ⟨⟨⟨by linarith, by linarith⟩, abs_le.mp hheight⟩,
        .inr ⟨.inl hrhoOne, hzero⟩⟩
    · rcases horigin with ⟨rfl, hchiNe, heven⟩
      have hzero :=
        (primitive_LFunction_eq_zero_iff_origin_of_neg_half_lt_re_of_re_nonpos
          chi hchi (by norm_num) (by norm_num)).mpr
            ⟨rfl, hchiNe, heven⟩
      exact ⟨⟨⟨by norm_num, by
        simpa using (show (0 : ℝ) ≤ 1 by norm_num).trans hright'.le⟩, by simp⟩,
        .inr ⟨.inr hchiNe, hzero⟩⟩

end

section
open Complex Set

noncomputable local instance (p : Prop) : Decidable p :=
  PrimeGap186.primitiveShallowCandidateDecidable p
theorem
    dirichletExplicitFormulaShallowCandidateSingularitiesFinset_eq_of_isPrimitive
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (hchi : chi.IsPrimitive) (x T : ℝ) (hx : 1 < x) :
    dirichletExplicitFormulaShallowCandidateSingularitiesFinset chi x T =
      ((if chi = 1 then {1} else ∅) ∪
        dirichletNontrivialLFunctionZerosFinset chi T) ∪
      (if chi ≠ 1 ∧ chi.Even then {0} else ∅) := by
  classical
  ext rho
  rw [mem_dirichletExplicitFormulaShallowCandidateSingularitiesFinset_iff_of_isPrimitive
    hchi hx]
  simp only [Finset.mem_union,
    mem_dirichletNontrivialLFunctionZerosFinset_iff]
  by_cases hchiOne : chi = 1
  · subst chi
    simp
  · by_cases heven : chi.Even
    · simp [hchiOne, heven, and_comm]
    · simp [hchiOne, heven]

end

section
open Complex Set

noncomputable local instance (p : Prop) : Decidable p :=
  PrimeGap186.primitiveShallowCandidateDecidable p

section DirichletExplicitFormulaPrimitiveShallowCandidates
theorem sum_nontrivial_candidateContribution_eq_neg_kernelSum
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) (x T : ℝ) :
    (∑ rho ∈ dirichletNontrivialLFunctionZerosFinset chi T,
      dirichletExplicitFormulaCandidateContribution chi x rho) =
        -dirichletNontrivialZeroKernelSum chi x T := by
  classical
  rw [dirichletNontrivialZeroKernelSum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro rho hrho
  have hzero :=
    (mem_dirichletNontrivialLFunctionZerosFinset_iff.mp hrho).1
  have hrhoOne : rho ≠ 1 := by
    intro hrho
    have hre := congrArg Complex.re hrho
    norm_num at hre
    linarith [hzero.2.2]
  simp [dirichletExplicitFormulaCandidateContribution, hrhoOne,
    dirichletExplicitFormulaZeroResidue]

end DirichletExplicitFormulaPrimitiveShallowCandidates
end

section
open Complex Set

noncomputable local instance (p : Prop) : Decidable p :=
  PrimeGap186.primitiveShallowCandidateDecidable p
theorem
    sum_dirichletExplicitFormulaShallowCandidateContribution_eq_of_isPrimitive
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (hchi : chi.IsPrimitive) (x T : ℝ) (hx : 1 < x) :
    (∑ rho ∈
        dirichletExplicitFormulaShallowCandidateSingularitiesFinset chi x T,
      dirichletExplicitFormulaCandidateContribution chi x rho) =
      (if chi = 1 then (x : ℂ) - 1 else 0) -
        dirichletNontrivialZeroKernelSum chi x T -
          (if chi ≠ 1 ∧ chi.Even then (Real.log x : ℂ) else 0) := by
  classical
  rw [dirichletExplicitFormulaShallowCandidateSingularitiesFinset_eq_of_isPrimitive
    chi hchi x T hx]
  by_cases hchiOne : chi = 1
  · subst chi
    have horigin : ¬((1 : DirichletCharacter ℂ q) ≠ 1 ∧
        (1 : DirichletCharacter ℂ q).Even) := fun h => h.1 rfl
    have hdisjoint : Disjoint ({1} : Finset ℂ)
        (dirichletNontrivialLFunctionZerosFinset
          (1 : DirichletCharacter ℂ q) T) := by
      rw [Finset.disjoint_left]
      intro rho hrhoOne hrho
      simp only [Finset.mem_singleton] at hrhoOne
      subst rho
      have hzero :=
        (mem_dirichletNontrivialLFunctionZerosFinset_iff.mp hrho).1
      norm_num at hzero
    simp only [ite_true, ite_eq_right horigin, Finset.union_empty]
    rw [Finset.sum_union hdisjoint,
      sum_nontrivial_candidateContribution_eq_neg_kernelSum]
    rw [Finset.sum_singleton,
      dirichletExplicitFormulaCandidateContribution,
      ite_eq_left ⟨rfl, rfl⟩,
      dirichletExplicitFormulaPrincipalPoleResidue_eq_sub_one
        (x := x) (zero_lt_one.trans hx)]
    ring
  · by_cases heven : chi.Even
    · have hq : 1 < q := by
        have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
        have hqne : q ≠ 1 := fun hq => hchiOne (chi.level_one' hq)
        omega
      have hdisjoint : Disjoint
          (dirichletNontrivialLFunctionZerosFinset chi T)
          ({0} : Finset ℂ) := by
        rw [Finset.disjoint_left]
        intro rho hrho hrhoZero
        simp only [Finset.mem_singleton] at hrhoZero
        subst rho
        have hzero :=
          (mem_dirichletNontrivialLFunctionZerosFinset_iff.mp hrho).1
        norm_num at hzero
      have horigin : chi ≠ 1 ∧ chi.Even := ⟨hchiOne, heven⟩
      simp only [ite_eq_right hchiOne, ite_eq_left horigin, Finset.empty_union]
      rw [Finset.sum_union hdisjoint,
        sum_nontrivial_candidateContribution_eq_neg_kernelSum]
      rw [Finset.sum_singleton,
        dirichletExplicitFormulaCandidateContribution,
        ite_eq_right (by simp [hchiOne]),
        dirichletExplicitFormulaZeroResidue_zero,
        analyticOrderNatAt_LFunction_zero_eq_one_of_isPrimitive_even
          hq chi hchi heven]
      norm_num
      ring
    · have horigin : ¬(chi ≠ 1 ∧ chi.Even) := fun h => heven h.2
      simp only [ite_eq_right hchiOne, ite_eq_right horigin, Finset.empty_union,
        Finset.union_empty]
      simpa using
        (sum_nontrivial_candidateContribution_eq_neg_kernelSum chi x T)

end

section
open Complex Set

theorem
    differentiableAt_dirichletExplicitFormulaIntegrand_of_mem_rectangle_of_not_candidate
    {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N)
    (x : ℝ) {z w s : ℂ} (hsRect : s ∈ Complex.Rectangle z w)
    (hsNot :
      s ∉ ({pntCandidate | pntCandidate ∈ Complex.Rectangle (z) (w) ∧
             (((chi) = 1 ∧ pntCandidate = 1) ∨
               ((pntCandidate ≠ 1 ∨ (chi) ≠ 1) ∧
                 DirichletCharacter.LFunction (chi) pntCandidate = 0))})) :
    DifferentiableAt ℂ (dirichletExplicitFormulaIntegrand chi x) s := by
  by_cases hchi : chi = 1
  · subst chi
    have hsOne : s ≠ 1 := by
      intro hs
      apply hsNot
      exact
        mem_dirichletExplicitFormulaCandidateSingularities_iff.mpr
          ⟨hsRect, Or.inl ⟨rfl, hs⟩⟩
    have hsL : DirichletCharacter.LFunction
        (1 : DirichletCharacter ℂ N) s ≠ 0 := by
      intro hsZero
      apply hsNot
      exact
        mem_dirichletExplicitFormulaCandidateSingularities_iff.mpr
          ⟨hsRect, Or.inr ⟨Or.inl hsOne, hsZero⟩⟩
    exact
      differentiableAt_dirichletExplicitFormulaIntegrand_one_of_ne_one_of_ne_zero
        x hsOne hsL
  · have hsL : DirichletCharacter.LFunction chi s ≠ 0 := by
      intro hsZero
      apply hsNot
      exact
        mem_dirichletExplicitFormulaCandidateSingularities_iff.mpr
          ⟨hsRect, Or.inr ⟨Or.inr hchi, hsZero⟩⟩
    exact
      differentiableAt_dirichletExplicitFormulaIntegrand_of_ne_zero
        hchi x hsL

end

section
open Asymptotics Complex Filter Function Set

section DirichletExplicitFormulaRemovableRemainder

noncomputable def principalPartSum
    (P : Finset ℂ) (c : ℂ → ℂ) (s : ℂ) : ℂ :=
  ∑ rho ∈ P, c rho / (s - rho)

noncomputable def fillFiniteRemovable
    (P : Finset ℂ) (g : ℂ → ℂ) (s : ℂ) : ℂ :=
  if s ∈ P then limUnder (𝓝[≠] s) g else g s

theorem isLittleO_sub_self_inv_of_tendsto_mul
    {g : ℂ → ℂ} {rho : ℂ}
    (h : Tendsto (fun s => (s - rho) * g s) (𝓝[≠] rho) (𝓝 0)) :
    (fun s => g s - g rho) =o[𝓝[≠] rho] fun s => (s - rho)⁻¹ := by
  apply Asymptotics.isLittleO_of_tendsto
  · intro s hs
    have hs : s = rho := sub_eq_zero.mp (inv_eq_zero.mp hs)
    simp [hs]
  · have hfull : Tendsto (fun s : ℂ => s - rho) (𝓝 rho) (𝓝 (rho - rho)) :=
      (continuousAt_id.sub continuousAt_const).tendsto
    have hz : Tendsto (fun s : ℂ => s - rho) (𝓝[≠] rho) (𝓝 0) := by
      simpa using hfull.mono_left nhdsWithin_le_nhds
    convert h.sub (hz.mul_const (g rho)) using 1
    · ext s
      simp only [div_eq_mul_inv, inv_inv]
      ring
    · simp

theorem differentiableOn_update_limUnder_of_tendsto_mul
    {g : ℂ → ℂ} {U : Set ℂ} {rho : ℂ} (hrho : U ∈ 𝓝 rho)
    (hd : DifferentiableOn ℂ g (U \ {rho}))
    (h : Tendsto (fun s => (s - rho) * g s) (𝓝[≠] rho) (𝓝 0)) :
    DifferentiableOn ℂ
      (update g rho (limUnder (𝓝[≠] rho) g)) U :=
  Complex.differentiableOn_update_limUnder_of_isLittleO hrho hd
    (isLittleO_sub_self_inv_of_tendsto_mul h)

theorem differentiableOn_fillFiniteRemovable_of_tendsto_mul
    (P : Finset ℂ) (g : ℂ → ℂ) (U : Set ℂ)
    (hP : ∀ rho ∈ P, rho ∈ interior U)
    (hd : ∀ s ∈ U, s ∉ P → DifferentiableAt ℂ g s)
    (hrem : ∀ rho ∈ P,
      Tendsto (fun s => (s - rho) * g s) (𝓝[≠] rho) (𝓝 0)) :
    DifferentiableOn ℂ (fillFiniteRemovable P g) U := by
  classical
  intro rho hrhoU
  by_cases hrhoP : rho ∈ P
  · let V : Set ℂ :=
      interior U ∩ ((P.erase rho : Finset ℂ) : Set ℂ)ᶜ
    have hEraseNhd : ((P.erase rho : Finset ℂ) : Set ℂ)ᶜ ∈ 𝓝 rho :=
      (P.erase rho).finite_toSet.isClosed.compl_mem_nhds (by simp)
    have hV : V ∈ 𝓝 rho :=
      inter_mem (isOpen_interior.mem_nhds (hP rho hrhoP)) hEraseNhd
    have hdV : DifferentiableOn ℂ g (V \ {rho}) := by
      intro s hs
      apply (hd s (interior_subset hs.1.1) ?_).differentiableWithinAt
      intro hsP
      have hsrho : s ≠ rho := by simpa using hs.2
      exact hs.1.2 (by simpa [Finset.mem_erase, hsrho] using hsP)
    have hUpdate : DifferentiableAt ℂ
        (update g rho (limUnder (𝓝[≠] rho) g)) rho :=
      (differentiableOn_update_limUnder_of_tendsto_mul
        hV hdV (hrem rho hrhoP)).differentiableAt hV
    have heq : fillFiniteRemovable P g =ᶠ[𝓝 rho]
        update g rho (limUnder (𝓝[≠] rho) g) := by
      filter_upwards [hEraseNhd] with s hs
      by_cases hsrho : s = rho
      · subst s
        simp [fillFiniteRemovable, hrhoP]
      · have hsNotP : s ∉ P := by
          intro hsP
          exact hs (by simpa [Finset.mem_erase, hsrho] using hsP)
        simp [fillFiniteRemovable, hsNotP, Function.update_of_ne hsrho]
    exact (hUpdate.congr_of_eventuallyEq heq).differentiableWithinAt
  · have hPcompl : ((P : Finset ℂ) : Set ℂ)ᶜ ∈ 𝓝 rho :=
      P.finite_toSet.isClosed.compl_mem_nhds (by simpa)
    have heq : fillFiniteRemovable P g =ᶠ[𝓝 rho] g := by
      filter_upwards [hPcompl] with s hs
      simp [fillFiniteRemovable, show s ∉ P by simpa using hs]
    exact ((hd rho hrhoU hrhoP).congr_of_eventuallyEq heq).differentiableWithinAt

theorem tendsto_mul_principalPartSum
    (P : Finset ℂ) (c : ℂ → ℂ) {rho : ℂ} (hrho : rho ∈ P) :
    Tendsto (fun s => (s - rho) * principalPartSum P c s)
      (𝓝[≠] rho) (𝓝 (c rho)) := by
  classical
  have hzero : Tendsto (fun s : ℂ => s - rho) (𝓝[≠] rho) (𝓝 0) := by
    have hfull : Tendsto (fun s : ℂ => s - rho) (𝓝 rho) (𝓝 (rho - rho)) :=
      (continuousAt_id.sub
        (continuousAt_const : ContinuousAt (fun _ : ℂ => rho) rho)).tendsto
    simpa using hfull.mono_left nhdsWithin_le_nhds
  have hother : Tendsto
      (fun s => ∑ q ∈ P.erase rho, c q / (s - q)) (𝓝[≠] rho)
      (𝓝 (∑ q ∈ P.erase rho, c q / (rho - q))) := by
    apply tendsto_finsetSum
    intro q hq
    have hrhoq : rho - q ≠ 0 :=
      sub_ne_zero.mpr (Finset.mem_erase.mp hq).1.symm
    exact ((continuousAt_const.div
      (continuousAt_id.sub continuousAt_const) hrhoq).tendsto).mono_left
        nhdsWithin_le_nhds
  have hrhoTerm : Tendsto
      (fun s : ℂ => (s - rho) * (c rho / (s - rho)))
      (𝓝[≠] rho) (𝓝 (c rho)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsrho : s - rho ≠ 0 := sub_ne_zero.mpr (by simpa using hs)
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hsrho]
  have htotal : Tendsto
      (fun s => (s - rho) * (c rho / (s - rho)) +
        (s - rho) * ∑ q ∈ P.erase rho, c q / (s - q))
      (𝓝[≠] rho) (𝓝 (c rho)) := by
    simpa only [add_zero, zero_mul] using hrhoTerm.add (hzero.mul hother)
  apply htotal.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [principalPartSum,
    ← Finset.add_sum_erase P (fun q => c q / (s - q)) hrho, mul_add]

theorem differentiableOn_filledRemainder
    (P : Finset ℂ) (c : ℂ → ℂ) (f : ℂ → ℂ) (U : Set ℂ)
    (hP : ∀ rho ∈ P, rho ∈ interior U)
    (hd : ∀ s ∈ U, s ∉ P → DifferentiableAt ℂ f s)
    (hres : ∀ rho ∈ P,
      Tendsto (fun s => (s - rho) * f s) (𝓝[≠] rho) (𝓝 (c rho))) :
    DifferentiableOn ℂ
      (fillFiniteRemovable P
        (fun s => f s - principalPartSum P c s)) U := by
  classical
  apply differentiableOn_fillFiniteRemovable_of_tendsto_mul P
      (fun s => f s - principalPartSum P c s) U hP
  · intro s hsU hsP
    apply (hd s hsU hsP).sub
    apply DifferentiableAt.fun_sum
    intro rho hrho
    exact (differentiableAt_const (c rho)).div
      (differentiableAt_id.sub_const rho)
      (sub_ne_zero.mpr fun h => hsP (h ▸ hrho))
  · intro rho hrho
    have hf := hres rho hrho
    have hs := tendsto_mul_principalPartSum P c hrho
    simpa only [mul_sub, sub_self] using hf.sub hs

theorem
    tendsto_sub_mul_dirichletExplicitFormulaIntegrand_eq_candidateContribution
    {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N)
    (x : ℝ) (rho : ℂ) :
    Tendsto
      (fun s => (s - rho) * dirichletExplicitFormulaIntegrand chi x s)
      (𝓝[≠] rho)
      (𝓝 (dirichletExplicitFormulaCandidateContribution chi x rho)) := by
  by_cases hchi : chi = 1
  · subst chi
    by_cases hrho : rho = 1
    · subst rho
      simpa [dirichletExplicitFormulaCandidateContribution] using
        (tendsto_sub_one_mul_dirichletExplicitFormulaIntegrand_one
          (N := N) x)
    · simpa [dirichletExplicitFormulaCandidateContribution, hrho] using
        (tendsto_sub_mul_dirichletExplicitFormulaIntegrand_one_of_ne_one
          (N := N) x rho hrho)
  · simpa [dirichletExplicitFormulaCandidateContribution, hchi] using
      (tendsto_sub_mul_dirichletExplicitFormulaIntegrand hchi x rho)

end DirichletExplicitFormulaRemovableRemainder

theorem
    exists_differentiableOn_dirichletExplicitFormulaIntegrand_sub_candidatePrincipalParts
    {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N)
    (x : ℝ) (z w : ℂ)
    (hinside :
      ({pntCandidate | pntCandidate ∈ Complex.Rectangle (z) (w) ∧
         (((chi) = 1 ∧ pntCandidate = 1) ∨
           ((pntCandidate ≠ 1 ∨ (chi) ≠ 1) ∧
             DirichletCharacter.LFunction (chi) pntCandidate = 0))}) ⊆
        interior (Complex.Rectangle z w)) :
    ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F (Complex.Rectangle z w) ∧
      Set.EqOn F
        (fun s =>
          dirichletExplicitFormulaIntegrand chi x s -
            ∑ rho ∈
              dirichletExplicitFormulaCandidateSingularitiesFinset chi z w,
              dirichletExplicitFormulaCandidateContribution chi x rho /
                (s - rho))
        ((dirichletExplicitFormulaCandidateSingularitiesFinset chi z w :
          Set ℂ)ᶜ) := by
  classical
  let P := dirichletExplicitFormulaCandidateSingularitiesFinset chi z w
  let g : ℂ → ℂ := fun s =>
    dirichletExplicitFormulaIntegrand chi x s -
      principalPartSum P
        (dirichletExplicitFormulaCandidateContribution chi x) s
  refine ⟨fillFiniteRemovable P g, ?_, ?_⟩
  · change DifferentiableOn ℂ
      (fillFiniteRemovable P (fun s =>
        dirichletExplicitFormulaIntegrand chi x s -
          principalPartSum P
            (dirichletExplicitFormulaCandidateContribution chi x) s))
      (Complex.Rectangle z w)
    apply differentiableOn_filledRemainder
    · intro rho hrho
      apply hinside
      exact
        mem_dirichletExplicitFormulaCandidateSingularitiesFinset_iff.mp hrho
    · intro s hsRect hsP
      apply
        differentiableAt_dirichletExplicitFormulaIntegrand_of_mem_rectangle_of_not_candidate
          chi x hsRect
      intro hsCandidate
      exact hsP
        (mem_dirichletExplicitFormulaCandidateSingularitiesFinset_iff.mpr
          hsCandidate)
    · intro rho _hrho
      exact
        tendsto_sub_mul_dirichletExplicitFormulaIntegrand_eq_candidateContribution
          chi x rho
  · intro s hs
    have hsP : s ∉ P := by
      change s ∉
        dirichletExplicitFormulaCandidateSingularitiesFinset chi z w
      exact hs
    simp [fillFiniteRemovable, g, principalPartSum, P, hsP]

end

section
open Complex intervalIntegral

theorem wedgeIntegral_comp_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (z w p : ℂ) :
    Complex.wedgeIntegral z w (fun s => f (s - p)) =
      Complex.wedgeIntegral (z - p) (w - p) f := by
  simp_rw [Complex.wedgeIntegral, sub_re, sub_im,
    ← intervalIntegral.integral_comp_sub_right]
  apply congrArg₂ (· + ·)
  · apply intervalIntegral.integral_congr
    intro t _
    apply congrArg f
    apply Complex.ext <;> simp
  · apply congrArg (Complex.I • ·)
    apply intervalIntegral.integral_congr
    intro t _
    apply congrArg f
    apply Complex.ext <;> simp

section RectangleReciprocalWedgeIntegral
theorem sq_add_sq_ne_zero_right (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    x ^ 2 + y ^ 2 ≠ 0 := by
  positivity

theorem inv_add_mul_I (x y : ℝ) :
    ((x : ℂ) + (y : ℂ) * I)⁻¹ =
      ((x : ℂ) - I * (y : ℂ)) / (x ^ 2 + y ^ 2 : ℝ) := by
  rw [Complex.inv_def, div_eq_mul_inv]
  congr 1
  · simp [map_add, map_mul]
    ring
  · simp [Complex.normSq]
    ring

theorem integral_self_div_sq_add_sq {a b y : ℝ} (hy : y ≠ 0) :
    ∫ x in a..b, x / (x ^ 2 + y ^ 2) =
      Real.log (b ^ 2 + y ^ 2) / 2 -
        Real.log (a ^ 2 + y ^ 2) / 2 := by
  let F : ℝ → ℝ := fun x => Real.log (x ^ 2 + y ^ 2) / 2
  have hF : ∀ x : ℝ, HasDerivAt F (x / (x ^ 2 + y ^ 2)) x := by
    intro x
    have hbase :
        HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
    convert! (hbase.log (sq_add_sq_ne_zero_right x hy)).div_const 2 using 1
    field_simp
  have hderiv : deriv F = fun x => x / (x ^ 2 + y ^ 2) :=
    funext fun x => (hF x).deriv
  rw [← hderiv, intervalIntegral.integral_deriv_eq_sub
    (fun x _ => (hF x).differentiableAt)]
  rw [hderiv]
  exact
    (continuous_id.div (continuous_id.pow 2 |>.add continuous_const)
      (fun x => sq_add_sq_ne_zero_right x hy)).intervalIntegrable _ _

theorem integral_const_div_sq_add_sq {a b y : ℝ} (hy : y ≠ 0) :
    ∫ x in a..b, y / (x ^ 2 + y ^ 2) =
      Real.arctan (b / y) - Real.arctan (a / y) := by
  simpa only [mul_inv_cancel_left₀ hy, ← intervalIntegral.integral_const_mul,
    ← div_eq_mul_inv, add_comm] using
    congrArg (y * ·) (integral_inv_sq_add_sq (a := a) (b := b) hy)

theorem integral_div_add_mul_I {a b y : ℝ} (hy : y ≠ 0) (c : ℂ) :
    ∫ x : ℝ in a..b, c / (x + y * I) =
      c * (Real.log (b ^ 2 + y ^ 2) / 2 -
        Real.log (a ^ 2 + y ^ 2) / 2) -
      c * I * (Real.arctan (b / y) - Real.arctan (a / y)) := by
  have hpoint (x : ℝ) :
      c / (x + y * I) =
        c * (x / (x ^ 2 + y ^ 2) : ℝ) -
          c * I * (y / (x ^ 2 + y ^ 2) : ℝ) := by
    rw [div_eq_mul_inv, inv_add_mul_I]
    push_cast
    ring
  have hdenom : Continuous fun x : ℝ => x ^ 2 + y ^ 2 :=
    continuous_id.pow 2 |>.add continuous_const
  have hxReal : Continuous fun x : ℝ => x / (x ^ 2 + y ^ 2) :=
    continuous_id.div hdenom (fun x => sq_add_sq_ne_zero_right x hy)
  have hyReal : Continuous fun x : ℝ => y / (x ^ 2 + y ^ 2) :=
    continuous_const.div hdenom (fun x => sq_add_sq_ne_zero_right x hy)
  have hx : IntervalIntegrable
      (fun x : ℝ => c * (x / (x ^ 2 + y ^ 2) : ℝ)) volume a b :=
    (continuous_const.mul (continuous_ofReal.comp hxReal)).intervalIntegrable _ _
  have hyi : IntervalIntegrable
      (fun x : ℝ => c * I * (y / (x ^ 2 + y ^ 2) : ℝ)) volume a b :=
    ((continuous_const.mul continuous_const).mul
      (continuous_ofReal.comp hyReal)).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr (fun x _ => hpoint x),
    intervalIntegral.integral_sub hx hyi]
  simp_rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, integral_self_div_sq_add_sq hy,
    integral_const_div_sq_add_sq hy]
  push_cast
  rfl

theorem I_mul_div_add_mul_I (x y : ℝ) (c : ℂ) :
    I * (c / (x + y * I)) = c / (y + (-x) * I) := by
  have hrotate : (y : ℂ) + -(x : ℂ) * I =
      -I * ((x : ℂ) + (y : ℂ) * I) := by
    apply Complex.ext <;> simp
  change I * (c / ((x : ℂ) + (y : ℂ) * I)) =
    c / ((y : ℂ) + -(x : ℂ) * I)
  rw [hrotate]
  simp [div_eq_mul_inv]
  ring

theorem I_mul_integral_div_add_mul_I
    {a b x : ℝ} (hx : x ≠ 0) (c : ℂ) :
    I * (∫ y : ℝ in a..b, c / (x + y * I)) =
      c * (Real.log (b ^ 2 + (-x) ^ 2) / 2 -
        Real.log (a ^ 2 + (-x) ^ 2) / 2) -
      c * I * (Real.arctan (b / (-x)) - Real.arctan (a / (-x))) := by
  rw [← intervalIntegral.integral_const_mul]
  calc
    (∫ y : ℝ in a..b, I * (c / (x + y * I))) =
        ∫ y : ℝ in a..b, c / (y + (-x) * I) :=
      intervalIntegral.integral_congr fun y _ => I_mul_div_add_mul_I x y c
    _ = _ := by
      simpa using
        (integral_div_add_mul_I (a := a) (b := b)
          (neg_ne_zero.mpr hx) c)

theorem arctan_div_neg_eq_add_of_div_neg {x y : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x / y < 0) :
    Real.arctan (y / -x) = Real.pi / 2 + Real.arctan (x / y) := by
  have hratio : y / x = (x / y)⁻¹ := by field_simp [hx, hy]
  rw [div_neg, Real.arctan_neg, hratio, Real.arctan_inv_of_neg hxy]
  ring

theorem arctan_div_neg_eq_sub_of_div_pos {x y : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : 0 < x / y) :
    Real.arctan (y / -x) = -Real.pi / 2 + Real.arctan (x / y) := by
  have hratio : y / x = (x / y)⁻¹ := by field_simp [hx, hy]
  rw [div_neg, Real.arctan_neg, hratio, Real.arctan_inv_of_pos hxy]
  ring

theorem wedgeIntegral_add_wedgeIntegral_div_of_straddles_zero
    (z w c : ℂ)
    (hzRe : z.re < 0) (hwRe : 0 < w.re)
    (hzIm : z.im < 0) (hwIm : 0 < w.im) :
    Complex.wedgeIntegral z w (fun s => c / s) +
        Complex.wedgeIntegral w z (fun s => c / s) =
      2 * Real.pi * I * c := by
  rw [Complex.wedgeIntegral_add_wedgeIntegral_eq]
  simp only [smul_eq_mul]
  rw [integral_div_add_mul_I hzIm.ne c,
    integral_div_add_mul_I hwIm.ne' c,
    I_mul_integral_div_add_mul_I hwRe.ne' c,
    I_mul_integral_div_add_mul_I hzRe.ne c]
  have h₁ := arctan_div_neg_eq_add_of_div_neg
    hwRe.ne' hzIm.ne (div_neg_of_pos_of_neg hwRe hzIm)
  have h₂ := arctan_div_neg_eq_sub_of_div_pos
    hwRe.ne' hwIm.ne' (div_pos hwRe hwIm)
  have h₃ := arctan_div_neg_eq_sub_of_div_pos
    hzRe.ne hzIm.ne (div_pos_of_neg_of_neg hzRe hzIm)
  have h₄ := arctan_div_neg_eq_add_of_div_neg
    hzRe.ne hwIm.ne' (div_neg_of_neg_of_pos hzRe hwIm)
  rw [h₁, h₂, h₃, h₄]
  push_cast
  ring_nf

end RectangleReciprocalWedgeIntegral

theorem wedgeIntegral_add_wedgeIntegral_div_sub_eq_two_pi_I_mul
    (z w p c : ℂ)
    (hzRe : z.re < p.re) (hpRe : p.re < w.re)
    (hzIm : z.im < p.im) (hpIm : p.im < w.im) :
    Complex.wedgeIntegral z w (fun s => c / (s - p)) +
        Complex.wedgeIntegral w z (fun s => c / (s - p)) =
      2 * Real.pi * I * c := by
  rw [wedgeIntegral_comp_sub (fun s => c / s) z w p,
    wedgeIntegral_comp_sub (fun s => c / s) w z p]
  apply wedgeIntegral_add_wedgeIntegral_div_of_straddles_zero
  · simpa using sub_neg.mpr hzRe
  · simpa using sub_pos.mpr hpRe
  · simpa using sub_neg.mpr hzIm
  · simpa using sub_pos.mpr hpIm

end

section
open Complex

section RectangleFinitePrincipalPartSum
theorem continuous_horizontal_principal_part
    (c p : ℂ) (y : ℝ) (hy : y ≠ p.im) :
    Continuous (fun x : ℝ => c / ((x : ℂ) + y * I - p)) := by
  have hnum : Continuous (fun _ : ℝ => c) := continuous_const
  have hden : Continuous (fun x : ℝ => (x : ℂ) + y * I - p) :=
    (continuous_ofReal.add continuous_const).sub continuous_const
  refine hnum.div hden fun x h => hy ?_
  simpa using congrArg Complex.im (sub_eq_zero.mp h)

theorem continuous_vertical_principal_part
    (c p : ℂ) (x : ℝ) (hx : x ≠ p.re) :
    Continuous (fun y : ℝ => c / ((x : ℂ) + y * I - p)) := by
  have hnum : Continuous (fun _ : ℝ => c) := continuous_const
  have hden : Continuous (fun y : ℝ => (x : ℂ) + y * I - p) :=
    (continuous_const.add (continuous_ofReal.mul continuous_const)).sub continuous_const
  refine hnum.div hden fun y h => hx ?_
  simpa using congrArg Complex.re (sub_eq_zero.mp h)

end RectangleFinitePrincipalPartSum

theorem
    wedgeIntegral_add_wedgeIntegral_finset_sum_div_sub_eq_two_pi_I_mul_sum
    (z w : ℂ) (P : Finset ℂ) (c : ℂ → ℂ)
    (hP : ∀ p ∈ P,
      z.re < p.re ∧ p.re < w.re ∧ z.im < p.im ∧ p.im < w.im) :
    Complex.wedgeIntegral z w (fun s => ∑ p ∈ P, c p / (s - p)) +
        Complex.wedgeIntegral w z (fun s => ∑ p ∈ P, c p / (s - p)) =
      (2 * Real.pi * I) * ∑ p ∈ P, c p := by
  classical
  have hbottom : ∀ p ∈ P,
      IntervalIntegrable
        (fun x : ℝ => c p / ((x : ℂ) + z.im * I - p)) volume z.re w.re := by
    intro p hp
    exact (continuous_horizontal_principal_part (c p) p z.im
      (ne_of_lt (hP p hp).2.2.1)).intervalIntegrable _ _
  have htop : ∀ p ∈ P,
      IntervalIntegrable
        (fun x : ℝ => c p / ((x : ℂ) + w.im * I - p)) volume w.re z.re := by
    intro p hp
    exact (continuous_horizontal_principal_part (c p) p w.im
      (ne_of_gt (hP p hp).2.2.2)).intervalIntegrable _ _
  have hright : ∀ p ∈ P,
      IntervalIntegrable
        (fun y : ℝ => c p / ((w.re : ℂ) + y * I - p)) volume z.im w.im := by
    intro p hp
    exact (continuous_vertical_principal_part (c p) p w.re
      (ne_of_gt (hP p hp).2.1)).intervalIntegrable _ _
  have hleft : ∀ p ∈ P,
      IntervalIntegrable
        (fun y : ℝ => c p / ((z.re : ℂ) + y * I - p)) volume w.im z.im := by
    intro p hp
    exact (continuous_vertical_principal_part (c p) p z.re
      (ne_of_lt (hP p hp).1)).intervalIntegrable _ _
  have hzw :
      Complex.wedgeIntegral z w (fun s => ∑ p ∈ P, c p / (s - p)) =
        ∑ p ∈ P, Complex.wedgeIntegral z w (fun s => c p / (s - p)) := by
    simp only [Complex.wedgeIntegral]
    rw [intervalIntegral.integral_finsetSum hbottom,
      intervalIntegral.integral_finsetSum hright]
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  have hwz :
      Complex.wedgeIntegral w z (fun s => ∑ p ∈ P, c p / (s - p)) =
        ∑ p ∈ P, Complex.wedgeIntegral w z (fun s => c p / (s - p)) := by
    simp only [Complex.wedgeIntegral]
    rw [intervalIntegral.integral_finsetSum htop,
      intervalIntegral.integral_finsetSum hleft]
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  rw [hzw, hwz, ← Finset.sum_add_distrib]
  calc
    (∑ p ∈ P, (Complex.wedgeIntegral z w (fun s => c p / (s - p)) +
        Complex.wedgeIntegral w z (fun s => c p / (s - p)))) =
        ∑ p ∈ P, (2 * Real.pi * I) * c p := by
      apply Finset.sum_congr rfl
      intro p hp
      exact wedgeIntegral_add_wedgeIntegral_div_sub_eq_two_pi_I_mul z w p (c p)
        (hP p hp).1 (hP p hp).2.1 (hP p hp).2.2.1 (hP p hp).2.2.2
    _ = (2 * Real.pi * I) * ∑ p ∈ P, c p := by
      rw [Finset.mul_sum]

end

section
open Complex Set
open scoped Interval

section DirichletExplicitFormulaRectangleBoundary

theorem intervalIntegrable_horizontal_of_continuousOn_rectangle
    {F : ℂ → ℂ} {z w : ℂ}
    (hF : ContinuousOn F (Complex.Rectangle z w))
    {y : ℝ} (hy : y ∈ [[z.im, w.im]]) :
    IntervalIntegrable (fun t : ℝ => F ((t : ℂ) + y * I))
      volume z.re w.re := by
  apply ContinuousOn.intervalIntegrable
  apply hF.comp
  · exact (Complex.continuous_ofReal.add continuous_const).continuousOn
  · intro t ht
    simpa [Complex.Rectangle, Complex.mem_reProdIm] using And.intro ht hy

theorem intervalIntegrable_vertical_of_continuousOn_rectangle
    {F : ℂ → ℂ} {z w : ℂ}
    (hF : ContinuousOn F (Complex.Rectangle z w))
    {x : ℝ} (hx : x ∈ [[z.re, w.re]]) :
    IntervalIntegrable (fun t : ℝ => F ((x : ℂ) + t * I))
      volume z.im w.im := by
  apply ContinuousOn.intervalIntegrable
  apply hF.comp
  · exact (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).continuousOn
  · intro t ht
    simpa [Complex.Rectangle, Complex.mem_reProdIm] using And.intro hx ht

theorem intervalIntegrable_horizontal_principalPartSum
    (P : Finset ℂ) (c : ℂ → ℂ) (y a b : ℝ)
    (hy : ∀ p ∈ P, y ≠ p.im) :
    IntervalIntegrable
      (fun t : ℝ => ∑ p ∈ P, c p / ((t : ℂ) + y * I - p))
      volume a b := by
  rw [← Finset.sum_fn]
  apply IntervalIntegrable.sum P
  intro p hp
  exact (continuous_horizontal_principal_part (c p) p y
    (hy p hp)).intervalIntegrable a b

theorem intervalIntegrable_vertical_principalPartSum
    (P : Finset ℂ) (c : ℂ → ℂ) (x a b : ℝ)
    (hx : ∀ p ∈ P, x ≠ p.re) :
    IntervalIntegrable
      (fun t : ℝ => ∑ p ∈ P, c p / ((x : ℂ) + t * I - p))
      volume a b := by
  rw [← Finset.sum_fn]
  apply IntervalIntegrable.sum P
  intro p hp
  exact (continuous_vertical_principal_part (c p) p x
    (hx p hp)).intervalIntegrable a b

end DirichletExplicitFormulaRectangleBoundary

theorem
  wedgeIntegral_add_wedgeIntegral_dirichletExplicitFormulaIntegrand_eq_mul_sum_candidateContribution
    {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N)
    (x : ℝ) (z w : ℂ)
    (hP : ∀ rho ∈
      dirichletExplicitFormulaCandidateSingularitiesFinset chi z w,
        z.re < rho.re ∧ rho.re < w.re ∧
          z.im < rho.im ∧ rho.im < w.im) :
    Complex.wedgeIntegral z w
          (dirichletExplicitFormulaIntegrand chi x) +
        Complex.wedgeIntegral w z
          (dirichletExplicitFormulaIntegrand chi x) =
      (2 * Real.pi * Complex.I) *
        ∑ rho ∈
          dirichletExplicitFormulaCandidateSingularitiesFinset chi z w,
          dirichletExplicitFormulaCandidateContribution chi x rho := by
  classical
  let P := dirichletExplicitFormulaCandidateSingularitiesFinset chi z w
  let c : ℂ → ℂ := dirichletExplicitFormulaCandidateContribution chi x
  let f : ℂ → ℂ := dirichletExplicitFormulaIntegrand chi x
  let G : ℂ → ℂ := fun s => ∑ rho ∈ P, c rho / (s - rho)
  change ∀ rho ∈ P,
    z.re < rho.re ∧ rho.re < w.re ∧
      z.im < rho.im ∧ rho.im < w.im at hP
  change Complex.wedgeIntegral z w f + Complex.wedgeIntegral w z f =
    (2 * Real.pi * I) * ∑ rho ∈ P, c rho
  have hinside :
      ({pntCandidate | pntCandidate ∈ Complex.Rectangle (z) (w) ∧
         (((chi) = 1 ∧ pntCandidate = 1) ∨
           ((pntCandidate ≠ 1 ∨ (chi) ≠ 1) ∧
             DirichletCharacter.LFunction (chi) pntCandidate = 0))}) ⊆
        interior (Complex.Rectangle z w) := by
    intro rho hrho
    have hrhoP : rho ∈ P := by
      change rho ∈
        dirichletExplicitFormulaCandidateSingularitiesFinset chi z w
      exact mem_dirichletExplicitFormulaCandidateSingularitiesFinset_iff.mpr hrho
    have hrhoPosition := hP rho hrhoP
    have hre : z.re ≤ w.re :=
      (hrhoPosition.1.trans hrhoPosition.2.1).le
    have him : z.im ≤ w.im :=
      (hrhoPosition.2.2.1.trans hrhoPosition.2.2.2).le
    rw [Complex.Rectangle, Complex.interior_reProdIm,
      uIcc_of_le hre, uIcc_of_le him, interior_Icc, interior_Icc,
      Complex.mem_reProdIm]
    exact ⟨⟨hrhoPosition.1, hrhoPosition.2.1⟩,
      ⟨hrhoPosition.2.2.1, hrhoPosition.2.2.2⟩⟩
  obtain ⟨F, hF, hEq⟩ :=
    exists_differentiableOn_dirichletExplicitFormulaIntegrand_sub_candidatePrincipalParts
      chi x z w hinside
  change Set.EqOn F (fun s => f s - G s) ((P : Set ℂ)ᶜ) at hEq
  have hFbottom :
      IntervalIntegrable (fun t : ℝ => F ((t : ℂ) + z.im * I))
        volume z.re w.re :=
    intervalIntegrable_horizontal_of_continuousOn_rectangle
      (y := z.im) hF.continuousOn left_mem_uIcc
  have hFtop :
      IntervalIntegrable (fun t : ℝ => F ((t : ℂ) + w.im * I))
        volume w.re z.re :=
    (intervalIntegrable_horizontal_of_continuousOn_rectangle
      (y := w.im) hF.continuousOn right_mem_uIcc).symm
  have hFright :
      IntervalIntegrable (fun t : ℝ => F ((w.re : ℂ) + t * I))
        volume z.im w.im :=
    intervalIntegrable_vertical_of_continuousOn_rectangle
      (x := w.re) hF.continuousOn right_mem_uIcc
  have hFleft :
      IntervalIntegrable (fun t : ℝ => F ((z.re : ℂ) + t * I))
        volume w.im z.im :=
    (intervalIntegrable_vertical_of_continuousOn_rectangle
      (x := z.re) hF.continuousOn left_mem_uIcc).symm
  have hGbottom :
      IntervalIntegrable (fun t : ℝ => G ((t : ℂ) + z.im * I))
        volume z.re w.re := by
    apply intervalIntegrable_horizontal_principalPartSum P c
    intro rho hrho
    exact ne_of_lt (hP rho hrho).2.2.1
  have hGtop :
      IntervalIntegrable (fun t : ℝ => G ((t : ℂ) + w.im * I))
        volume w.re z.re := by
    apply intervalIntegrable_horizontal_principalPartSum P c
    intro rho hrho
    exact ne_of_gt (hP rho hrho).2.2.2
  have hGright :
      IntervalIntegrable (fun t : ℝ => G ((w.re : ℂ) + t * I))
        volume z.im w.im := by
    apply intervalIntegrable_vertical_principalPartSum P c
    intro rho hrho
    exact ne_of_gt (hP rho hrho).2.1
  have hGleft :
      IntervalIntegrable (fun t : ℝ => G ((z.re : ℂ) + t * I))
        volume w.im z.im := by
    apply intervalIntegrable_vertical_principalPartSum P c
    intro rho hrho
    exact ne_of_lt (hP rho hrho).1
  have hnotBottom (t : ℝ) : ((t : ℂ) + z.im * I) ∉ P := by
    intro ht
    simpa using (hP _ ht).2.2.1
  have hnotTop (t : ℝ) : ((t : ℂ) + w.im * I) ∉ P := by
    intro ht
    simpa using (hP _ ht).2.2.2
  have hnotRight (t : ℝ) : ((w.re : ℂ) + t * I) ∉ P := by
    intro ht
    simpa using (hP _ ht).2.1
  have hnotLeft (t : ℝ) : ((z.re : ℂ) + t * I) ∉ P := by
    intro ht
    simpa using (hP _ ht).1
  have hdecomp {s : ℂ} (hs : s ∉ P) : f s = F s + G s := by
    have hs' : s ∈ ((P : Set ℂ)ᶜ) := hs
    exact eq_add_of_sub_eq (hEq hs').symm
  have hbottom :
      (∫ t : ℝ in z.re..w.re, f ((t : ℂ) + z.im * I)) =
        ∫ t : ℝ in z.re..w.re,
          F ((t : ℂ) + z.im * I) + G ((t : ℂ) + z.im * I) := by
    apply intervalIntegral.integral_congr
    intro t _ht
    exact hdecomp (hnotBottom t)
  have htop :
      (∫ t : ℝ in w.re..z.re, f ((t : ℂ) + w.im * I)) =
        ∫ t : ℝ in w.re..z.re,
          F ((t : ℂ) + w.im * I) + G ((t : ℂ) + w.im * I) := by
    apply intervalIntegral.integral_congr
    intro t _ht
    exact hdecomp (hnotTop t)
  have hright :
      (∫ t : ℝ in z.im..w.im, f ((w.re : ℂ) + t * I)) =
        ∫ t : ℝ in z.im..w.im,
          F ((w.re : ℂ) + t * I) + G ((w.re : ℂ) + t * I) := by
    apply intervalIntegral.integral_congr
    intro t _ht
    exact hdecomp (hnotRight t)
  have hleft :
      (∫ t : ℝ in w.im..z.im, f ((z.re : ℂ) + t * I)) =
        ∫ t : ℝ in w.im..z.im,
          F ((z.re : ℂ) + t * I) + G ((z.re : ℂ) + t * I) := by
    apply intervalIntegral.integral_congr
    intro t _ht
    exact hdecomp (hnotLeft t)
  have hzw : Complex.wedgeIntegral z w f =
      Complex.wedgeIntegral z w F + Complex.wedgeIntegral z w G := by
    simp only [Complex.wedgeIntegral]
    rw [hbottom, hright,
      intervalIntegral.integral_add hFbottom hGbottom,
      intervalIntegral.integral_add hFright hGright]
    simp only [smul_add]
    abel
  have hwz : Complex.wedgeIntegral w z f =
      Complex.wedgeIntegral w z F + Complex.wedgeIntegral w z G := by
    simp only [Complex.wedgeIntegral]
    rw [htop, hleft,
      intervalIntegral.integral_add hFtop hGtop,
      intervalIntegral.integral_add hFleft hGleft]
    simp only [smul_add]
    abel
  have hFzero :
      Complex.wedgeIntegral z w F + Complex.wedgeIntegral w z F = 0 := by
    have hconservative := hF.isConservativeOn z w (fun _ hs => hs)
    rw [hconservative]
    simp
  have hGsum :
      Complex.wedgeIntegral z w G + Complex.wedgeIntegral w z G =
        (2 * Real.pi * I) * ∑ rho ∈ P, c rho := by
    simpa [G] using
      wedgeIntegral_add_wedgeIntegral_finset_sum_div_sub_eq_two_pi_I_mul_sum
        z w P c hP
  calc
    Complex.wedgeIntegral z w f + Complex.wedgeIntegral w z f =
        (Complex.wedgeIntegral z w F + Complex.wedgeIntegral z w G) +
          (Complex.wedgeIntegral w z F + Complex.wedgeIntegral w z G) := by
      rw [hzw, hwz]
    _ = (Complex.wedgeIntegral z w F + Complex.wedgeIntegral w z F) +
        (Complex.wedgeIntegral z w G + Complex.wedgeIntegral w z G) := by
      abel
    _ = (2 * Real.pi * I) * ∑ rho ∈ P, c rho := by
      rw [hFzero, hGsum, zero_add]

end

section
open Complex Set
open scoped Interval

noncomputable def dirichletExplicitFormulaNormalizedRightEdge
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (x U : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
    ∫ t in -U..U,
      dirichletExplicitFormulaIntegrand chi x
        (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I)

noncomputable def dirichletExplicitFormulaShallowContourRemainder
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (x U : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
    (I * (∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
          dirichletExplicitFormulaIntegrand chi x
            ((sigma : ℂ) - U * I)) -
      I * (∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
          dirichletExplicitFormulaIntegrand chi x
            ((sigma : ℂ) + U * I)) +
      (∫ t in -U..U,
        dirichletExplicitFormulaIntegrand chi x
          (((-1 / 2 : ℝ) : ℂ) + t * I)))

theorem dirichletExplicitFormulaNormalizedRightEdge_eq_sum_add_remainder
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    {x U : ℝ} (hx : 1 < x) (hU : 0 < U)
    (hinside : ({pntCandidate |
      pntCandidate ∈ Complex.Rectangle
        ((((-1 / 2 : ℝ) : ℂ) - U * I))
        ((((1 + 1 / Real.log x : ℝ) : ℂ) + U * I)) ∧
                  (((chi) = 1 ∧ pntCandidate = 1) ∨
                    ((pntCandidate ≠ 1 ∨ (chi) ≠ 1) ∧
                      DirichletCharacter.LFunction (chi) pntCandidate = 0))}) ⊆
      interior (Complex.Rectangle
        (((-1 / 2 : ℝ) : ℂ) - U * I)
        (((1 + 1 / Real.log x : ℝ) : ℂ) + U * I))) :
    dirichletExplicitFormulaNormalizedRightEdge chi x U =
      (∑ rho ∈
          dirichletExplicitFormulaShallowCandidateSingularitiesFinset chi x U,
        dirichletExplicitFormulaCandidateContribution chi x rho) +
      dirichletExplicitFormulaShallowContourRemainder chi x U := by
  classical
  let z : ℂ := ((-1 / 2 : ℝ) : ℂ) - U * I
  let w : ℂ := ((1 + 1 / Real.log x : ℝ) : ℂ) + U * I
  let F : ℂ → ℂ := dirichletExplicitFormulaIntegrand chi x
  let S : ℂ :=
    ∑ rho ∈ dirichletExplicitFormulaCandidateSingularitiesFinset chi z w,
      dirichletExplicitFormulaCandidateContribution chi x rho
  let lower : ℂ :=
    ∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
      F ((sigma : ℂ) - U * I)
  let upper : ℂ :=
    ∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
      F ((sigma : ℂ) + U * I)
  let right : ℂ :=
    ∫ t in -U..U,
      F (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I)
  let left : ℂ :=
    ∫ t in -U..U, F (((-1 / 2 : ℝ) : ℂ) + t * I)
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hinvLog : 0 < (Real.log x)⁻¹ := inv_pos.mpr hlog
  have hzwRe : z.re ≤ w.re := by
    dsimp [z, w]
    norm_num
    linarith
  have hzwIm : z.im ≤ w.im := by
    dsimp [z, w]
    norm_num
    linarith
  have hposition : ∀ rho ∈
      dirichletExplicitFormulaCandidateSingularitiesFinset chi z w,
      z.re < rho.re ∧ rho.re < w.re ∧
        z.im < rho.im ∧ rho.im < w.im := by
    intro rho hrho
    have hrhoSet : rho ∈ ({pntCandidate | pntCandidate ∈ Complex.Rectangle (z) (w) ∧
                            (((chi) = 1 ∧ pntCandidate = 1) ∨
                              ((pntCandidate ≠ 1 ∨ (chi) ≠ 1) ∧
                                DirichletCharacter.LFunction (chi) pntCandidate = 0))}) :=
      mem_dirichletExplicitFormulaCandidateSingularitiesFinset_iff.mp hrho
    have hrhoInterior := hinside hrhoSet
    rw [Complex.Rectangle, Complex.interior_reProdIm,
      uIcc_of_le hzwRe, uIcc_of_le hzwIm, interior_Icc, interior_Icc,
      Complex.mem_reProdIm] at hrhoInterior
    exact ⟨hrhoInterior.1.1, hrhoInterior.1.2,
      hrhoInterior.2.1, hrhoInterior.2.2⟩
  have hboundary :=
  wedgeIntegral_add_wedgeIntegral_dirichletExplicitFormulaIntegrand_eq_mul_sum_candidateContribution
      chi x z w hposition
  change Complex.wedgeIntegral z w F + Complex.wedgeIntegral w z F =
    (2 * Real.pi * I) * S at hboundary
  rw [Complex.wedgeIntegral_add_wedgeIntegral_eq] at hboundary
  have hboundary' :
      lower - upper + I * right - I * left =
        (2 * Real.pi * I) * S := by
    simpa [lower, upper, right, left, z, w, ofReal_neg,
      sub_eq_add_neg] using hboundary
  have hIright :
      I * right = (2 * Real.pi * I) * S - lower + upper + I * left := by
    linear_combination hboundary'
  have hmainMul :
      -I * ((2 * Real.pi * I) * S) =
        ((2 * Real.pi : ℝ) : ℂ) * S := by
    calc
      _ = (-I * I) * (((2 * Real.pi : ℝ) : ℂ) * S) := by
        push_cast
        ring
      _ = _ := by rw [neg_mul, I_mul_I]; simp
  have hleftMul : -I * (I * left) = left := by
    rw [← mul_assoc, neg_mul, I_mul_I]
    simp
  have hright :
      right = ((2 * Real.pi : ℝ) : ℂ) * S +
        I * lower - I * upper + left := by
    calc
      _ = -I * (I * right) := by
        rw [← mul_assoc, neg_mul, I_mul_I]
        simp
      _ = -I * ((2 * Real.pi * I) * S - lower + upper + I * left) := by
        rw [hIright]
      _ = _ := by
        rw [mul_add, mul_add, mul_sub]
        rw [hmainMul, hleftMul]
        ring
  have htwoPi : (((2 * Real.pi : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast Real.two_pi_pos.ne'
  have hfinset :
      dirichletExplicitFormulaCandidateSingularitiesFinset chi z w =
        dirichletExplicitFormulaShallowCandidateSingularitiesFinset chi x U := by
    simp [z, w, dirichletExplicitFormulaShallowCandidateSingularitiesFinset,
      abs_of_pos hU]
    norm_num
  rw [dirichletExplicitFormulaNormalizedRightEdge,
    dirichletExplicitFormulaShallowContourRemainder]
  change (((2 * Real.pi : ℝ) : ℂ)⁻¹) * right = _
  rw [hright]
  rw [← hfinset]
  change _ = S + (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
    (I * lower - I * upper + left)
  field_simp [htwoPi]
  ring

theorem norm_dirichletExplicitFormulaShallowContourRemainder_le
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    {x U A C E : ℝ} (hC : 2 ≤ C) (hE : 0 ≤ E)
    (hlower : ‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
        dirichletExplicitFormulaIntegrand chi x
          ((sigma : ℂ) - U * I)‖ ≤ 640 * A * C * E)
    (hupper : ‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
        dirichletExplicitFormulaIntegrand chi x
          ((sigma : ℂ) + U * I)‖ ≤ 640 * A * C * E)
    (hleft : ‖∫ t in -U..U,
        dirichletExplicitFormulaIntegrand chi x
          (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤ 720 * A * E) :
    ‖dirichletExplicitFormulaShallowContourRemainder chi x U‖ ≤
      1640 * A * C * E := by
  let lower : ℂ :=
    ∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
      dirichletExplicitFormulaIntegrand chi x ((sigma : ℂ) - U * I)
  let upper : ℂ :=
    ∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
      dirichletExplicitFormulaIntegrand chi x ((sigma : ℂ) + U * I)
  let left : ℂ :=
    ∫ t in -U..U,
      dirichletExplicitFormulaIntegrand chi x
        (((-1 / 2 : ℝ) : ℂ) + t * I)
  change ‖lower‖ ≤ 640 * A * C * E at hlower
  change ‖upper‖ ≤ 640 * A * C * E at hupper
  change ‖left‖ ≤ 720 * A * E at hleft
  have hAE : 0 ≤ A * E := by
    rcases hE.eq_or_lt with hEzero | hEpos
    · rw [← hEzero]
      simp
    · have hnonneg : 0 ≤ 720 * A * E := (norm_nonneg left).trans hleft
      nlinarith
  have htwoAE_le : 2 * (A * E) ≤ C * (A * E) :=
    mul_le_mul_of_nonneg_right hC hAE
  have hinvNorm : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.two_pi_pos]
    exact inv_le_one_of_one_le₀ (by nlinarith [Real.one_le_pi_div_two])
  have hremainderNorm :
      ‖I * lower - I * upper + left‖ ≤
        ‖lower‖ + ‖upper‖ + ‖left‖ := by
    calc
      ‖I * lower - I * upper + left‖ ≤
          ‖I * lower - I * upper‖ + ‖left‖ := norm_add_le _ _
      _ ≤ (‖I * lower‖ + ‖I * upper‖) + ‖left‖ := by
        gcongr
        exact norm_sub_le _ _
      _ = ‖lower‖ + ‖upper‖ + ‖left‖ := by simp
  have hproduct :
      ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ *
          ‖I * lower - I * upper + left‖ ≤
        1640 * A * C * E := by
    calc
      ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ *
        ‖I * lower - I * upper + left‖ ≤
        1 * ‖I * lower - I * upper + left‖ :=
        mul_le_mul_of_nonneg_right hinvNorm (norm_nonneg _)
      _ ≤ ‖lower‖ + ‖upper‖ + ‖left‖ := by
        simpa using hremainderNorm
      _ ≤ (640 * A * C * E) + (640 * A * C * E) + 720 * A * E := by
        gcongr
      _ ≤ 1640 * A * C * E := by
        nlinarith
  simpa [dirichletExplicitFormulaShallowContourRemainder,
    lower, upper, left, norm_mul] using hproduct

end

section
open Complex

noncomputable local instance shallowMainTermCorrectionDecidable
    (p : Prop) : Decidable p :=
  Classical.propDecidable p

end

section
open Complex

noncomputable local instance (p : Prop) : Decidable p :=
  PrimeGap186.shallowMainTermCorrectionDecidable p

noncomputable def dirichletExplicitFormulaMainZeroTerms
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (x T : ℝ) : ℂ :=
  (if chi = 1 then (x : ℂ) else 0) -
    dirichletNontrivialZeroKernelSum chi x T

noncomputable def dirichletExplicitFormulaShallowMainTermCorrection
    {q : ℕ} (chi : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  if chi = 1 then -1
  else if chi.Even then -(Real.log x : ℂ) else 0

noncomputable def dirichletExplicitFormulaErrorScale
    (x : ℝ) (q : ℕ) (T : ℝ) : ℝ :=
  x * Real.log (x * (q : ℝ)) ^ 2 / T

theorem
    sum_shallowCandidateContribution_eq_mainZeroTerms_add_correction_of_isPrimitive
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (hchi : chi.IsPrimitive) (x T : ℝ) (hx : 1 < x) :
    (∑ rho ∈
        dirichletExplicitFormulaShallowCandidateSingularitiesFinset chi x T,
      dirichletExplicitFormulaCandidateContribution chi x rho) =
      dirichletExplicitFormulaMainZeroTerms chi x T +
        dirichletExplicitFormulaShallowMainTermCorrection chi x := by
  rw [sum_dirichletExplicitFormulaShallowCandidateContribution_eq_of_isPrimitive
    chi hchi x T hx]
  classical
  by_cases hchiOne : chi = 1
  · simp [dirichletExplicitFormulaMainZeroTerms,
      dirichletExplicitFormulaShallowMainTermCorrection, hchiOne]
    ring
  · by_cases heven : chi.Even
    · simp [dirichletExplicitFormulaMainZeroTerms,
        dirichletExplicitFormulaShallowMainTermCorrection, hchiOne, heven]
      ring
    · simp [dirichletExplicitFormulaMainZeroTerms,
        dirichletExplicitFormulaShallowMainTermCorrection, hchiOne, heven]

end

section
open Complex

noncomputable local instance (p : Prop) : Decidable p :=
  PrimeGap186.shallowMainTermCorrectionDecidable p

section DirichletExplicitFormulaShallowCorrection
theorem norm_dirichletExplicitFormulaShallowMainTermCorrection_eq
    {q : ℕ} (chi : DirichletCharacter ℂ q)
    {x : ℝ} (hx : 1 < x) :
    ‖dirichletExplicitFormulaShallowMainTermCorrection chi x‖ =
      if chi = 1 then 1 else if chi.Even then Real.log x else 0 := by
  classical
  have hlog : 0 < Real.log x := Real.log_pos hx
  by_cases hchiOne : chi = 1
  · simp [dirichletExplicitFormulaShallowMainTermCorrection, hchiOne]
  · by_cases heven : chi.Even
    · simp [dirichletExplicitFormulaShallowMainTermCorrection,
        hchiOne, heven, Complex.norm_real, abs_of_pos hlog]
    · simp [dirichletExplicitFormulaShallowMainTermCorrection,
        hchiOne, heven]

end DirichletExplicitFormulaShallowCorrection
end

section
open Complex

noncomputable local instance (p : Prop) : Decidable p :=
  PrimeGap186.shallowMainTermCorrectionDecidable p
theorem norm_dirichletExplicitFormulaShallowMainTermCorrection_le_two_mul_log
    {q : ℕ} (chi : DirichletCharacter ℂ q)
    {x : ℝ} (hx : 2 ≤ x) :
    ‖dirichletExplicitFormulaShallowMainTermCorrection chi x‖ ≤
      2 * Real.log x := by
  have hxone : 1 < x := lt_of_lt_of_le one_lt_two hx
  rw [norm_dirichletExplicitFormulaShallowMainTermCorrection_eq chi hxone]
  have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos
      (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢
    exact h
  have hlogmono : Real.log 2 ≤ Real.log x :=
    Real.log_le_log (by norm_num) hx
  have hone : (1 : ℝ) ≤ 2 * Real.log x := by linarith
  have hlog : 0 ≤ Real.log x := (Real.log_pos hxone).le
  classical
  by_cases hchiOne : chi = 1
  · simp [hchiOne, hone]
  · by_cases heven : chi.Even
    · simp only [ite_eq_right hchiOne, ite_eq_left heven]
      linarith
    · simp [hchiOne, heven, hlog]

theorem
    norm_dirichletExplicitFormulaShallowMainTermCorrection_le_four_mul_errorScale
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    {x T : ℝ} (hT : 2 ≤ T) (hTx : T ≤ x) :
    ‖dirichletExplicitFormulaShallowMainTermCorrection chi x‖ ≤
      4 * dirichletExplicitFormulaErrorScale x q T := by
  have hx : 2 ≤ x := hT.trans hTx
  have hxpos : 0 < x := zero_lt_two.trans_le hx
  have hTpos : 0 < T := zero_lt_two.trans_le hT
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hxqx : x ≤ x * (q : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left hq hxpos.le
  have hlogxProduct : Real.log x ≤ Real.log (x * (q : ℝ)) :=
    Real.log_le_log hxpos hxqx
  have hlogProductHalf : (1 / 2 : ℝ) ≤
      Real.log (x * (q : ℝ)) := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos
        (show (0 : ℝ) < 2 by norm_num)
      norm_num at h ⊢
      exact h
    have hlogTwoX : Real.log 2 ≤ Real.log x :=
      Real.log_le_log (by norm_num) hx
    linarith
  have hxT : 1 ≤ x / T :=
    (le_div_iff₀ hTpos).2 (by simpa using hTx)
  have hlogxLeSquare :
      2 * Real.log x ≤ 4 * Real.log (x * (q : ℝ)) ^ 2 := by
    have hlinear : 2 * Real.log x ≤
        2 * Real.log (x * (q : ℝ)) := by linarith
    have hsquare : 2 * Real.log (x * (q : ℝ)) ≤
        4 * Real.log (x * (q : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg (Real.log (x * (q : ℝ)) - 1 / 2)]
    exact hlinear.trans hsquare
  calc
    ‖dirichletExplicitFormulaShallowMainTermCorrection chi x‖ ≤
        2 * Real.log x :=
      norm_dirichletExplicitFormulaShallowMainTermCorrection_le_two_mul_log
        chi hx
    _ ≤ 4 * Real.log (x * (q : ℝ)) ^ 2 := hlogxLeSquare
    _ ≤ 4 * dirichletExplicitFormulaErrorScale x q T := by
      rw [dirichletExplicitFormulaErrorScale, div_eq_mul_inv, mul_assoc]
      have hratio : 1 ≤ x * T⁻¹ := by
        simpa [div_eq_mul_inv] using hxT
      nlinarith [sq_nonneg (Real.log (x * (q : ℝ)))]

end

section
open scoped Interval

theorem norm_dirichletExplicitFormulaKernel_horizontal_le
    {x sigma t T : ℝ} (hx : 0 < x) (hT : 0 < T) (ht : T ≤ |t|) :
    ‖dirichletExplicitFormulaKernel x
        ((sigma : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (x ^ sigma + 1) / T := by
  let s : ℂ := (sigma : ℂ) + (t : ℂ) * Complex.I
  have hTnorm : T ≤ ‖s‖ := by
    calc
      T ≤ |t| := ht
      _ = |s.im| := by simp [s]
      _ ≤ ‖s‖ := Complex.abs_im_le_norm s
  have hs : s ≠ 0 := by
    intro hs
    rw [hs, norm_zero] at hTnorm
    linarith
  rw [show (sigma : ℂ) + (t : ℂ) * Complex.I = s by rfl,
    dirichletExplicitFormulaKernel_eq_cpow_sub_one_div hx hs,
    Complex.norm_div]
  have hnum : ‖(x : ℂ) ^ s - 1‖ ≤ x ^ sigma + 1 := by
    calc
      ‖(x : ℂ) ^ s - 1‖ ≤ ‖(x : ℂ) ^ s‖ + ‖1‖ := norm_sub_le _ _
      _ = x ^ sigma + 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
        simp [s]
  calc
    ‖(x : ℂ) ^ s - 1‖ / ‖s‖ ≤ (x ^ sigma + 1) / ‖s‖ :=
      div_le_div_of_nonneg_right hnum (norm_nonneg s)
    _ ≤ (x ^ sigma + 1) / T := by
      exact div_le_div_of_nonneg_left (by positivity) hT hTnorm

theorem norm_dirichletExplicitFormulaKernel_horizontal_le_four_mul
    {x sigma t T : ℝ} (hx : 2 ≤ x)
    (hsigma : sigma ≤ 1 + 1 / Real.log x)
    (hT : 0 < T) (ht : T ≤ |t|) :
    ‖dirichletExplicitFormulaKernel x
        ((sigma : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 4 * x / T := by
  have hxpos : 0 < x := by linarith
  have hxone : 1 ≤ x := by linarith
  have hxne : x ≠ 1 := by linarith
  have hpow : x ^ sigma ≤ x ^ (1 + 1 / Real.log x) :=
    Real.rpow_le_rpow_of_exponent_le hxone hsigma
  have hnum : x ^ sigma + 1 ≤ 4 * x := by
    calc
      x ^ sigma + 1 ≤ x ^ (1 + 1 / Real.log x) + 1 :=
        (add_le_add) hpow le_rfl
      _ = x * Real.exp 1 + 1 := by
        rw [Real.rpow_add hxpos, Real.rpow_one, one_div,
          Real.rpow_inv_log hxpos hxne]
      _ ≤ x * 3 + x :=
        (add_le_add)
          (mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le hxpos.le) hxone
      _ = 4 * x := by ring
  refine (norm_dirichletExplicitFormulaKernel_horizontal_le hxpos hT ht).trans ?_
  exact div_le_div_of_nonneg_right hnum hT.le

theorem norm_intervalIntegral_dirichletExplicitFormulaIntegrand_horizontal_le
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    {x a b t T K : ℝ} (hx : 2 ≤ x) (hab : a ≤ b)
    (hb : b ≤ 1 + 1 / Real.log x) (hT : 0 < T) (ht : T ≤ |t|)
    (hK : 0 ≤ K)
    (hIntegrable : IntervalIntegrable
      (fun r : ℝ => dirichletExplicitFormulaIntegrand chi x
        ((r : ℂ) + (t : ℂ) * Complex.I)) MeasureTheory.volume a b)
    (hLogDeriv : ∀ r ∈ Set.Icc a b,
      ‖logDeriv (DirichletCharacter.LFunction chi)
        ((r : ℂ) + (t : ℂ) * Complex.I)‖ ≤ K) :
    ‖∫ r in a..b,
        dirichletExplicitFormulaIntegrand chi x
          ((r : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (4 * K * x / T) * (b - a) := by
  have hpoint : ∀ r ∈ Set.Icc a b,
      ‖dirichletExplicitFormulaIntegrand chi x
        ((r : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 4 * K * x / T := by
    intro r hr
    have hrUpper : r ≤ 1 + 1 / Real.log x := hr.2.trans hb
    have hkernel :=
      norm_dirichletExplicitFormulaKernel_horizontal_le_four_mul
        hx hrUpper hT ht
    have hlog := hLogDeriv r hr
    rw [dirichletExplicitFormulaIntegrand, norm_mul, norm_neg]
    calc
      ‖logDeriv (DirichletCharacter.LFunction chi)
          ((r : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖dirichletExplicitFormulaKernel x
            ((r : ℂ) + (t : ℂ) * Complex.I)‖ ≤ K * (4 * x / T) :=
        mul_le_mul hlog hkernel (norm_nonneg _) hK
      _ = 4 * K * x / T := by ring
  calc
    ‖∫ r in a..b,
        dirichletExplicitFormulaIntegrand chi x
          ((r : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        ∫ r in a..b,
          ‖dirichletExplicitFormulaIntegrand chi x
            ((r : ℂ) + (t : ℂ) * Complex.I)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ _r in a..b, 4 * K * x / T :=
      intervalIntegral.integral_mono_on hab hIntegrable.norm
        intervalIntegrable_const hpoint
    _ = (4 * K * x / T) * (b - a) := by
      rw [intervalIntegral.integral_const]
      simp [smul_eq_mul]
      ring

end

section
open Complex Set

noncomputable def dirichletNontrivialLFunctionZeroShellFinset
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (T U : ℝ) : Finset ℂ :=
  dirichletNontrivialLFunctionZerosFinset chi U \
    dirichletNontrivialLFunctionZerosFinset chi T

theorem dirichletNontrivialZeroKernelSum_sub_eq_sum_zeroShell
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (x : ℝ) {T U : ℝ} (hT : 0 ≤ T) (hTU : T ≤ U) :
    dirichletNontrivialZeroKernelSum chi x U -
        dirichletNontrivialZeroKernelSum chi x T =
      ∑ rho ∈ dirichletNontrivialLFunctionZeroShellFinset chi T U,
        (analyticOrderNatAt
          (DirichletCharacter.LFunction chi) rho : ℂ) *
            dirichletExplicitFormulaKernel x rho := by
  have hsubset :
      dirichletNontrivialLFunctionZerosFinset chi T ⊆
        dirichletNontrivialLFunctionZerosFinset chi U := by
    intro rho hrho
    rw [mem_dirichletNontrivialLFunctionZerosFinset_iff] at hrho ⊢
    refine ⟨hrho.1, ?_⟩
    rw [abs_of_nonneg (hT.trans hTU)]
    have hrhoT : |rho.im| ≤ T := by
      simpa [abs_of_nonneg hT] using hrho.2
    exact hrhoT.trans hTU
  rw [dirichletNontrivialZeroKernelSum,
    dirichletNontrivialZeroKernelSum,
    dirichletNontrivialLFunctionZeroShellFinset]
  exact (Finset.sum_sdiff_eq_sub hsubset).symm

theorem norm_dirichletExplicitFormulaKernel_le_two_mul_x_div_of_mem_zeroShell
    {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q}
    {x T U : ℝ} (hx : 2 ≤ x) (hT : 2 ≤ T) {rho : ℂ}
    (hrho : rho ∈
      dirichletNontrivialLFunctionZeroShellFinset chi T U) :
    ‖dirichletExplicitFormulaKernel x rho‖ ≤ 2 * x / T := by
  have hrhoU := (Finset.mem_sdiff.mp hrho).1
  have hzero :=
    (mem_dirichletNontrivialLFunctionZerosFinset_iff.mp hrhoU).1
  have hheight : T ≤ |rho.im| := by
    have hrhoT := (Finset.mem_sdiff.mp hrho).2
    by_contra hnot
    apply hrhoT
    rw [mem_dirichletNontrivialLFunctionZerosFinset_iff,
      abs_of_nonneg (show 0 ≤ T by linarith)]
    exact ⟨hzero, le_of_not_ge hnot⟩
  have hkernel :
      ‖dirichletExplicitFormulaKernel x rho‖ ≤
        (x ^ rho.re + 1) / T := by
    simpa only [Complex.re_add_im] using
      (norm_dirichletExplicitFormulaKernel_horizontal_le
        (x := x) (sigma := rho.re) (t := rho.im) (T := T)
        (by linarith) (by linarith) hheight)
  have hpow : x ^ rho.re ≤ x := by
    calc
      x ^ rho.re ≤ x ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hzero.2.2.le
      _ = x := Real.rpow_one x
  have hnum : x ^ rho.re + 1 ≤ 2 * x := by
    linarith [show (1 : ℝ) ≤ x by linarith]
  exact hkernel.trans
    (div_le_div_of_nonneg_right hnum (show 0 ≤ T by linarith))

theorem
    norm_dirichletNontrivialZeroKernelSum_sub_le_zeroShellMultiplicity
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    {x T U : ℝ} (hx : 2 ≤ x) (hT : 2 ≤ T)
    (hU : U ∈ Set.Icc T (T + 1)) :
    ‖dirichletNontrivialZeroKernelSum chi x U -
        dirichletNontrivialZeroKernelSum chi x T‖ ≤
      (2 * x / T) *
        ∑ rho ∈ dirichletNontrivialLFunctionZeroShellFinset chi T U,
          (analyticOrderNatAt
            (DirichletCharacter.LFunction chi) rho : ℝ) := by
  rw [dirichletNontrivialZeroKernelSum_sub_eq_sum_zeroShell
    chi x (show 0 ≤ T by linarith) hU.1]
  calc
    _ ≤ ∑ rho ∈ dirichletNontrivialLFunctionZeroShellFinset chi T U,
        (analyticOrderNatAt
          (DirichletCharacter.LFunction chi) rho : ℝ) *
            (2 * x / T) := by
      refine norm_sum_le_of_le _ fun rho hrho => ?_
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left
        (norm_dirichletExplicitFormulaKernel_le_two_mul_x_div_of_mem_zeroShell
          hx hT hrho) (Nat.cast_nonneg _)
    _ = (2 * x / T) *
        ∑ rho ∈ dirichletNontrivialLFunctionZeroShellFinset chi T U,
          (analyticOrderNatAt
            (DirichletCharacter.LFunction chi) rho : ℝ) := by
      rw [← Finset.sum_mul]
      ring

noncomputable def dirichletNontrivialLFunctionZeroWindowFinset
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (t : ℝ) : Finset ℂ :=
  (dirichletNontrivialLFunctionZerosFinset chi (|t| + 1)).filter
    fun rho => |rho.im - t| ≤ 1

end

section
open Complex Set

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
@[simp] theorem mem_dirichletNontrivialLFunctionZeroShellFinset_iff
    {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q}
    {T U : ℝ} (hT : 0 ≤ T) (hTU : T ≤ U) {rho : ℂ} :
    rho ∈ dirichletNontrivialLFunctionZeroShellFinset chi T U ↔
      (DirichletCharacter.LFunction chi rho = 0 ∧
        0 < rho.re ∧ rho.re < 1) ∧
        T < |rho.im| ∧ |rho.im| ≤ U := by
  rw [dirichletNontrivialLFunctionZeroShellFinset, Finset.mem_sdiff,
    mem_dirichletNontrivialLFunctionZerosFinset_iff,
    mem_dirichletNontrivialLFunctionZerosFinset_iff,
    abs_of_nonneg hT, abs_of_nonneg (hT.trans hTU)]
  constructor
  · rintro ⟨⟨hzero, hupper⟩, hnotLower⟩
    refine ⟨hzero, ?_, hupper⟩
    by_contra hlower
    exact hnotLower ⟨hzero, le_of_not_gt hlower⟩
  · rintro ⟨hzero, hlower, hupper⟩
    refine ⟨⟨hzero, hupper⟩, ?_⟩
    rintro ⟨_, hlower'⟩
    exact (not_lt_of_ge hlower') hlower

theorem IsDirichletNontrivialLFunctionZero.dist_two_add_mul_I_le_six
    {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q}
    {rho : ℂ} (hrho : DirichletCharacter.LFunction chi rho = 0 ∧
      0 < rho.re ∧ rho.re < 1)
    {t : ℝ} (hheight : |rho.im - t| ≤ 1) :
    dist rho ((2 : ℂ) + t * Complex.I) ≤ 6 :=
  (Metric.mem_closedBall.mp
    (mem_closedBall_three_of_openStrip_of_localHeight
      hrho.2.1 hrho.2.2 hheight)).trans (by norm_num)

end

theorem sum_natCast_le_finsum_intCast_pair
    {α : Type*} (S : Finset α) (m : α → ℕ)
    (D₁ D₂ : α → ℤ)
    (hD₁finite : D₁.support.Finite) (hD₂finite : D₂.support.Finite)
    (hD₁nonneg : 0 ≤ D₁) (hD₂nonneg : 0 ≤ D₂)
    (hm : ∀ a ∈ S, (m a : ℤ) ≤ D₁ a + D₂ a) :
    (∑ a ∈ S, (m a : ℝ)) ≤
      ((∑ᶠ a, D₁ a : ℤ) : ℝ) + ((∑ᶠ a, D₂ a : ℤ) : ℝ) := by
  have hs₁ : Summable D₁ := summable_of_hasFiniteSupport hD₁finite
  have hs₂ : Summable D₂ := summable_of_hasFiniteSupport hD₂finite
  have hb := (hs₁.add hs₂).sum_le_tsum S
    (fun a _ => add_nonneg (hD₁nonneg a) (hD₂nonneg a))
  rw [hs₁.tsum_add hs₂, tsum_eq_finsum hD₁finite, tsum_eq_finsum hD₂finite] at hb
  exact_mod_cast (Finset.sum_le_sum hm).trans hb

section
open Complex Set

theorem
    exists_nat_sum_dirichletNontrivialZeroShellMultiplicity_primitive_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q], 1 < q →
        ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ (T U : ℝ), 2 ≤ T → U ∈ Set.Icc T (T + 1) →
            (∑ rho ∈
                dirichletNontrivialLFunctionZeroShellFinset chi T U,
              (analyticOrderNatAt
                (DirichletCharacter.LFunction chi) rho : ℝ)) ≤
              4 * (A : ℝ) * Real.log ((q : ℝ) * (T + 2)) := by
  obtain ⟨A, hA, hmass⟩ :=
    exists_nat_finsum_divisor_LFunction_radiusSix_le
  refine ⟨A, hA, ?_⟩
  intro q _ hq chi hchi T U hT hU
  let Dplus : ℂ → ℤ :=
    MeromorphicOn.divisor (DirichletCharacter.LFunction chi)
      (closedBall ((2 : ℂ) + T * I) 6)
  let Dminus : ℂ → ℤ :=
    MeromorphicOn.divisor (DirichletCharacter.LFunction chi)
      (closedBall ((2 : ℂ) + ((-T : ℝ) : ℂ) * I) 6)
  have hchiNe : chi ≠ 1 := character_ne_one_of_isPrimitive hq chi hchi
  have hDplusFinite : Dplus.support.Finite := by
    simpa [Dplus] using divisor_LFunction_closedBall_support_finite
      hchiNe ((2 : ℂ) + T * I) 6
  have hDminusFinite : Dminus.support.Finite := by
    simpa [Dminus] using divisor_LFunction_closedBall_support_finite
      hchiNe ((2 : ℂ) + ((-T : ℝ) : ℂ) * I) 6
  have hDplusNonneg : 0 ≤ Dplus := by
    intro rho
    exact (divisor_LFunction_nonneg hchiNe
      (closedBall ((2 : ℂ) + T * I) 6)) rho
  have hDminusNonneg : 0 ≤ Dminus := by
    intro rho
    exact (divisor_LFunction_nonneg hchiNe
      (closedBall ((2 : ℂ) + ((-T : ℝ) : ℂ) * I) 6)) rho
  have hcoeff : ∀ rho ∈
      dirichletNontrivialLFunctionZeroShellFinset chi T U,
      (analyticOrderNatAt
          (DirichletCharacter.LFunction chi) rho : ℤ) ≤
        Dplus rho + Dminus rho := by
    intro rho hrho
    obtain ⟨hzero, hlower, hupper⟩ :=
      (mem_dirichletNontrivialLFunctionZeroShellFinset_iff
        (show 0 ≤ T by linarith) hU.1).mp hrho
    by_cases him : 0 ≤ rho.im
    · rw [abs_of_nonneg him] at hlower hupper
      have hheight : |rho.im - T| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hU.2]
      have hdisk := IsDirichletNontrivialLFunctionZero.dist_two_add_mul_I_le_six
          hzero hheight
      have hDplus : Dplus rho =
          (analyticOrderNatAt
            (DirichletCharacter.LFunction chi) rho : ℤ) := by
        have happly := divisor_LFunction_radiusSix_apply hq chi hchi T rho
        rw [ite_eq_left hdisk] at happly
        simpa [Dplus] using happly
      rw [hDplus]
      exact le_add_of_nonneg_right (hDminusNonneg rho)
    · have himNonpos : rho.im ≤ 0 := le_of_not_ge him
      rw [abs_of_nonpos himNonpos] at hlower hupper
      have hheight : |rho.im - (-T)| ≤ 1 := by
        rw [sub_neg_eq_add, abs_le]
        constructor <;> linarith [hU.2]
      have hdisk := IsDirichletNontrivialLFunctionZero.dist_two_add_mul_I_le_six
          hzero hheight
      have hDminus : Dminus rho =
          (analyticOrderNatAt
            (DirichletCharacter.LFunction chi) rho : ℤ) := by
        have happly := divisor_LFunction_radiusSix_apply hq chi hchi (-T) rho
        rw [ite_eq_left hdisk] at happly
        simpa [Dminus] using happly
      rw [hDminus]
      exact le_add_of_nonneg_left (hDplusNonneg rho)
  have hsubmass := sum_natCast_le_finsum_intCast_pair
    (dirichletNontrivialLFunctionZeroShellFinset chi T U)
    (fun rho => analyticOrderNatAt
      (DirichletCharacter.LFunction chi) rho)
    Dplus Dminus hDplusFinite hDminusFinite
    hDplusNonneg hDminusNonneg hcoeff
  have hplus : ((∑ᶠ rho, Dplus rho : ℤ) : ℝ) ≤
      2 * (A : ℝ) * Real.log ((q : ℝ) * (T + 2)) := by
    simpa [Dplus, abs_of_nonneg (show 0 ≤ T by linarith)] using
      hmass q hq chi hchi T
  have hminus : ((∑ᶠ rho, Dminus rho : ℤ) : ℝ) ≤
      2 * (A : ℝ) * Real.log ((q : ℝ) * (T + 2)) := by
    simpa [Dminus, abs_of_nonneg (show 0 ≤ T by linarith)] using
      hmass q hq chi hchi (-T)
  calc
    (∑ rho ∈ dirichletNontrivialLFunctionZeroShellFinset chi T U,
        (analyticOrderNatAt
          (DirichletCharacter.LFunction chi) rho : ℝ)) ≤
        ((∑ᶠ rho, Dplus rho : ℤ) : ℝ) +
          ((∑ᶠ rho, Dminus rho : ℤ) : ℝ) := hsubmass
    _ ≤ 2 * (A : ℝ) * Real.log ((q : ℝ) * (T + 2)) +
        2 * (A : ℝ) * Real.log ((q : ℝ) * (T + 2)) :=
      (add_le_add) hplus hminus
    _ = 4 * (A : ℝ) * Real.log ((q : ℝ) * (T + 2)) := by ring

section RiemannZetaRadiusTwelve
theorem radiusTwelveRiemannZetaSphere_geometry
    (t : ℝ) (z : ℂ)
    (hz : z ∈ sphere ((2 : ℂ) + t * I) 12) :
    -(10 : ℝ) ≤ z.re ∧ z.re ≤ 14 ∧
      |z.im| + 2 ≤ 7 * (|t| + 2) ∧
        ‖z‖ ≤ 7 * (|t| + 2) := by
  obtain ⟨hlo, hhi, him⟩ :=
    radiusTwelveSphere_geometry t z hz
  refine ⟨hlo, hhi, him, ?_⟩
  have hn := norm_le_of_mem_closedBall (sphere_subset_closedBall hz)
  have hc : ‖(2 : ℂ) + t * I‖ ≤ 2 + |t| := by
    simpa [Real.norm_eq_abs] using norm_add_le (2 : ℂ) ((t : ℂ) * I)
  linarith only [hn, hc, abs_nonneg t]

theorem exists_pos_norm_riemannZeta₁_closedBall_one_le_radiusTwelve :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖riemannZeta₁ z‖ ≤ C :=
  exists_pos_norm_riemannZeta₁_closedBall_one_le

end RiemannZetaRadiusTwelve

theorem exists_nat_norm_riemannZeta₁_radiusTwelveSphere_le :
    ∃ E : ℕ, 1 ≤ E ∧
      ∀ (t : ℝ) (z : ℂ),
        z ∈ sphere ((2 : ℂ) + t * I) 12 →
          ‖riemannZeta₁ z‖ ≤ (|t| + 2) ^ E := by
  obtain ⟨Ccompact, _hCcompact, hcompact⟩ :=
    exists_pos_norm_riemannZeta₁_closedBall_one_le_radiusTwelve
  obtain ⟨Cgamma, hCgamma, hgamma⟩ :=
    exists_norm_gammaFactor_ratio_fixedStrip_le
  let K : ℝ := max Ccompact (8 * Cgamma * 7 ^ 11)
  obtain ⟨n : ℕ, hn⟩ := exists_nat_ge K
  refine ⟨n + 21, by omega, ?_⟩
  intro t z hz
  obtain ⟨hzlo, _hzhi, hzheight, hznorm⟩ :=
    radiusTwelveRiemannZetaSphere_geometry t z hz
  let T : ℝ := |t| + 2
  have hT2 : (2 : ℝ) ≤ T := by dsimp [T]; linarith [abs_nonneg t]
  have hT1 : (1 : ℝ) ≤ T := one_le_two.trans hT2
  have hT0 : (0 : ℝ) ≤ T := zero_le_one.trans hT1
  have hzsub : ‖z - 1‖ ≤ 8 * T := by
    calc
      ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 7 * T + 1 := add_le_add (by simpa [T] using hznorm) (by norm_num)
      _ ≤ 8 * T := by linarith
  have hKpow : K ≤ T ^ n := by
    calc
      K ≤ (n : ℝ) := hn
      _ ≤ 2 ^ n := natCast_le_two_pow n
      _ ≤ T ^ n := pow_le_pow_left₀ (by norm_num) hT2 n
  have h120 : (120 : ℝ) ≤ T ^ 7 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT2 7
    norm_num at h ⊢
    linarith
  by_cases hright : (1 / 2 : ℝ) ≤ z.re
  · have habel := norm_riemannZeta₁_le_abel z (by linarith)
    have hrightBound : ‖riemannZeta₁ z‖ ≤ T ^ 9 := by
      calc
        ‖riemannZeta₁ z‖ ≤ ‖z‖ + ‖z‖ * ‖z - 1‖ / z.re := habel
        _ ≤ 7 * T + (7 * T) * (8 * T) / (1 / 2 : ℝ) := by gcongr
        _ = 7 * T + 112 * T ^ 2 := by ring
        _ ≤ 120 * T ^ 2 := by nlinarith [sq_nonneg T]
        _ ≤ T ^ 7 * T ^ 2 :=
          mul_le_mul_of_nonneg_right h120 (sq_nonneg T)
        _ = T ^ 9 := by ring
    exact hrightBound.trans (pow_le_pow_right₀ hT1 (by omega))
  · have hzleft : z.re ≤ (1 / 2 : ℝ) := le_of_not_ge hright
    by_cases hzsmall : ‖z‖ ≤ 1
    · have hzball : z ∈ closedBall (0 : ℂ) 1 := by
        simpa [mem_closedBall, dist_zero_right] using hzsmall
      calc
        ‖riemannZeta₁ z‖ ≤ Ccompact := hcompact z hzball
        _ ≤ K := le_max_left _ _
        _ ≤ T ^ n := hKpow
        _ ≤ T ^ (n + 21) := pow_le_pow_right₀ hT1 (by omega)
    · have hz0 : z ≠ 0 := by
        intro h
        subst z
        simp at hzsmall
      have hreflect := riemannZeta₁_eq_reflection_of_re_le z hz0 hzleft
      have hreflectNorm : ‖1 - z‖ ≤ 8 * T := by
        rw [show 1 - z = -(z - 1) by ring, norm_neg]
        exact hzsub
      have hreflectSub : ‖(1 - z) - 1‖ ≤ 7 * T := by
        simpa only [sub_sub_cancel_left, norm_neg] using
          (show ‖z‖ ≤ 7 * T by simpa [T] using hznorm)
      have hreflectAbel :=
        norm_riemannZeta₁_le_abel (1 - z) (by simp; linarith)
      have hreflectBound : ‖riemannZeta₁ (1 - z)‖ ≤ T ^ 9 := by
        calc
          ‖riemannZeta₁ (1 - z)‖ ≤
              ‖1 - z‖ + ‖1 - z‖ * ‖(1 - z) - 1‖ / (1 - z).re :=
            hreflectAbel
          _ ≤ 8 * T + (8 * T) * (7 * T) / (1 / 2 : ℝ) := by
            gcongr
            · simp
              linarith
          _ = 8 * T + 112 * T ^ 2 := by ring
          _ ≤ 120 * T ^ 2 := by nlinarith [sq_nonneg T]
          _ ≤ T ^ 7 * T ^ 2 :=
            mul_le_mul_of_nonneg_right h120 (sq_nonneg T)
          _ = T ^ 9 := by ring
      have hratio : ‖(1 - z) / z‖ ≤ 8 * T := by
        rw [norm_div]
        have hzOne : (1 : ℝ) ≤ ‖z‖ := le_of_not_ge hzsmall
        exact (div_le_iff₀ (norm_pos_iff.mpr hz0)).2 (by
          calc
            ‖1 - z‖ ≤ 8 * T := hreflectNorm
            _ ≤ 8 * T * ‖z‖ :=
              le_mul_of_one_le_right (by positivity) hzOne)
      have hgamma' := hgamma 1 (1 : DirichletCharacter ℂ 1) z hzlo hzleft
      have hgammaBound :
          ‖DirichletCharacter.gammaFactor
                (1 : DirichletCharacter ℂ 1)⁻¹ (1 - z) /
              DirichletCharacter.gammaFactor
                (1 : DirichletCharacter ℂ 1) z‖ ≤
            Cgamma * (7 * T) ^ 11 := by
        exact hgamma'.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity)
            (by simpa [T] using hzheight) 11) hCgamma.le)
      have hinvOne : (1 : DirichletCharacter ℂ 1)⁻¹ = 1 := inv_one
      rw [hinvOne] at hgammaBound
      rw [hreflect, norm_mul, norm_mul]
      calc
        ‖(1 - z) / z‖ * ‖riemannZeta₁ (1 - z)‖ *
              ‖DirichletCharacter.gammaFactor
                    (1 : DirichletCharacter ℂ 1) (1 - z) /
                DirichletCharacter.gammaFactor
                    (1 : DirichletCharacter ℂ 1) z‖ ≤
            (8 * T) * T ^ 9 * (Cgamma * (7 * T) ^ 11) := by gcongr
        _ = (8 * Cgamma * 7 ^ 11) * T ^ 21 := by ring
        _ ≤ K * T ^ 21 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hT0 21)
        _ ≤ T ^ n * T ^ 21 :=
          mul_le_mul_of_nonneg_right hKpow (pow_nonneg hT0 21)
        _ = T ^ (n + 21) := by rw [pow_add]

theorem exists_nat_norm_riemannZeta₁_radiusTwelveSphere_le_exp_mul_center :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (t : ℝ) (z : ℂ),
        z ∈ sphere ((2 : ℂ) + t * I) 12 →
          ‖riemannZeta₁ z‖ ≤
            Real.exp ((A : ℝ) * Real.log (|t| + 2)) *
              ‖riemannZeta₁ ((2 : ℂ) + t * I)‖ := by
  obtain ⟨E, _hE, habsolute⟩ :=
    exists_nat_norm_riemannZeta₁_radiusTwelveSphere_le
  let A := max 37 (E + 2)
  refine ⟨A, Nat.le_max_left 37 (E + 2), ?_⟩
  intro t z hz
  let c : ℂ := (2 : ℂ) + t * I
  let T : ℝ := |t| + 2
  have hT2 : (2 : ℝ) ≤ T := by dsimp [T]; linarith [abs_nonneg t]
  have hTpos : 0 < T := zero_lt_two.trans_le hT2
  have hc1 : c ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [c] at this
  have hzeta : riemannZeta c ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simp [c])
  have hcenter : riemannZeta₁ c = (c - 1) * riemannZeta c := by
    rw [riemannZeta_eq_inv_sub_mul hc1]
    field_simp
  have hcsubNorm : (1 : ℝ) ≤ ‖c - 1‖ := by
    rw [show c - 1 = (1 : ℂ) + t * I by dsimp [c]; ring]
    simpa using Complex.abs_re_le_norm ((1 : ℂ) + t * I)
  have hcsubInv : ‖(c - 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hc1)) |>.2 hcsubNorm
  have hzetaInv : ‖(riemannZeta c)⁻¹‖ ≤ 3 := by
    have h := norm_inv_LFunction_two_add_mul_I_le_three
      (1 : DirichletCharacter ℂ 1) t
    simpa [DirichletCharacter.LFunction_modOne_eq, c] using h
  have hcenterInv : ‖(riemannZeta₁ c)⁻¹‖ ≤ 3 := by
    rw [hcenter, mul_inv_rev, norm_mul]
    nlinarith [mul_le_mul hcsubInv hzetaInv (norm_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 1)]
  have hcenterNe : riemannZeta₁ c ≠ 0 := by
    rw [hcenter]
    exact mul_ne_zero (sub_ne_zero.mpr hc1) hzeta
  have honeCenter : (1 : ℝ) ≤ 3 * ‖riemannZeta₁ c‖ := by
    calc
      (1 : ℝ) = ‖(riemannZeta₁ c)⁻¹ * riemannZeta₁ c‖ := by
        rw [inv_mul_cancel₀ hcenterNe, norm_one]
      _ = ‖(riemannZeta₁ c)⁻¹‖ * ‖riemannZeta₁ c‖ := norm_mul _ _
      _ ≤ 3 * ‖riemannZeta₁ c‖ :=
        mul_le_mul_of_nonneg_right hcenterInv (norm_nonneg _)
  have hTcenter : (1 : ℝ) ≤ T ^ 2 * ‖riemannZeta₁ c‖ := by
    exact honeCenter.trans (mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg T]) (norm_nonneg _))
  have habs : ‖riemannZeta₁ z‖ ≤ T ^ E := by
    simpa [T, c] using habsolute t z (by simpa [c] using hz)
  have hEA : E + 2 ≤ A := Nat.le_max_right 37 (E + 2)
  have hpowEA : T ^ (E + 2) ≤ T ^ A :=
    pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ T) hEA
  have hexp : Real.exp ((A : ℝ) * Real.log T) = T ^ A := by
    rw [Real.exp_nat_mul, Real.exp_log hTpos]
  calc
    ‖riemannZeta₁ z‖ ≤ T ^ E := habs
    _ = T ^ E * 1 := by ring
    _ ≤ T ^ E * (T ^ 2 * ‖riemannZeta₁ c‖) :=
      mul_le_mul_of_nonneg_left hTcenter (pow_nonneg hTpos.le E)
    _ = T ^ (E + 2) * ‖riemannZeta₁ c‖ := by rw [pow_add]; ring
    _ ≤ T ^ A * ‖riemannZeta₁ c‖ :=
      mul_le_mul_of_nonneg_right hpowEA (norm_nonneg _)
    _ = Real.exp ((A : ℝ) * Real.log T) * ‖riemannZeta₁ c‖ := by rw [hexp]
    _ = Real.exp ((A : ℝ) * Real.log (|t| + 2)) *
        ‖riemannZeta₁ ((2 : ℂ) + t * I)‖ := rfl

section RiemannZetaFixedDisk
theorem analyticOnNhd_riemannZeta₁_fixedDisk :
    AnalyticOnNhd ℂ riemannZeta₁ Set.univ :=
  fun z _ => differentiable_riemannZeta₁.analyticAt z

theorem analyticOrderAt_riemannZeta₁_ne_top_fixedDisk (s : ℂ) :
    analyticOrderAt riemannZeta₁ s ≠ ⊤ :=
  analyticOrderAt_riemannZeta₁_ne_top s

end RiemannZetaFixedDisk

theorem divisor_riemannZeta₁_apply_eq_analyticOrderNatAt
    {U : Set ℂ} {s : ℂ} (hsU : s ∈ U) :
    MeromorphicOn.divisor riemannZeta₁ U s =
      (analyticOrderNatAt riemannZeta₁ s : ℤ) := by
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply
    (analyticOnNhd_riemannZeta₁_fixedDisk.mono (Set.subset_univ U)) hsU]
  have hfinite := analyticOrderAt_riemannZeta₁_ne_top_fixedDisk s
  rw [← Nat.cast_analyticOrderNatAt hfinite, ENat.map_natCast,
    WithTop.untop₀_coe]

theorem mem_support_divisor_riemannZeta₁_iff
    {U : Set ℂ} {s : ℂ} (hsU : s ∈ U) :
    s ∈ (MeromorphicOn.divisor riemannZeta₁ U).support ↔
      riemannZeta₁ s = 0 := by
  rw [Function.mem_support,
    MeromorphicOn.AnalyticOnNhd.divisor_apply
      (analyticOnNhd_riemannZeta₁_fixedDisk.mono (Set.subset_univ U)) hsU]
  have htop := analyticOrderAt_riemannZeta₁_ne_top_fixedDisk s
  lift analyticOrderAt riemannZeta₁ s to ℕ using htop with n hn
  simp only [ENat.map_natCast, WithTop.untop₀_coe]
  constructor
  · intro hnInt
    have hnNat : n ≠ 0 := by exact_mod_cast hnInt
    have horder : analyticOrderAt riemannZeta₁ s ≠ 0 := by
      rw [← hn]
      exact_mod_cast hnNat
    exact (differentiable_riemannZeta₁.analyticAt s
      |>.analyticOrderAt_ne_zero).mp horder
  · intro hzero
    have horder : analyticOrderAt riemannZeta₁ s ≠ 0 :=
      (differentiable_riemannZeta₁.analyticAt s
        |>.analyticOrderAt_ne_zero).mpr hzero
    rw [← hn] at horder
    exact_mod_cast horder

theorem divisor_riemannZeta₁_nonneg (U : Set ℂ) :
    0 ≤ MeromorphicOn.divisor riemannZeta₁ U :=
  MeromorphicOn.AnalyticOnNhd.divisor_nonneg
    (analyticOnNhd_riemannZeta₁_fixedDisk.mono (Set.subset_univ U))

theorem divisor_riemannZeta₁_closedBall_support_finite (c : ℂ) (R : ℝ) :
    (MeromorphicOn.divisor riemannZeta₁
      (closedBall c R)).support.Finite :=
  (analyticOnNhd_riemannZeta₁_fixedDisk.mono
      (Set.subset_univ (closedBall c R))).meromorphicOn
    |>.divisor_support_finite_of_subset (isCompact_closedBall c R)
      Set.Subset.rfl

theorem neg_logDeriv_riemannZeta_eq_pole_sub_regularized_of_ne_zero
    (s : ℂ) (hsOne : s ≠ 1) (hsZero : riemannZeta s ≠ 0) :
    -logDeriv riemannZeta s =
      (s - 1)⁻¹ - logDeriv riemannZeta₁ s := by
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hsOne
  have hzetaOne : riemannZeta₁ s ≠ 0 := by
    intro hzero
    have hfactor := riemannZeta_eq_inv_sub_mul hsOne
    rw [hzero, mul_zero] at hfactor
    exact hsZero hfactor
  rw [logDeriv_apply, logDeriv_apply,
    deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hsOne,
    riemannZeta_eq_inv_sub_mul hsOne]
  field_simp [hsub, hzetaOne]
  ring

theorem
    exists_nat_norm_logDeriv_riemannZeta₁_sub_radiusSix_divisor_finsum_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (t : ℝ) (s : ℂ),
        s ∈ closedBall ((2 : ℂ) + t * I) 3 →
          riemannZeta₁ s ≠ 0 →
            ‖logDeriv riemannZeta₁ s -
                ∑ᶠ rho : ℂ,
                  ((MeromorphicOn.divisor riemannZeta₁
                    (closedBall ((2 : ℂ) + t * I) 6)) rho : ℂ) /
                      (s - rho)‖ ≤
              16 * ((A : ℝ) * Real.log (|t| + 2)) / 3 := by
  obtain ⟨A, hA, hgrowth⟩ :=
    exists_nat_norm_riemannZeta₁_radiusTwelveSphere_le_exp_mul_center
  refine ⟨A, hA, ?_⟩
  intro t s hs hfs
  let c : ℂ := (2 : ℂ) + t * I
  let T : ℝ := |t| + 2
  let M : ℝ := (A : ℝ) * Real.log T
  have hT2 : (2 : ℝ) ≤ T := by dsimp [T]; linarith [abs_nonneg t]
  have hM : 0 ≤ M :=
    mul_nonneg (Nat.cast_nonneg A) (Real.log_nonneg (by linarith))
  have hf : AnalyticOnNhd ℂ riemannZeta₁ (closedBall c (4 * (3 : ℝ))) :=
    analyticOnNhd_riemannZeta₁_fixedDisk.mono
      (Set.subset_univ (closedBall c (4 * (3 : ℝ))))
  have hcOne : c ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp [c] at hre
  have hzeta : riemannZeta c ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simp [c])
  have hc : riemannZeta₁ c ≠ 0 := by
    intro hzero
    have hfactor := riemannZeta_eq_inv_sub_mul hcOne
    rw [hzero, mul_zero] at hfactor
    exact hzeta hfactor
  have hbound : ∀ z ∈ sphere c (4 * (3 : ℝ)),
      ‖riemannZeta₁ z‖ ≤ Real.exp M * ‖riemannZeta₁ c‖ := by
    intro z hz
    norm_num at hz
    simpa [c, M, T] using hgrowth t z (by simpa [c] using hz)
  have hfixed := norm_logDeriv_sub_divisor_finsum_le
    (f := riemannZeta₁) (c := c) (s := s) (R := (3 : ℝ)) (M := M)
    (by norm_num) hM hf hc hbound (by simpa [c] using hs) hfs
  rw [show (2 : ℝ) * 3 = 6 by norm_num] at hfixed
  simpa [M, T, mul_assoc] using hfixed

theorem exists_nat_finsum_divisor_riemannZeta₁_radiusSix_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ t : ℝ,
        ((∑ᶠ rho : ℂ,
            MeromorphicOn.divisor riemannZeta₁
              (closedBall ((2 : ℂ) + t * I) 6) rho : ℤ) : ℝ) ≤
          2 * (A : ℝ) * Real.log (|t| + 2) := by
  obtain ⟨A, hA, hgrowth⟩ :=
    exists_nat_norm_riemannZeta₁_radiusTwelveSphere_le_exp_mul_center
  refine ⟨A, hA, ?_⟩
  intro t
  let c : ℂ := (2 : ℂ) + t * I
  let T : ℝ := |t| + 2
  let K : ℝ := (A : ℝ) * Real.log T
  let M : ℝ := Real.exp K * ‖riemannZeta₁ c‖
  have hT2 : (2 : ℝ) ≤ T := by dsimp [T]; linarith [abs_nonneg t]
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hcOne : c ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp [c] at hre
  have hzeta : riemannZeta c ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simp [c])
  have hcenter : riemannZeta₁ c = (c - 1) * riemannZeta c := by
    rw [riemannZeta_eq_inv_sub_mul hcOne]
    field_simp
  have hcsubNorm : (1 : ℝ) ≤ ‖c - 1‖ := by
    rw [show c - 1 = (1 : ℂ) + t * I by dsimp [c]; ring]
    simpa using Complex.abs_re_le_norm ((1 : ℂ) + t * I)
  have hcsubInv : ‖(c - 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hcOne)) |>.2
      hcsubNorm
  have hzetaInv : ‖(riemannZeta c)⁻¹‖ ≤ 3 := by
    have h := norm_inv_LFunction_two_add_mul_I_le_three
      (1 : DirichletCharacter ℂ 1) t
    simpa [DirichletCharacter.LFunction_modOne_eq, c] using h
  have hcenterInv : ‖(riemannZeta₁ c)⁻¹‖ ≤ 3 := by
    rw [hcenter, mul_inv_rev, norm_mul]
    nlinarith [mul_le_mul hcsubInv hzetaInv (norm_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 1)]
  have hc : riemannZeta₁ c ≠ 0 := by
    rw [hcenter]
    exact mul_ne_zero (sub_ne_zero.mpr hcOne) hzeta
  have honeCenter : (1 : ℝ) ≤ 3 * ‖riemannZeta₁ c‖ := by
    calc
      (1 : ℝ) = ‖(riemannZeta₁ c)⁻¹ * riemannZeta₁ c‖ := by
        rw [inv_mul_cancel₀ hc, norm_one]
      _ = ‖(riemannZeta₁ c)⁻¹‖ * ‖riemannZeta₁ c‖ := norm_mul _ _
      _ ≤ 3 * ‖riemannZeta₁ c‖ :=
        mul_le_mul_of_nonneg_right hcenterInv (norm_nonneg _)
  have hKnonneg : 0 ≤ K :=
    mul_nonneg (Nat.cast_nonneg A) (Real.log_nonneg hT1)
  have hexp : Real.exp K = T ^ A := by
    dsimp [K]
    rw [Real.exp_nat_mul, Real.exp_log (by linarith : 0 < T)]
  have hthreeExp : (3 : ℝ) ≤ Real.exp K := by
    rw [hexp]
    have h2A : (2 : ℝ) ^ 2 ≤ T ^ A := by
      calc
        (2 : ℝ) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by norm_num) hT2 2
        _ ≤ T ^ A := pow_le_pow_right₀ hT1 (by omega)
    norm_num at h2A ⊢
    linarith
  have hM : 1 ≤ M := by
    calc
      (1 : ℝ) ≤ 3 * ‖riemannZeta₁ c‖ := honeCenter
      _ ≤ Real.exp K * ‖riemannZeta₁ c‖ :=
        mul_le_mul_of_nonneg_right hthreeExp (norm_nonneg _)
      _ = M := rfl
  have hf : AnalyticOnNhd ℂ riemannZeta₁ (closedBall c |(12 : ℝ)|) :=
    fun z _ => differentiable_riemannZeta₁.analyticAt z
  have hbound : ∀ z ∈ sphere c |(12 : ℝ)|, ‖riemannZeta₁ z‖ ≤ M := by
    intro z hz
    simpa [M, K, T, c] using hgrowth t z (by simpa using hz)
  have hjensen := hf.sum_divisor_le
    (r := (6 : ℝ)) (R := (12 : ℝ)) (M := M)
    (by norm_num) (by norm_num) hM hc hbound
  rw [show |(6 : ℝ)| = 6 by norm_num] at hjensen
  norm_num at hjensen
  have hratio : M / ‖riemannZeta₁ c‖ = Real.exp K := by
    dsimp [M]
    exact mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hc)
  have hquot : K / Real.log 2 ≤ 2 * K := by
    apply (div_le_iff₀ (by positivity : 0 < Real.log 2)).2
    nlinarith [Real.log_two_gt_d9]
  calc
    ((∑ᶠ rho : ℂ,
        MeromorphicOn.divisor riemannZeta₁
          (closedBall ((2 : ℂ) + t * I) 6) rho : ℤ) : ℝ) ≤
        Real.log (M / ‖riemannZeta₁ c‖) / Real.log 2 := by
          simpa [c] using hjensen
    _ = K / Real.log 2 := by rw [hratio, Real.log_exp]
    _ ≤ 2 * K := hquot
    _ = 2 * (A : ℝ) * Real.log (|t| + 2) := by
      simp [K, T]
      ring

end

section
open Complex Set

theorem analyticOrderNatAt_LFunction_modOne_eq_riemannZeta₁_of_ne_one
    {rho : ℂ} (hrho : rho ≠ 1) :
    analyticOrderNatAt
        (DirichletCharacter.LFunction
          (1 : DirichletCharacter ℂ 1)) rho =
      analyticOrderNatAt riemannZeta₁ rho := by
  rw [DirichletCharacter.LFunction_modOne_eq]
  have heq : riemannZeta₁ =ᶠ[𝓝 rho]
      fun s => (s - 1) * riemannZeta s := by
    filter_upwards [eventually_ne_nhds hrho] with s hs
    rw [riemannZeta_eq_inv_sub_mul hs]
    field_simp [sub_ne_zero.mpr hs]
  have hlinear : AnalyticAt ℂ (fun s : ℂ => s - 1) rho := by fun_prop
  have hzeta : AnalyticAt ℂ riemannZeta rho :=
    analyticOn_riemannZeta rho (by simpa using hrho)
  have horder :
      analyticOrderAt riemannZeta₁ rho =
        analyticOrderAt riemannZeta rho := by
    calc
      analyticOrderAt riemannZeta₁ rho =
          analyticOrderAt (fun s => (s - 1) * riemannZeta s) rho :=
        analyticOrderAt_congr heq
      _ = analyticOrderAt (fun s : ℂ => s - 1) rho +
          analyticOrderAt riemannZeta rho :=
        analyticOrderAt_mul hlinear hzeta
      _ = 0 + analyticOrderAt riemannZeta rho := by
        rw [hlinear.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hrho)]
      _ = analyticOrderAt riemannZeta rho := zero_add _
  exact congrArg ENat.toNat horder.symm

theorem
    exists_nat_sum_dirichletNontrivialZeroShellMultiplicity_modOne_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (T U : ℝ), 2 ≤ T → U ∈ Set.Icc T (T + 1) →
        (∑ rho ∈ dirichletNontrivialLFunctionZeroShellFinset
            (1 : DirichletCharacter ℂ 1) T U,
          (analyticOrderNatAt
            (DirichletCharacter.LFunction
              (1 : DirichletCharacter ℂ 1)) rho : ℝ)) ≤
          4 * (A : ℝ) * Real.log (T + 2) := by
  obtain ⟨A, hA, hmass⟩ :=
    exists_nat_finsum_divisor_riemannZeta₁_radiusSix_le
  refine ⟨A, hA, ?_⟩
  intro T U hT hU
  let Dplus : ℂ → ℤ :=
    MeromorphicOn.divisor riemannZeta₁
      (closedBall ((2 : ℂ) + T * I) 6)
  let Dminus : ℂ → ℤ :=
    MeromorphicOn.divisor riemannZeta₁
      (closedBall ((2 : ℂ) + ((-T : ℝ) : ℂ) * I) 6)
  have hDplusFinite : Dplus.support.Finite := by
    simpa [Dplus] using divisor_riemannZeta₁_closedBall_support_finite
      ((2 : ℂ) + T * I) 6
  have hDminusFinite : Dminus.support.Finite := by
    simpa [Dminus] using divisor_riemannZeta₁_closedBall_support_finite
      ((2 : ℂ) + ((-T : ℝ) : ℂ) * I) 6
  have hDplusNonneg : 0 ≤ Dplus := by
    intro rho
    exact (divisor_riemannZeta₁_nonneg
      (closedBall ((2 : ℂ) + T * I) 6)) rho
  have hDminusNonneg : 0 ≤ Dminus := by
    intro rho
    exact (divisor_riemannZeta₁_nonneg
      (closedBall ((2 : ℂ) + ((-T : ℝ) : ℂ) * I) 6)) rho
  have hcoeff : ∀ rho ∈ dirichletNontrivialLFunctionZeroShellFinset
      (1 : DirichletCharacter ℂ 1) T U,
      (analyticOrderNatAt
          (DirichletCharacter.LFunction
            (1 : DirichletCharacter ℂ 1)) rho : ℤ) ≤
        Dplus rho + Dminus rho := by
    intro rho hrho
    obtain ⟨hzero, hlower, hupper⟩ :=
      (mem_dirichletNontrivialLFunctionZeroShellFinset_iff
        (show 0 ≤ T by linarith) hU.1).mp hrho
    have hrhoOne : rho ≠ 1 := by
      intro hrho
      have hre := congrArg Complex.re hrho
      norm_num at hre
      linarith [hzero.2.2]
    have horder :=
      analyticOrderNatAt_LFunction_modOne_eq_riemannZeta₁_of_ne_one hrhoOne
    by_cases him : 0 ≤ rho.im
    · rw [abs_of_nonneg him] at hlower hupper
      have hheight : |rho.im - T| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hU.2]
      have hdisk := IsDirichletNontrivialLFunctionZero.dist_two_add_mul_I_le_six
          hzero hheight
      have hDplus : Dplus rho =
          (analyticOrderNatAt riemannZeta₁ rho : ℤ) := by
        dsimp [Dplus]
        exact divisor_riemannZeta₁_apply_eq_analyticOrderNatAt
          (mem_closedBall.mpr hdisk)
      rw [horder, hDplus]
      exact le_add_of_nonneg_right (hDminusNonneg rho)
    · have himNonpos : rho.im ≤ 0 := le_of_not_ge him
      rw [abs_of_nonpos himNonpos] at hlower hupper
      have hheight : |rho.im - (-T)| ≤ 1 := by
        rw [sub_neg_eq_add, abs_le]
        constructor <;> linarith [hU.2]
      have hdisk := IsDirichletNontrivialLFunctionZero.dist_two_add_mul_I_le_six
          hzero hheight
      have hDminus : Dminus rho =
          (analyticOrderNatAt riemannZeta₁ rho : ℤ) := by
        dsimp [Dminus]
        exact divisor_riemannZeta₁_apply_eq_analyticOrderNatAt
          (mem_closedBall.mpr hdisk)
      rw [horder, hDminus]
      exact le_add_of_nonneg_left (hDplusNonneg rho)
  have hsubmass := sum_natCast_le_finsum_intCast_pair
    (dirichletNontrivialLFunctionZeroShellFinset
      (1 : DirichletCharacter ℂ 1) T U)
    (fun rho => analyticOrderNatAt
      (DirichletCharacter.LFunction
        (1 : DirichletCharacter ℂ 1)) rho)
    Dplus Dminus hDplusFinite hDminusFinite
    hDplusNonneg hDminusNonneg hcoeff
  have hplus : ((∑ᶠ rho, Dplus rho : ℤ) : ℝ) ≤
      2 * (A : ℝ) * Real.log (T + 2) := by
    simpa [Dplus, abs_of_nonneg (show 0 ≤ T by linarith)] using hmass T
  have hminus : ((∑ᶠ rho, Dminus rho : ℤ) : ℝ) ≤
      2 * (A : ℝ) * Real.log (T + 2) := by
    simpa [Dminus, abs_of_nonneg (show 0 ≤ T by linarith)] using hmass (-T)
  calc
    (∑ rho ∈ dirichletNontrivialLFunctionZeroShellFinset
        (1 : DirichletCharacter ℂ 1) T U,
      (analyticOrderNatAt
        (DirichletCharacter.LFunction
          (1 : DirichletCharacter ℂ 1)) rho : ℝ)) ≤
        ((∑ᶠ rho, Dplus rho : ℤ) : ℝ) +
          ((∑ᶠ rho, Dminus rho : ℤ) : ℝ) := hsubmass
    _ ≤ 2 * (A : ℝ) * Real.log (T + 2) +
        2 * (A : ℝ) * Real.log (T + 2) := add_le_add hplus hminus
    _ = 4 * (A : ℝ) * Real.log (T + 2) := by ring

end

section
open Complex Set

theorem
    exists_nat_sum_dirichletNontrivialZeroShellMultiplicity_of_isPrimitive_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ (T U : ℝ), 2 ≤ T → U ∈ Set.Icc T (T + 1) →
            (∑ rho ∈
                dirichletNontrivialLFunctionZeroShellFinset chi T U,
              (analyticOrderNatAt
                (DirichletCharacter.LFunction chi) rho : ℝ)) ≤
              4 * (A : ℝ) * Real.log ((q : ℝ) * (T + 2)) := by
  obtain ⟨Ap, hAp, hprimitive⟩ :=
    exists_nat_sum_dirichletNontrivialZeroShellMultiplicity_primitive_le
  obtain ⟨Az, hAz, hzeta⟩ :=
    exists_nat_sum_dirichletNontrivialZeroShellMultiplicity_modOne_le
  let A := max Ap Az
  refine ⟨A, hAp.trans (Nat.le_max_left Ap Az), ?_⟩
  intro q _ chi hchi T U hT hU
  have hlogNonneg : 0 ≤ Real.log ((q : ℝ) * (T + 2)) := by
    apply Real.log_nonneg
    have hq : (1 : ℝ) ≤ q := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    nlinarith [mul_le_mul hq
      (show (1 : ℝ) ≤ T + 2 by linarith)
      (by norm_num : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ q)]
  by_cases hqOne : q = 1
  · subst q
    have hchiOne : chi = (1 : DirichletCharacter ℂ 1) :=
      Subsingleton.elim _ _
    subst chi
    have hz := hzeta T U hT hU
    have hAzA : (Az : ℝ) ≤ A := by
      exact_mod_cast Nat.le_max_right Ap Az
    simpa only [Nat.cast_one, one_mul] using
      hz.trans (by nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ T + 2)])
  · have hq : 1 < q := by
      have hqpos := Nat.pos_of_ne_zero (NeZero.ne q)
      omega
    have hp := hprimitive q hq chi hchi T U hT hU
    have hApA : (Ap : ℝ) ≤ A := by
      exact_mod_cast Nat.le_max_left Ap Az
    exact hp.trans (by nlinarith)

theorem
    exists_nat_norm_dirichletNontrivialZeroKernelSum_selected_sub_requested_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ (x T U : ℝ), 2 ≤ T → T ≤ x →
            U ∈ Set.Icc T (T + 1) →
              ‖dirichletNontrivialZeroKernelSum chi x U -
                  dirichletNontrivialZeroKernelSum chi x T‖ ≤
                32 * (A : ℝ) *
                  dirichletExplicitFormulaErrorScale x q T := by
  obtain ⟨A, hA, hmass⟩ :=
    exists_nat_sum_dirichletNontrivialZeroShellMultiplicity_of_isPrimitive_le
  refine ⟨A, hA, ?_⟩
  intro q _ chi hchi x T U hT hTx hU
  let L : ℝ := Real.log ((q : ℝ) * x)
  let M : ℝ := Real.log ((q : ℝ) * (T + 2))
  have hx : 2 ≤ x := hT.trans hTx
  have hxpos : 0 < x := by linarith
  have hTpos : 0 < T := by linarith
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (0 : ℝ) ≤ q := zero_le_one.trans hq
  have hqxPos : 0 < (q : ℝ) * x := mul_pos (by linarith) hxpos
  have hT2xSq : T + 2 ≤ x ^ 2 := by
    have hproduct : 0 ≤ (x - 2) * (x + 1) :=
      mul_nonneg (sub_nonneg.mpr hx) (by linarith)
    nlinarith
  have hqSq : (q : ℝ) ≤ (q : ℝ) ^ 2 := by
    nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq)]
  have hscale : (q : ℝ) * (T + 2) ≤ ((q : ℝ) * x) ^ 2 := by
    calc
      (q : ℝ) * (T + 2) ≤ (q : ℝ) * x ^ 2 :=
        mul_le_mul_of_nonneg_left hT2xSq hq0
      _ ≤ (q : ℝ) ^ 2 * x ^ 2 :=
        mul_le_mul_of_nonneg_right hqSq (sq_nonneg x)
      _ = ((q : ℝ) * x) ^ 2 := by ring_nf
  have hMle : M ≤ 2 * L := by
    dsimp [M, L]
    calc
      Real.log ((q : ℝ) * (T + 2)) ≤
          Real.log (((q : ℝ) * x) ^ 2) :=
        Real.log_le_log (mul_pos (by linarith) (by linarith)) hscale
      _ = 2 * Real.log ((q : ℝ) * x) := by
        rw [Real.log_pow]
        norm_num
  have hLhalf : (1 / 2 : ℝ) ≤ L := by
    have htwo : (2 : ℝ) ≤ (q : ℝ) * x := by
      nlinarith [mul_le_mul hq hx (by norm_num : (0 : ℝ) ≤ 2) hq0]
    have hhalfTwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos
        (show (0 : ℝ) < 2 by norm_num)
      norm_num at h ⊢
      exact h
    exact hhalfTwo.trans (by
      simpa [L] using Real.log_le_log (by norm_num) htwo)
  have hL0 : 0 ≤ L := by linarith
  have hMfour : M ≤ 4 * L ^ 2 := by
    have hLlinear : L ≤ 2 * L ^ 2 := by
      nlinarith [sq_nonneg (L - 1 / 2)]
    linarith
  have hkernel :=
    norm_dirichletNontrivialZeroKernelSum_sub_le_zeroShellMultiplicity
      chi hx hT hU
  have hshell := hmass q chi hchi T U hT hU
  have hfactor : 0 ≤ 2 * x / T := by positivity
  calc
    ‖dirichletNontrivialZeroKernelSum chi x U -
        dirichletNontrivialZeroKernelSum chi x T‖ ≤
        (2 * x / T) *
          (∑ rho ∈ dirichletNontrivialLFunctionZeroShellFinset chi T U,
            (analyticOrderNatAt
              (DirichletCharacter.LFunction chi) rho : ℝ)) := hkernel
    _ ≤ (2 * x / T) *
        (4 * (A : ℝ) * M) :=
      mul_le_mul_of_nonneg_left (by simpa [M] using hshell) hfactor
    _ = 8 * ((A : ℝ) * x / T) * M := by ring_nf
    _ ≤ 8 * ((A : ℝ) * x / T) * (4 * L ^ 2) := by
      exact mul_le_mul_of_nonneg_left hMfour (by positivity)
    _ = 32 * (A : ℝ) *
        dirichletExplicitFormulaErrorScale x q T := by
      rw [dirichletExplicitFormulaErrorScale]
      dsimp [L]
      ring_nf

end

section
open Complex Set
open scoped Interval

theorem one_le_dirichletHorizontalLogScale
    {q : ℕ} [NeZero q] {T : ℝ} (hT : 2 ≤ T) :
    (1 : ℝ) ≤ Real.log ((q : ℝ) * (T + 2)) := by
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hscale : (4 : ℝ) ≤ (q : ℝ) * (T + 2) := by
    nlinarith [mul_le_mul hq (show (4 : ℝ) ≤ T + 2 by linarith)
      (by norm_num : (0 : ℝ) ≤ 4) (by positivity : (0 : ℝ) ≤ q)]
  have hlogFour : (1 : ℝ) < Real.log 4 := by
    rw [Real.log_four_eq]
    nlinarith [Real.log_two_gt_d9]
  exact hlogFour.le.trans (Real.log_le_log (by norm_num) hscale)

theorem exists_nat_norm_logDeriv_LFunction_primitive_leftEdge_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q], 1 < q →
        ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ t : ℝ,
            ‖logDeriv (DirichletCharacter.LFunction chi)
              (((-1 / 2 : ℝ) : ℂ) + t * Complex.I)‖ ≤
              10 * (A : ℝ) *
                Real.log ((q : ℝ) * (|t| + 2)) := by
  obtain ⟨Af, hAf, hfixed⟩ :=
    exists_nat_norm_logDeriv_LFunction_sub_radiusSix_divisor_finsum_le
  obtain ⟨Ad, _hAd, hmass⟩ :=
    exists_nat_finsum_divisor_LFunction_radiusSix_le
  let A := max Af Ad
  refine ⟨A, hAf.trans (Nat.le_max_left Af Ad), ?_⟩
  intro q _ hq chi hchi t
  let s : ℂ := ((-1 / 2 : ℝ) : ℂ) + t * I
  let D : ℂ → ℤ :=
    MeromorphicOn.divisor (DirichletCharacter.LFunction chi)
      (closedBall ((2 : ℂ) + t * I) 6)
  let L : ℝ := Real.log ((q : ℝ) * (|t| + 2))
  have hqTwo : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hscaleFour : (4 : ℝ) ≤ (q : ℝ) * (|t| + 2) := by
    nlinarith [mul_le_mul hqTwo
      (show (2 : ℝ) ≤ |t| + 2 by linarith [abs_nonneg t])
      (by norm_num : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ q)]
  have hL0 : 0 ≤ L := by
    dsimp [L]
    exact Real.log_nonneg (by linarith)
  have hsDisk : s ∈ closedBall ((2 : ℂ) + t * I) 3 := by
    rw [mem_closedBall, Complex.dist_eq]
    have hsSub : s - ((2 : ℂ) + t * I) = ((-5 / 2 : ℝ) : ℂ) := by
      dsimp [s]
      push_cast
      ring
    rw [hsSub, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hsNonzero : DirichletCharacter.LFunction chi s ≠ 0 := by
    intro hsZero
    have hsep :=
      one_half_le_norm_neg_half_add_mul_I_sub_of_LFunction_eq_zero_of_isPrimitive
        chi hchi t hsZero
    rw [show (((-1 / 2 : ℝ) : ℂ) + t * I) = s by rfl,
      sub_self, norm_zero] at hsep
    norm_num at hsep
  have hAfAReal : (Af : ℝ) ≤ A := by
    exact_mod_cast Nat.le_max_left Af Ad
  have hAdAReal : (Ad : ℝ) ≤ A := by
    exact_mod_cast Nat.le_max_right Af Ad
  have hA0 : (0 : ℝ) ≤ A := by positivity
  have hresidual0 := hfixed q hq chi hchi t s hsDisk hsNonzero
  have hresidual :
      ‖logDeriv (DirichletCharacter.LFunction chi) s -
          ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
        16 * ((A : ℝ) * L) / 3 := by
    calc
      _ ≤ 16 * ((Af : ℝ) * L) / 3 := by
        simpa [D, L] using hresidual0
      _ ≤ 16 * ((A : ℝ) * L) / 3 := by
        gcongr
  have hchiNe : chi ≠ 1 := character_ne_one_of_isPrimitive hq chi hchi
  have hDfinite : D.support.Finite := by
    simpa [D] using divisor_LFunction_closedBall_support_finite hchiNe
      ((2 : ℂ) + t * I) 6
  have hDnonneg : 0 ≤ D := by
    intro rho
    exact (divisor_LFunction_nonneg hchiNe
      (closedBall ((2 : ℂ) + t * I) 6)) rho
  have hDsep : ∀ rho ∈ D.support, (1 / 2 : ℝ) ≤ ‖s - rho‖ := by
    intro rho hrho
    have hrhoDisk : rho ∈ closedBall ((2 : ℂ) + t * I) 6 :=
      (MeromorphicOn.divisor (DirichletCharacter.LFunction chi)
        (closedBall ((2 : ℂ) + t * I) 6)).supportWithinDomain
          (by simpa [D] using hrho)
    have hrhoZero : DirichletCharacter.LFunction chi rho = 0 :=
      (mem_support_divisor_LFunction_iff hchiNe hrhoDisk).1
        (by simpa [D] using hrho)
    simpa [s] using
      one_half_le_norm_neg_half_add_mul_I_sub_of_LFunction_eq_zero_of_isPrimitive
        chi hchi t hrhoZero
  have hsum0 := norm_finsum_intCast_div_sub_le D hDfinite hDnonneg
    (show (0 : ℝ) < 1 / 2 by norm_num) hDsep
  have hmass0 := hmass q hq chi hchi t
  have hmassA : ((∑ᶠ rho : ℂ, D rho : ℤ) : ℝ) ≤
      2 * (A : ℝ) * L := by
    calc
      _ ≤ 2 * (Ad : ℝ) * L := by simpa [D, L] using hmass0
      _ ≤ 2 * (A : ℝ) * L := by gcongr
  have hsum : ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
      4 * (A : ℝ) * L := by
    calc
      _ ≤ ((∑ᶠ rho : ℂ, D rho : ℤ) : ℝ) / (1 / 2) := hsum0
      _ ≤ (2 * (A : ℝ) * L) / (1 / 2) := by gcongr
      _ = 4 * (A : ℝ) * L := by ring
  calc
    ‖logDeriv (DirichletCharacter.LFunction chi) s‖ =
        ‖(logDeriv (DirichletCharacter.LFunction chi) s -
            ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)) +
          ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ := by ring_nf
    _ ≤ ‖logDeriv (DirichletCharacter.LFunction chi) s -
            ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ +
          ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ := norm_add_le _ _
    _ ≤ 16 * ((A : ℝ) * L) / 3 + 4 * (A : ℝ) * L :=
      (add_le_add) hresidual hsum
    _ ≤ 10 * (A : ℝ) * L := by
      nlinarith [mul_nonneg hA0 hL0]
    _ = 10 * (A : ℝ) *
        Real.log ((q : ℝ) * (|t| + 2)) := rfl

theorem intervalIntegrable_dirichletExplicitFormulaIntegrand_primitive_leftEdge
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (x U : ℝ) :
    IntervalIntegrable
      (fun t : ℝ => dirichletExplicitFormulaIntegrand chi x
        (((-1 / 2 : ℝ) : ℂ) + t * Complex.I))
      MeasureTheory.volume (-U) U := by
  have hchiNe : chi ≠ 1 := character_ne_one_of_isPrimitive hq chi hchi
  have hnonzero : ∀ t : ℝ, DirichletCharacter.LFunction chi
      (((-1 / 2 : ℝ) : ℂ) + t * I) ≠ 0 := by
    intro t htZero
    have hsep :=
      one_half_le_norm_neg_half_add_mul_I_sub_of_LFunction_eq_zero_of_isPrimitive
        chi hchi t htZero
    rw [sub_self, norm_zero] at hsep
    norm_num at hsep
  have hpath : Continuous (fun t : ℝ => ((-1 / 2 : ℝ) : ℂ) + t * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hcontinuous : Continuous (fun t : ℝ =>
      dirichletExplicitFormulaIntegrand chi x
        (((-1 / 2 : ℝ) : ℂ) + t * I)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hdiff := differentiableAt_dirichletExplicitFormulaIntegrand_of_ne_zero
      hchiNe x (hnonzero t)
    have hcomp := hdiff.continuousAt.comp
      (f := fun r : ℝ => ((-1 / 2 : ℝ) : ℂ) + r * I)
      hpath.continuousAt
    change ContinuousAt
      (dirichletExplicitFormulaIntegrand chi x ∘
        fun r : ℝ => ((-1 / 2 : ℝ) : ℂ) + r * I) t
    exact hcomp
  exact hcontinuous.intervalIntegrable _ _

theorem exists_nat_norm_logDeriv_LFunction_modOne_leftEdge_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ t : ℝ,
        ‖logDeriv (DirichletCharacter.LFunction
          (1 : DirichletCharacter ℂ 1))
            (((-1 / 2 : ℝ) : ℂ) + t * Complex.I)‖ ≤
          10 * (A : ℝ) * Real.log (|t| + 2) := by
  obtain ⟨Af, hAf, hfixed⟩ :=
    exists_nat_norm_logDeriv_riemannZeta₁_sub_radiusSix_divisor_finsum_le
  obtain ⟨Ad, _hAd, hmass⟩ :=
    exists_nat_finsum_divisor_riemannZeta₁_radiusSix_le
  let A := max Af Ad
  refine ⟨A, hAf.trans (Nat.le_max_left Af Ad), ?_⟩
  intro t
  let s : ℂ := ((-1 / 2 : ℝ) : ℂ) + t * I
  let D : ℂ → ℤ := MeromorphicOn.divisor riemannZeta₁
    (closedBall ((2 : ℂ) + t * I) 6)
  let L : ℝ := Real.log (|t| + 2)
  have hL0 : 0 ≤ L := by
    dsimp [L]
    exact Real.log_nonneg (by linarith [abs_nonneg t])
  have hsDisk : s ∈ closedBall ((2 : ℂ) + t * I) 3 := by
    rw [mem_closedBall, Complex.dist_eq]
    have hsSub : s - ((2 : ℂ) + t * I) = ((-5 / 2 : ℝ) : ℂ) := by
      dsimp [s]
      push_cast
      ring
    rw [hsSub, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hsOne : s ≠ 1 := by
    intro hsEq
    have hre := congrArg Complex.re hsEq
    norm_num [s] at hre
  have hsZeta : riemannZeta s ≠ 0 := by
    intro hsZero
    have hsep :=
      one_half_le_norm_neg_half_add_mul_I_sub_of_LFunction_eq_zero_of_isPrimitive
        (1 : DirichletCharacter ℂ 1)
        DirichletCharacter.isPrimitive_one_level_one t (by
          simpa [DirichletCharacter.LFunction_modOne_eq] using hsZero)
    rw [show (((-1 / 2 : ℝ) : ℂ) + t * I) = s by rfl,
      sub_self, norm_zero] at hsep
    norm_num at hsep
  have hsZetaOne : riemannZeta₁ s ≠ 0 := by
    intro hsZero
    have hfactor := riemannZeta_eq_inv_sub_mul hsOne
    rw [hsZero, mul_zero] at hfactor
    exact hsZeta hfactor
  have hAfAReal : (Af : ℝ) ≤ A := by
    exact_mod_cast Nat.le_max_left Af Ad
  have hAdAReal : (Ad : ℝ) ≤ A := by
    exact_mod_cast Nat.le_max_right Af Ad
  have hA37 : 37 ≤ A := hAf.trans (Nat.le_max_left Af Ad)
  have hA0 : (0 : ℝ) ≤ A := by positivity
  have hresidual0 := hfixed t s hsDisk hsZetaOne
  have hresidual :
      ‖logDeriv riemannZeta₁ s -
          ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
        16 * ((A : ℝ) * L) / 3 := by
    calc
      _ ≤ 16 * ((Af : ℝ) * L) / 3 := by
        simpa [D, L] using hresidual0
      _ ≤ 16 * ((A : ℝ) * L) / 3 := by gcongr
  have hDfinite : D.support.Finite := by
    simpa [D] using divisor_riemannZeta₁_closedBall_support_finite
      ((2 : ℂ) + t * I) 6
  have hDnonneg : 0 ≤ D := by
    intro rho
    exact (divisor_riemannZeta₁_nonneg
      (closedBall ((2 : ℂ) + t * I) 6)) rho
  have hDsep : ∀ rho ∈ D.support, (1 / 2 : ℝ) ≤ ‖s - rho‖ := by
    intro rho hrho
    have hrhoDisk : rho ∈ closedBall ((2 : ℂ) + t * I) 6 :=
      (MeromorphicOn.divisor riemannZeta₁
        (closedBall ((2 : ℂ) + t * I) 6)).supportWithinDomain
          (by simpa [D] using hrho)
    have hrhoReg : riemannZeta₁ rho = 0 :=
      (mem_support_divisor_riemannZeta₁_iff hrhoDisk).1
        (by simpa [D] using hrho)
    have hrhoOne : rho ≠ 1 := by
      intro hrhoEq
      subst rho
      rw [riemannZeta₁_one] at hrhoReg
      exact one_ne_zero hrhoReg
    have hrhoZeta : riemannZeta rho = 0 := by
      have hfactor := riemannZeta_eq_inv_sub_mul hrhoOne
      rw [hrhoReg, mul_zero] at hfactor
      exact hfactor
    simpa [s, DirichletCharacter.LFunction_modOne_eq] using
      one_half_le_norm_neg_half_add_mul_I_sub_of_LFunction_eq_zero_of_isPrimitive
        (1 : DirichletCharacter ℂ 1)
        DirichletCharacter.isPrimitive_one_level_one t (by
          simpa [DirichletCharacter.LFunction_modOne_eq] using hrhoZeta)
  have hsum0 := norm_finsum_intCast_div_sub_le D hDfinite hDnonneg
    (show (0 : ℝ) < 1 / 2 by norm_num) hDsep
  have hmass0 := hmass t
  have hmassA : ((∑ᶠ rho : ℂ, D rho : ℤ) : ℝ) ≤
      2 * (A : ℝ) * L := by
    calc
      _ ≤ 2 * (Ad : ℝ) * L := by simpa [D, L] using hmass0
      _ ≤ 2 * (A : ℝ) * L := by gcongr
  have hsum : ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
      4 * (A : ℝ) * L := by
    calc
      _ ≤ ((∑ᶠ rho : ℂ, D rho : ℤ) : ℝ) / (1 / 2) := hsum0
      _ ≤ (2 * (A : ℝ) * L) / (1 / 2) := by gcongr
      _ = 4 * (A : ℝ) * L := by ring
  have hregular : ‖logDeriv riemannZeta₁ s‖ ≤
      16 * ((A : ℝ) * L) / 3 + 4 * (A : ℝ) * L := by
    calc
      ‖logDeriv riemannZeta₁ s‖ =
          ‖(logDeriv riemannZeta₁ s -
              ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)) +
            ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ := by ring_nf
      _ ≤ ‖logDeriv riemannZeta₁ s -
              ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ +
            ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hresidual hsum
  have hsPoleNorm : (3 / 2 : ℝ) ≤ ‖s - 1‖ := by
    calc
      (3 / 2 : ℝ) = |(s - 1).re| := by norm_num [s]
      _ ≤ ‖s - 1‖ := Complex.abs_re_le_norm _
  have hpole : ‖(s - 1)⁻¹‖ ≤ 2 / 3 := by
    rw [norm_inv]
    calc
      ‖s - 1‖⁻¹ ≤ (3 / 2 : ℝ)⁻¹ :=
        by simpa [one_div] using
          one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3 / 2)
            hsPoleNorm
      _ = 2 / 3 := by norm_num
  have hrelation :=
    neg_logDeriv_riemannZeta_eq_pole_sub_regularized_of_ne_zero
      s hsOne hsZeta
  have hlogTwo : Real.log 2 ≤ L := by
    dsimp [L]
    exact Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hLhalf : (1 / 2 : ℝ) ≤ L := by
    nlinarith [Real.log_two_gt_d9]
  have hAreal : (37 : ℝ) ≤ A := by exact_mod_cast hA37
  have hALone : (1 : ℝ) ≤ (A : ℝ) * L := by nlinarith
  have hzetaBound : ‖logDeriv riemannZeta s‖ ≤
      10 * (A : ℝ) * L := by
    have heq : logDeriv riemannZeta s =
        logDeriv riemannZeta₁ s - (s - 1)⁻¹ := by
      linear_combination -hrelation
    rw [heq]
    calc
      ‖logDeriv riemannZeta₁ s - (s - 1)⁻¹‖ ≤
          ‖logDeriv riemannZeta₁ s‖ + ‖(s - 1)⁻¹‖ := norm_sub_le _ _
      _ ≤ (16 * ((A : ℝ) * L) / 3 + 4 * (A : ℝ) * L) +
          2 / 3 := add_le_add hregular hpole
      _ ≤ 10 * (A : ℝ) * L := by nlinarith
  simpa [s, L, DirichletCharacter.LFunction_modOne_eq] using hzetaBound

theorem intervalIntegrable_dirichletExplicitFormulaIntegrand_modOne_leftEdge
    (x U : ℝ) :
    IntervalIntegrable
      (fun t : ℝ => dirichletExplicitFormulaIntegrand
        (1 : DirichletCharacter ℂ 1) x
          (((-1 / 2 : ℝ) : ℂ) + t * Complex.I))
      MeasureTheory.volume (-U) U := by
  have hone : ∀ t : ℝ, (((-1 / 2 : ℝ) : ℂ) + t * I) ≠ 1 := by
    intro t ht
    have hre := congrArg Complex.re ht
    norm_num at hre
  have hnonzero : ∀ t : ℝ,
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)
        (((-1 / 2 : ℝ) : ℂ) + t * I) ≠ 0 := by
    intro t htZero
    have hsep :=
      one_half_le_norm_neg_half_add_mul_I_sub_of_LFunction_eq_zero_of_isPrimitive
        (1 : DirichletCharacter ℂ 1)
        DirichletCharacter.isPrimitive_one_level_one t htZero
    rw [sub_self, norm_zero] at hsep
    norm_num at hsep
  have hpath : Continuous (fun t : ℝ => ((-1 / 2 : ℝ) : ℂ) + t * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hcontinuous : Continuous (fun t : ℝ =>
      dirichletExplicitFormulaIntegrand (1 : DirichletCharacter ℂ 1) x
        (((-1 / 2 : ℝ) : ℂ) + t * I)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hdiff :=
      differentiableAt_dirichletExplicitFormulaIntegrand_one_of_ne_one_of_ne_zero
        x (hone t) (hnonzero t)
    have hcomp := hdiff.continuousAt.comp
      (f := fun r : ℝ => ((-1 / 2 : ℝ) : ℂ) + r * I)
      hpath.continuousAt
    change ContinuousAt
      (dirichletExplicitFormulaIntegrand
        (1 : DirichletCharacter ℂ 1) x ∘
          fun r : ℝ => ((-1 / 2 : ℝ) : ℂ) + r * I) t
    exact hcomp
  exact hcontinuous.intervalIntegrable _ _

section PrimitiveLFunctionHorizontalLogDerivative
theorem log_selectedHeightScale_le_two_mul
    {q : ℕ} [NeZero q] {T U : ℝ} (hT : 2 ≤ T)
    (hU : U ∈ Icc T (T + 1)) :
    Real.log ((q : ℝ) * (|U| + 2)) ≤
      2 * Real.log ((q : ℝ) * (T + 2)) := by
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (0 : ℝ) ≤ q := zero_le_one.trans hq
  have hU0 : 0 ≤ U := by linarith [hT, hU.1]
  have hargPos : 0 < (q : ℝ) * (|U| + 2) := by positivity
  have hheight : U + 2 ≤ (T + 2) ^ 2 := by
    nlinarith [hU.2, sq_nonneg T]
  have hlevel : (q : ℝ) ≤ (q : ℝ) ^ 2 := by
    nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq)]
  have hscale : (q : ℝ) * (|U| + 2) ≤
      ((q : ℝ) * (T + 2)) ^ 2 := by
    rw [abs_of_nonneg hU0]
    calc
      (q : ℝ) * (U + 2) ≤ (q : ℝ) * (T + 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hheight hq0
      _ ≤ (q : ℝ) ^ 2 * (T + 2) ^ 2 :=
        mul_le_mul_of_nonneg_right hlevel (sq_nonneg (T + 2))
      _ = ((q : ℝ) * (T + 2)) ^ 2 := by ring
  calc
    Real.log ((q : ℝ) * (|U| + 2)) ≤
        Real.log (((q : ℝ) * (T + 2)) ^ 2) :=
      Real.log_le_log hargPos hscale
    _ = 2 * Real.log ((q : ℝ) * (T + 2)) := by
      rw [Real.log_pow]
      norm_num

end PrimitiveLFunctionHorizontalLogDerivative

theorem exists_nat_norm_logDeriv_LFunction_primitive_horizontal_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ C : ℕ, 2 ≤ C →
        ∀ (q : ℕ) [NeZero q], 1 < q →
          ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
            ∀ (T U sigma : ℝ), 2 ≤ T →
              U ∈ Icc T (T + 1) →
                -1 ≤ sigma → sigma ≤ 3 →
                  (∀ rho : ℂ,
                    (rho ≠ 1 ∨ chi ≠ 1) →
                      DirichletCharacter.LFunction chi rho = 0 →
                        (1 / ((C : ℝ) *
                            Real.log ((q : ℝ) * (T + 2))) ≤
                          |U - rho.im|) ∧
                        (1 / ((C : ℝ) *
                            Real.log ((q : ℝ) * (T + 2))) ≤
                          |U + rho.im|)) →
                    ‖logDeriv (DirichletCharacter.LFunction chi)
                        ((sigma : ℂ) + U * I)‖ ≤
                      10 * (A : ℝ) * C *
                        Real.log ((q : ℝ) * (T + 2)) ^ 2 ∧
                    ‖logDeriv (DirichletCharacter.LFunction chi)
                        ((sigma : ℂ) - U * I)‖ ≤
                      10 * (A : ℝ) * C *
                        Real.log ((q : ℝ) * (T + 2)) ^ 2 := by
  obtain ⟨Af, hAf, hfixed⟩ :=
    exists_nat_norm_logDeriv_LFunction_sub_radiusSix_divisor_finsum_le
  obtain ⟨Ad, _hAd, hmass⟩ :=
    exists_nat_finsum_divisor_LFunction_radiusSix_le
  let A := max Af Ad
  refine ⟨A, hAf.trans (Nat.le_max_left Af Ad), ?_⟩
  intro C hC q _ hq chi hchi T U sigma hT hU hsigmaLower
    hsigmaUpper hclear
  let L : ℝ := Real.log ((q : ℝ) * (T + 2))
  let delta : ℝ := 1 / ((C : ℝ) * L)
  have hLone : (1 : ℝ) ≤ L := by
    simpa [L] using one_le_dirichletHorizontalLogScale (q := q) hT
  have hL0 : 0 ≤ L := zero_le_one.trans hLone
  have hCreal : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hC0 : (0 : ℝ) ≤ C := by positivity
  have hCLpos : 0 < (C : ℝ) * L :=
    mul_pos (by linarith) (by linarith)
  have hdelta : 0 < delta :=
    one_div_pos.mpr hCLpos
  have hchiNe : chi ≠ 1 := character_ne_one_of_isPrimitive hq chi hchi
  have hU0 : 0 ≤ U := by linarith [hT, hU.1]
  have hheightLog : Real.log ((q : ℝ) * (|U| + 2)) ≤ 2 * L := by
    simpa [L] using log_selectedHeightScale_le_two_mul (q := q) hT hU
  have hAfA : Af ≤ A := Nat.le_max_left Af Ad
  have hAdA : Ad ≤ A := Nat.le_max_right Af Ad
  have hAfAReal : (Af : ℝ) ≤ A := by exact_mod_cast hAfA
  have hAdAReal : (Ad : ℝ) ≤ A := by exact_mod_cast hAdA
  have hA0 : (0 : ℝ) ≤ A := by positivity
  have hbound : ∀ (t : ℝ), |t| = U →
      (∀ rho : ℂ, DirichletCharacter.LFunction chi rho = 0 →
        delta ≤ |t - rho.im|) →
      ∀ (r : ℝ), -1 ≤ r → r ≤ 3 →
        ‖logDeriv (DirichletCharacter.LFunction chi)
            ((r : ℂ) + t * I)‖ ≤
          10 * (A : ℝ) * C * L ^ 2 := by
    intro t htAbs hclearSigned r hrLower hrUpper
    let s : ℂ := (r : ℂ) + t * I
    let D : ℂ → ℤ :=
      MeromorphicOn.divisor (DirichletCharacter.LFunction chi)
        (closedBall ((2 : ℂ) + t * I) 6)
    have hlogt : Real.log ((q : ℝ) * (|t| + 2)) ≤ 2 * L := by
      simpa [htAbs, abs_of_nonneg hU0] using hheightLog
    have hlogt0 : 0 ≤ Real.log ((q : ℝ) * (|t| + 2)) := by
      apply Real.log_nonneg
      have hqOne : (1 : ℝ) ≤ q := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
      nlinarith [mul_le_mul hqOne
        (show (1 : ℝ) ≤ |t| + 2 by linarith [abs_nonneg t])
        (by norm_num : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ q)]
    have hsDisk : s ∈ closedBall ((2 : ℂ) + t * I) 3 := by
      rw [mem_closedBall, Complex.dist_eq]
      have hsSub : s - ((2 : ℂ) + t * I) = ((r - 2 : ℝ) : ℂ) := by
        dsimp [s]
        push_cast
        ring
      rw [hsSub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hsNonzero : DirichletCharacter.LFunction chi s ≠ 0 := by
      intro hsZero
      have hsep := hclearSigned s hsZero
      have hsim : s.im = t := by simp [s]
      rw [hsim, sub_self, abs_zero] at hsep
      linarith
    have hresidual0 := hfixed q hq chi hchi t s hsDisk hsNonzero
    have hprodResidual :
        (Af : ℝ) * Real.log ((q : ℝ) * (|t| + 2)) ≤
          (A : ℝ) * (2 * L) :=
      mul_le_mul hAfAReal hlogt hlogt0 hA0
    have hresidual :
        ‖logDeriv (DirichletCharacter.LFunction chi) s -
            ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
          32 * (A : ℝ) * L / 3 := by
      calc
        ‖logDeriv (DirichletCharacter.LFunction chi) s -
            ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
            16 * ((Af : ℝ) *
              Real.log ((q : ℝ) * (|t| + 2))) / 3 := by
          simpa [D] using hresidual0
        _ ≤ 16 * ((A : ℝ) * (2 * L)) / 3 := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hprodResidual (by norm_num)) (by norm_num)
        _ = 32 * (A : ℝ) * L / 3 := by ring
    have hDfinite : D.support.Finite := by
      simpa [D] using divisor_LFunction_closedBall_support_finite hchiNe
        ((2 : ℂ) + t * I) 6
    have hDnonneg : 0 ≤ D := by
      intro rho
      exact (divisor_LFunction_nonneg hchiNe
        (closedBall ((2 : ℂ) + t * I) 6)) rho
    have hDsep : ∀ rho ∈ D.support, delta ≤ ‖s - rho‖ := by
      intro rho hrho
      have hrhoDisk : rho ∈ closedBall ((2 : ℂ) + t * I) 6 := by
        exact (MeromorphicOn.divisor (DirichletCharacter.LFunction chi)
          (closedBall ((2 : ℂ) + t * I) 6)).supportWithinDomain
            (by simpa [D] using hrho)
      have hrhoZero : DirichletCharacter.LFunction chi rho = 0 :=
        (mem_support_divisor_LFunction_iff hchiNe hrhoDisk).1 (by
          simpa [D] using hrho)
      calc
        delta ≤ |t - rho.im| := hclearSigned rho hrhoZero
        _ = |(s - rho).im| := by simp [s]
        _ ≤ ‖s - rho‖ := Complex.abs_im_le_norm _
    have hsum0 := norm_finsum_intCast_div_sub_le D hDfinite hDnonneg
      hdelta hDsep
    have hmass0 := hmass q hq chi hchi t
    have hprodMass :
        (Ad : ℝ) * Real.log ((q : ℝ) * (|t| + 2)) ≤
          (A : ℝ) * (2 * L) :=
      mul_le_mul hAdAReal hlogt hlogt0 hA0
    have hmassBound :
        ((∑ᶠ rho : ℂ, D rho : ℤ) : ℝ) ≤ 4 * (A : ℝ) * L := by
      calc
        ((∑ᶠ rho : ℂ, D rho : ℤ) : ℝ) ≤
            2 * (Ad : ℝ) * Real.log ((q : ℝ) * (|t| + 2)) := by
          simpa [D] using hmass0
        _ ≤ 2 * ((A : ℝ) * (2 * L)) := by nlinarith
        _ = 4 * (A : ℝ) * L := by ring
    have hsum :
        ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
          4 * (A : ℝ) * C * L ^ 2 := by
      calc
        ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
            ((∑ᶠ rho : ℂ, D rho : ℤ) : ℝ) / delta := hsum0
        _ ≤ (4 * (A : ℝ) * L) / delta :=
          div_le_div_of_nonneg_right hmassBound hdelta.le
        _ = 4 * (A : ℝ) * C * L ^ 2 := by
          dsimp [delta]
          field_simp
    have hCLtwo : (2 : ℝ) ≤ (C : ℝ) * L := by
      nlinarith [mul_le_mul hCreal hLone (by norm_num : (0 : ℝ) ≤ 1) hC0]
    have hAL0 : 0 ≤ (A : ℝ) * L := mul_nonneg hA0 hL0
    have hscaleProduct :
        2 * ((A : ℝ) * L) ≤ ((C : ℝ) * L) * ((A : ℝ) * L) :=
      mul_le_mul_of_nonneg_right hCLtwo hAL0
    calc
      ‖logDeriv (DirichletCharacter.LFunction chi) s‖ =
          ‖(logDeriv (DirichletCharacter.LFunction chi) s -
              ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)) +
            ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ := by ring_nf
      _ ≤ ‖logDeriv (DirichletCharacter.LFunction chi) s -
              ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ +
            ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ := norm_add_le _ _
      _ ≤ 32 * (A : ℝ) * L / 3 +
            4 * (A : ℝ) * C * L ^ 2 := add_le_add hresidual hsum
      _ ≤ 10 * (A : ℝ) * C * L ^ 2 := by
        nlinarith [hscaleProduct]
  constructor
  · exact hbound U (abs_of_nonneg hU0)
      (fun rho hrho => (hclear rho (Or.inr hchiNe) hrho).1)
      sigma hsigmaLower hsigmaUpper
  · have hlower := hbound (-U) (by rw [abs_neg, abs_of_nonneg hU0])
        (fun rho hrho => by
          have hc := (hclear rho (Or.inr hchiNe) hrho).2
          convert hc using 1
          rw [show -U - rho.im = -(U + rho.im) by ring, abs_neg])
        sigma hsigmaLower hsigmaUpper
    simpa [L, sub_eq_add_neg] using hlower

end

section
open Complex Set
open scoped Interval

theorem
    intervalIntegrable_dirichletExplicitFormulaIntegrand_primitive_horizontal
    {C q : ℕ} [NeZero q] (hC : 2 ≤ C) (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    {T U : ℝ} (hT : 2 ≤ T) (_hU : U ∈ Icc T (T + 1))
    (hclear : ∀ rho : ℂ,
      (rho ≠ 1 ∨ chi ≠ 1) →
        DirichletCharacter.LFunction chi rho = 0 →
          (1 / ((C : ℝ) * Real.log ((q : ℝ) * (T + 2))) ≤
            |U - rho.im|) ∧
          (1 / ((C : ℝ) * Real.log ((q : ℝ) * (T + 2))) ≤
            |U + rho.im|))
    {x : ℝ} (_hx : 2 ≤ x) :
    IntervalIntegrable
        (fun sigma : ℝ =>
          dirichletExplicitFormulaIntegrand chi x
            ((sigma : ℂ) + U * I))
        volume (-1 / 2) (1 + 1 / Real.log x) ∧
      IntervalIntegrable
        (fun sigma : ℝ =>
          dirichletExplicitFormulaIntegrand chi x
            ((sigma : ℂ) - U * I))
        volume (-1 / 2) (1 + 1 / Real.log x) := by
  let L : ℝ := Real.log ((q : ℝ) * (T + 2))
  let delta : ℝ := 1 / ((C : ℝ) * L)
  have hLone : (1 : ℝ) ≤ L := by
    simpa [L] using one_le_dirichletHorizontalLogScale (q := q) hT
  have hCreal : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hdelta : 0 < delta := by
    exact one_div_pos.mpr (mul_pos (by linarith) (by linarith))
  have hchiNe : chi ≠ 1 := character_ne_one_of_isPrimitive hq chi hchi
  have hupperNonzero : ∀ sigma : ℝ,
      DirichletCharacter.LFunction chi ((sigma : ℂ) + U * I) ≠ 0 := by
    intro sigma hsZero
    have hc := (hclear ((sigma : ℂ) + U * I) (Or.inr hchiNe) hsZero).1
    have hfalse : delta ≤ 0 := by simpa [delta, L] using hc
    linarith
  have hlowerNonzero : ∀ sigma : ℝ,
      DirichletCharacter.LFunction chi ((sigma : ℂ) - U * I) ≠ 0 := by
    intro sigma hsZero
    have hc := (hclear ((sigma : ℂ) - U * I) (Or.inr hchiNe) hsZero).2
    have hfalse : delta ≤ 0 := by simpa [delta, L] using hc
    linarith
  have hupperPath : Continuous (fun sigma : ℝ => (sigma : ℂ) + U * I) :=
    Complex.continuous_ofReal.add continuous_const
  have hlowerPath : Continuous (fun sigma : ℝ => (sigma : ℂ) - U * I) :=
    Complex.continuous_ofReal.sub continuous_const
  have hupperContinuous : Continuous (fun sigma : ℝ =>
      dirichletExplicitFormulaIntegrand chi x ((sigma : ℂ) + U * I)) := by
    rw [continuous_iff_continuousAt]
    intro sigma
    have hdiff :=
      differentiableAt_dirichletExplicitFormulaIntegrand_of_ne_zero
        hchiNe x (hupperNonzero sigma)
    have hpathAt : ContinuousAt
        (fun r : ℝ => (r : ℂ) + U * I) sigma := hupperPath.continuousAt
    have hcomp := hdiff.continuousAt.comp
      (f := fun r : ℝ => (r : ℂ) + U * I) hpathAt
    change ContinuousAt
      (dirichletExplicitFormulaIntegrand chi x ∘
        fun r : ℝ => (r : ℂ) + U * I) sigma
    exact hcomp
  have hlowerContinuous : Continuous (fun sigma : ℝ =>
      dirichletExplicitFormulaIntegrand chi x ((sigma : ℂ) - U * I)) := by
    rw [continuous_iff_continuousAt]
    intro sigma
    have hdiff :=
      differentiableAt_dirichletExplicitFormulaIntegrand_of_ne_zero
        hchiNe x (hlowerNonzero sigma)
    have hpathAt : ContinuousAt
        (fun r : ℝ => (r : ℂ) - U * I) sigma := hlowerPath.continuousAt
    have hcomp := hdiff.continuousAt.comp
      (f := fun r : ℝ => (r : ℂ) - U * I) hpathAt
    change ContinuousAt
      (dirichletExplicitFormulaIntegrand chi x ∘
        fun r : ℝ => (r : ℂ) - U * I) sigma
    exact hcomp
  exact ⟨hupperContinuous.intervalIntegrable _ _,
    hlowerContinuous.intervalIntegrable _ _⟩

theorem
    exists_nat_norm_intervalIntegral_dirichletExplicitFormulaIntegrand_primitive_horizontal_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ C : ℕ, 2 ≤ C →
        ∀ (q : ℕ) [NeZero q], 1 < q →
          ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
            ∀ (x T U : ℝ), 2 ≤ T → T ≤ x →
              U ∈ Icc T (T + 1) →
                (∀ rho : ℂ,
                  (rho ≠ 1 ∨ chi ≠ 1) →
                    DirichletCharacter.LFunction chi rho = 0 →
                      (1 / ((C : ℝ) *
                          Real.log ((q : ℝ) * (T + 2))) ≤
                        |U - rho.im|) ∧
                      (1 / ((C : ℝ) *
                          Real.log ((q : ℝ) * (T + 2))) ≤
                        |U + rho.im|)) →
                  ‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
                      dirichletExplicitFormulaIntegrand chi x
                        ((sigma : ℂ) + U * I)‖ ≤
                    640 * (A : ℝ) * C * x *
                      Real.log ((q : ℝ) * x) ^ 2 / T ∧
                  ‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
                      dirichletExplicitFormulaIntegrand chi x
                        ((sigma : ℂ) - U * I)‖ ≤
                    640 * (A : ℝ) * C * x *
                      Real.log ((q : ℝ) * x) ^ 2 / T := by
  obtain ⟨A, hA, hpointwise⟩ :=
    exists_nat_norm_logDeriv_LFunction_primitive_horizontal_le
  refine ⟨A, hA, ?_⟩
  intro C hC q _ hq chi hchi x T U hT hTx hU hclear
  let a : ℝ := -1 / 2
  let b : ℝ := 1 + 1 / Real.log x
  let L : ℝ := Real.log ((q : ℝ) * (T + 2))
  let Q : ℝ := Real.log ((q : ℝ) * x)
  let K : ℝ := 10 * (A : ℝ) * C * L ^ 2
  have hx : 2 ≤ x := hT.trans hTx
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hab : a ≤ b := by
    dsimp [a, b]
    linarith [one_div_pos.mpr hlogx]
  have hlogHalf : (1 / 2 : ℝ) < Real.log x := by
    have hlogTwo : Real.log 2 ≤ Real.log x :=
      Real.log_le_log (by norm_num) hx
    nlinarith [Real.log_two_gt_d9]
  have hinvLog : 1 / Real.log x ≤ 2 := by
    apply (div_le_iff₀ hlogx).2
    nlinarith
  have hbThree : b ≤ 3 := by
    dsimp [b]
    linarith
  have hlength : b - a ≤ 4 := by
    dsimp [a]
    linarith
  have hTpos : 0 < T := by linarith
  have hU0 : 0 ≤ U := by linarith [hT, hU.1]
  have htUpper : T ≤ |U| := by simpa [abs_of_nonneg hU0] using hU.1
  have htLower : T ≤ |-U| := by simpa [abs_neg] using htUpper
  have hLone : (1 : ℝ) ≤ L := by
    simpa [L] using one_le_dirichletHorizontalLogScale (q := q) hT
  have hL0 : 0 ≤ L := zero_le_one.trans hLone
  have hK0 : 0 ≤ K := by
    dsimp [K]
    positivity
  have hintegrable :=
    intervalIntegrable_dirichletExplicitFormulaIntegrand_primitive_horizontal
      hC hq chi hchi hT hU hclear hx
  have hupperLog : ∀ r ∈ Icc a b,
      ‖logDeriv (DirichletCharacter.LFunction chi)
          ((r : ℂ) + U * I)‖ ≤ K := by
    intro r hr
    have hp := hpointwise C hC q hq chi hchi T U r hT hU
      (by dsimp [a] at hr; linarith [hr.1])
      (hr.2.trans hbThree) hclear
    simpa [K, L] using hp.1
  have hlowerLog : ∀ r ∈ Icc a b,
      ‖logDeriv (DirichletCharacter.LFunction chi)
          ((r : ℂ) + ((-U : ℝ) : ℂ) * I)‖ ≤ K := by
    intro r hr
    have hp := hpointwise C hC q hq chi hchi T U r hT hU
      (by dsimp [a] at hr; linarith [hr.1])
      (hr.2.trans hbThree) hclear
    simpa [K, L, sub_eq_add_neg] using hp.2
  have hlowerIntegrable : IntervalIntegrable
      (fun r : ℝ => dirichletExplicitFormulaIntegrand chi x
        ((r : ℂ) + ((-U : ℝ) : ℂ) * I)) volume a b := by
    simpa [a, b, sub_eq_add_neg] using hintegrable.2
  have hupperRaw :=
    norm_intervalIntegral_dirichletExplicitFormulaIntegrand_horizontal_le
      chi (x := x) (a := a) (b := b) (t := U) (T := T) (K := K)
      hx hab (by simp [b]) hTpos htUpper hK0
      (by simpa [a, b] using hintegrable.1) hupperLog
  have hlowerRaw :=
    norm_intervalIntegral_dirichletExplicitFormulaIntegrand_horizontal_le
      chi (x := x) (a := a) (b := b) (t := -U) (T := T) (K := K)
      hx hab (by simp [b]) hTpos htLower hK0 hlowerIntegrable hlowerLog
  have hqTwo : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hsourceArg : (4 : ℝ) ≤ (q : ℝ) * x := by nlinarith
  have hQ0 : 0 ≤ Q := by
    dsimp [Q]
    exact Real.log_nonneg (by linarith)
  have hbaseArgPos : 0 < (q : ℝ) * (T + 2) := by positivity
  have hargFirst : (q : ℝ) * (T + 2) ≤ 2 * ((q : ℝ) * x) := by
    have hheight : T + 2 ≤ 2 * x := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hheight hq0]
  have hargSecond : 2 * ((q : ℝ) * x) ≤ ((q : ℝ) * x) ^ 2 := by
    nlinarith [hsourceArg, sq_nonneg ((q : ℝ) * x - 2)]
  have hLQ : L ≤ 2 * Q := by
    calc
      L = Real.log ((q : ℝ) * (T + 2)) := rfl
      _ ≤ Real.log (((q : ℝ) * x) ^ 2) :=
        Real.log_le_log hbaseArgPos (hargFirst.trans hargSecond)
      _ = 2 * Q := by
        rw [Real.log_pow]
        simp [Q]
  have hLsq : L ^ 2 ≤ 4 * Q ^ 2 := by
    calc
      L ^ 2 ≤ (2 * Q) ^ 2 := pow_le_pow_left₀ hL0 hLQ 2
      _ = 4 * Q ^ 2 := by ring
  have hselectedUpper :
      ‖∫ r in a..b, dirichletExplicitFormulaIntegrand chi x
          ((r : ℂ) + U * I)‖ ≤
        160 * (A : ℝ) * C * x * L ^ 2 / T := by
    calc
      ‖∫ r in a..b, dirichletExplicitFormulaIntegrand chi x
          ((r : ℂ) + U * I)‖ ≤ (4 * K * x / T) * (b - a) := hupperRaw
      _ ≤ (4 * K * x / T) * 4 :=
        mul_le_mul_of_nonneg_left hlength (by positivity)
      _ = 160 * (A : ℝ) * C * x * L ^ 2 / T := by
        simp [K]
        ring
  have hselectedLower :
      ‖∫ r in a..b, dirichletExplicitFormulaIntegrand chi x
          ((r : ℂ) + ((-U : ℝ) : ℂ) * I)‖ ≤
        160 * (A : ℝ) * C * x * L ^ 2 / T := by
    calc
      ‖∫ r in a..b, dirichletExplicitFormulaIntegrand chi x
          ((r : ℂ) + ((-U : ℝ) : ℂ) * I)‖ ≤
            (4 * K * x / T) * (b - a) := hlowerRaw
      _ ≤ (4 * K * x / T) * 4 :=
        mul_le_mul_of_nonneg_left hlength (by positivity)
      _ = 160 * (A : ℝ) * C * x * L ^ 2 / T := by
        simp [K]
        ring
  have hcoefficient : 0 ≤ 160 * (A : ℝ) * C * x := by positivity
  have hsourceNumerator :
      160 * (A : ℝ) * C * x * L ^ 2 ≤
        640 * (A : ℝ) * C * x * Q ^ 2 := by
    calc
      160 * (A : ℝ) * C * x * L ^ 2 ≤
          (160 * (A : ℝ) * C * x) * (4 * Q ^ 2) :=
        mul_le_mul_of_nonneg_left hLsq hcoefficient
      _ = 640 * (A : ℝ) * C * x * Q ^ 2 := by ring
  constructor
  · have hfinal := hselectedUpper.trans
      (div_le_div_of_nonneg_right hsourceNumerator hTpos.le)
    simpa [a, b, L, Q] using hfinal
  · have hfinal := hselectedLower.trans
      (div_le_div_of_nonneg_right hsourceNumerator hTpos.le)
    simpa [a, b, L, Q, sub_eq_add_neg] using hfinal

theorem norm_dirichletExplicitFormulaKernel_leftEdge_le
    {x t : ℝ} (hx : 2 ≤ x) :
    ‖dirichletExplicitFormulaKernel x
        (((-1 / 2 : ℝ) : ℂ) + t * Complex.I)‖ ≤
      6 / (|t| + 1) := by
  let s : ℂ := ((-1 / 2 : ℝ) : ℂ) + t * I
  have hxpos : 0 < x := by linarith
  have hxone : (1 : ℝ) ≤ x := by linarith
  have hs : s ≠ 0 := by
    intro hsZero
    have hre := congrArg Complex.re hsZero
    norm_num [s] at hre
  rw [show (((-1 / 2 : ℝ) : ℂ) + t * I) = s by rfl,
    dirichletExplicitFormulaKernel_eq_cpow_sub_one_div hxpos hs,
    norm_div]
  have hpow : x ^ (-1 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hxone (by norm_num)
  have hnum : ‖(x : ℂ) ^ s - 1‖ ≤ 2 := by
    calc
      ‖(x : ℂ) ^ s - 1‖ ≤ ‖(x : ℂ) ^ s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = x ^ (-1 / 2 : ℝ) + 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
        simp [s]
      _ ≤ 2 := by linarith
  have hhalf : (1 / 2 : ℝ) ≤ ‖s‖ := by
    calc
      (1 / 2 : ℝ) = |s.re| := by norm_num [s]
      _ ≤ ‖s‖ := Complex.abs_re_le_norm s
  have htNorm : |t| ≤ ‖s‖ := by
    calc
      |t| = |s.im| := by simp [s]
      _ ≤ ‖s‖ := Complex.abs_im_le_norm s
  have hscale : |t| + 1 ≤ 3 * ‖s‖ := by nlinarith
  have hsNormPos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hheightPos : 0 < |t| + 1 := by linarith [abs_nonneg t]
  calc
    ‖(x : ℂ) ^ s - 1‖ / ‖s‖ ≤ 2 / ‖s‖ :=
      div_le_div_of_nonneg_right hnum hsNormPos.le
    _ ≤ 6 / (|t| + 1) := by
      apply (div_le_div_iff₀ hsNormPos hheightPos).2
      nlinarith

theorem integral_inv_abs_add_one_neg_eq
    {U : ℝ} (hU : 0 ≤ U) :
    (∫ t in -U..U, (|t| + 1)⁻¹) =
      2 * Real.log (U + 1) := by
  let w : ℝ → ℝ := fun t => (|t| + 1)⁻¹
  have hwContinuous : Continuous w := by
    dsimp [w]
    exact (continuous_abs.add continuous_const).inv₀ (fun t => by
      have ht : 0 < |t| + 1 := by linarith [abs_nonneg t]
      exact ht.ne')
  have hpos : (∫ t in 0..U, w t) = Real.log (U + 1) := by
    rw [intervalIntegral.integral_congr (f := w)
      (g := fun t : ℝ => (t + 1)⁻¹)]
    · rw [intervalIntegral.integral_comp_add_right (fun t : ℝ => t⁻¹) 1,
        integral_inv_of_pos (by norm_num) (by linarith)]
      simp
    · intro t ht
      rw [uIcc_of_le hU] at ht
      simp [w, abs_of_nonneg ht.1]
  have hneg : (∫ t in -U..0, w t) = ∫ t in 0..U, w t := by
    calc
      (∫ t in -U..0, w t) = ∫ t in 0..U, w (-t) := by
        symm
        simpa only [neg_zero] using intervalIntegral.integral_comp_neg
          (a := 0) (b := U) w
      _ = ∫ t in 0..U, w t := by
        apply intervalIntegral.integral_congr
        intro t _ht
        simp [w]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hwContinuous.intervalIntegrable (-U) 0)
      (hwContinuous.intervalIntegrable 0 U),
    hneg, hpos]
  ring

theorem norm_intervalIntegral_dirichletExplicitFormulaIntegrand_leftEdge_le
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    {x U K : ℝ} (hx : 2 ≤ x) (hU : 0 ≤ U) (hK : 0 ≤ K)
    (hIntegrable : IntervalIntegrable
      (fun t : ℝ => dirichletExplicitFormulaIntegrand chi x
        (((-1 / 2 : ℝ) : ℂ) + t * Complex.I))
      MeasureTheory.volume (-U) U)
    (hLogDeriv : ∀ t ∈ Set.Icc (-U) U,
      ‖logDeriv (DirichletCharacter.LFunction chi)
        (((-1 / 2 : ℝ) : ℂ) + t * Complex.I)‖ ≤ K) :
    ‖∫ t in -U..U,
        dirichletExplicitFormulaIntegrand chi x
          (((-1 / 2 : ℝ) : ℂ) + t * Complex.I)‖ ≤
      12 * K * Real.log (U + 1) := by
  let w : ℝ → ℝ := fun t => (|t| + 1)⁻¹
  let g : ℝ → ℝ := fun t => 6 * K * w t
  have hab : -U ≤ U := by linarith
  have hwContinuous : Continuous w := by
    dsimp [w]
    exact (continuous_abs.add continuous_const).inv₀ (fun t => by
      have ht : 0 < |t| + 1 := by linarith [abs_nonneg t]
      exact ht.ne')
  have hgIntegrable : IntervalIntegrable g volume (-U) U :=
    (continuous_const.mul hwContinuous).intervalIntegrable _ _
  have hpoint : ∀ t ∈ Icc (-U) U,
      ‖dirichletExplicitFormulaIntegrand chi x
        (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤ g t := by
    intro t ht
    have hlog := hLogDeriv t ht
    have hkernel := norm_dirichletExplicitFormulaKernel_leftEdge_le
      (x := x) (t := t) hx
    rw [dirichletExplicitFormulaIntegrand, norm_mul, norm_neg]
    calc
      ‖logDeriv (DirichletCharacter.LFunction chi)
          (((-1 / 2 : ℝ) : ℂ) + t * I)‖ *
          ‖dirichletExplicitFormulaKernel x
            (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤
        K * (6 / (|t| + 1)) :=
          mul_le_mul hlog hkernel (norm_nonneg _) hK
      _ = g t := by simp [g, w, div_eq_mul_inv]; ring
  calc
    ‖∫ t in -U..U,
        dirichletExplicitFormulaIntegrand chi x
          (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤
        ∫ t in -U..U,
          ‖dirichletExplicitFormulaIntegrand chi x
            (((-1 / 2 : ℝ) : ℂ) + t * I)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ t in -U..U, g t :=
      intervalIntegral.integral_mono_on hab hIntegrable.norm
        hgIntegrable hpoint
    _ = 12 * K * Real.log (U + 1) := by
      rw [show (∫ t in -U..U, g t) =
          6 * K * ∫ t in -U..U, (|t| + 1)⁻¹ by
        simp only [g, w, intervalIntegral.integral_const_mul],
        integral_inv_abs_add_one_neg_eq hU]
      ring

theorem intervalIntegrable_dirichletExplicitFormulaIntegrand_modOne_horizontal
    {C : ℕ} (hC : 2 ≤ C) {T U : ℝ} (hT : 2 ≤ T)
    (hU : U ∈ Icc T (T + 1))
    (hclear : ∀ rho : ℂ,
      (rho ≠ 1 ∨ (1 : DirichletCharacter ℂ 1) ≠ 1) →
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) rho = 0 →
          (1 / ((C : ℝ) * Real.log (T + 2)) ≤ |U - rho.im|) ∧
          (1 / ((C : ℝ) * Real.log (T + 2)) ≤ |U + rho.im|))
    {x : ℝ} (_hx : 2 ≤ x) :
    IntervalIntegrable
        (fun sigma : ℝ => dirichletExplicitFormulaIntegrand
          (1 : DirichletCharacter ℂ 1) x ((sigma : ℂ) + U * I))
        volume (-1 / 2) (1 + 1 / Real.log x) ∧
      IntervalIntegrable
        (fun sigma : ℝ => dirichletExplicitFormulaIntegrand
          (1 : DirichletCharacter ℂ 1) x ((sigma : ℂ) - U * I))
        volume (-1 / 2) (1 + 1 / Real.log x) := by
  let L : ℝ := Real.log (T + 2)
  let delta : ℝ := 1 / ((C : ℝ) * L)
  have hLone : (1 : ℝ) ≤ L := by
    simpa [L] using one_le_riemannZetaHorizontalLogScale hT
  have hCreal : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hdelta : 0 < delta :=
    one_div_pos.mpr (mul_pos (by linarith) (by linarith))
  have hUpos : 0 < U := by linarith [hT, hU.1]
  have hupperOne : ∀ sigma : ℝ, ((sigma : ℂ) + U * I) ≠ 1 := by
    intro sigma hs
    have him := congrArg Complex.im hs
    simp at him
    linarith
  have hlowerOne : ∀ sigma : ℝ, ((sigma : ℂ) - U * I) ≠ 1 := by
    intro sigma hs
    have him := congrArg Complex.im hs
    simp at him
    linarith
  have hupperNonzero : ∀ sigma : ℝ,
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)
        ((sigma : ℂ) + U * I) ≠ 0 := by
    intro sigma hsZero
    have hc := (hclear ((sigma : ℂ) + U * I)
      (Or.inl (hupperOne sigma)) hsZero).1
    have hfalse : delta ≤ 0 := by simpa [delta, L] using hc
    linarith
  have hlowerNonzero : ∀ sigma : ℝ,
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)
        ((sigma : ℂ) - U * I) ≠ 0 := by
    intro sigma hsZero
    have hc := (hclear ((sigma : ℂ) - U * I)
      (Or.inl (hlowerOne sigma)) hsZero).2
    have hfalse : delta ≤ 0 := by simpa [delta, L] using hc
    linarith
  have hupperPath : Continuous (fun sigma : ℝ => (sigma : ℂ) + U * I) :=
    Complex.continuous_ofReal.add continuous_const
  have hlowerPath : Continuous (fun sigma : ℝ => (sigma : ℂ) - U * I) :=
    Complex.continuous_ofReal.sub continuous_const
  have hupperContinuous : Continuous (fun sigma : ℝ =>
      dirichletExplicitFormulaIntegrand (1 : DirichletCharacter ℂ 1) x
        ((sigma : ℂ) + U * I)) := by
    rw [continuous_iff_continuousAt]
    intro sigma
    have hdiff :=
      differentiableAt_dirichletExplicitFormulaIntegrand_one_of_ne_one_of_ne_zero
        x (hupperOne sigma) (hupperNonzero sigma)
    have hcomp := hdiff.continuousAt.comp
      (f := fun r : ℝ => (r : ℂ) + U * I) hupperPath.continuousAt
    change ContinuousAt
      (dirichletExplicitFormulaIntegrand
        (1 : DirichletCharacter ℂ 1) x ∘
          fun r : ℝ => (r : ℂ) + U * I) sigma
    exact hcomp
  have hlowerContinuous : Continuous (fun sigma : ℝ =>
      dirichletExplicitFormulaIntegrand (1 : DirichletCharacter ℂ 1) x
        ((sigma : ℂ) - U * I)) := by
    rw [continuous_iff_continuousAt]
    intro sigma
    have hdiff :=
      differentiableAt_dirichletExplicitFormulaIntegrand_one_of_ne_one_of_ne_zero
        x (hlowerOne sigma) (hlowerNonzero sigma)
    have hcomp := hdiff.continuousAt.comp
      (f := fun r : ℝ => (r : ℂ) - U * I) hlowerPath.continuousAt
    change ContinuousAt
      (dirichletExplicitFormulaIntegrand
        (1 : DirichletCharacter ℂ 1) x ∘
          fun r : ℝ => (r : ℂ) - U * I) sigma
    exact hcomp
  exact ⟨hupperContinuous.intervalIntegrable _ _,
    hlowerContinuous.intervalIntegrable _ _⟩

end

section
open Complex Set
open scoped Interval

theorem
    exists_nat_norm_intervalIntegral_dirichletExplicitFormulaIntegrand_primitive_leftEdge_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q], 1 < q →
        ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ (x T U : ℝ), 2 ≤ T → T ≤ x →
            U ∈ Set.Icc T (T + 1) →
              ‖∫ t in -U..U,
                  dirichletExplicitFormulaIntegrand chi x
                    (((-1 / 2 : ℝ) : ℂ) + t * Complex.I)‖ ≤
                720 * (A : ℝ) * x *
                  Real.log ((q : ℝ) * x) ^ 2 / T := by
  obtain ⟨A, hA, hpointwise⟩ :=
    exists_nat_norm_logDeriv_LFunction_primitive_leftEdge_le
  refine ⟨A, hA, ?_⟩
  intro q _ hq chi hchi x T U hT hTx hU
  let L : ℝ := Real.log ((q : ℝ) * (U + 2))
  let R : ℝ := Real.log (U + 1)
  let Q : ℝ := Real.log ((q : ℝ) * x)
  let K : ℝ := 10 * (A : ℝ) * L
  have hx : 2 ≤ x := hT.trans hTx
  have hU0 : 0 ≤ U := by linarith [hT, hU.1]
  have hqOne : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqTwo : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) ≤ q := zero_le_one.trans hqOne
  have hA0 : (0 : ℝ) ≤ A := by positivity
  have hL0 : 0 ≤ L := by
    dsimp [L]
    apply Real.log_nonneg
    nlinarith [mul_le_mul hqOne
      (show (1 : ℝ) ≤ U + 2 by linarith)
      (by norm_num : (0 : ℝ) ≤ 1) hq0]
  have hR0 : 0 ≤ R := by
    dsimp [R]
    exact Real.log_nonneg (by linarith)
  have hK0 : 0 ≤ K := by
    dsimp [K]
    positivity
  have hintegrable :=
    intervalIntegrable_dirichletExplicitFormulaIntegrand_primitive_leftEdge
      hq chi hchi x U
  have hlogBound : ∀ t ∈ Icc (-U) U,
      ‖logDeriv (DirichletCharacter.LFunction chi)
        (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤ K := by
    intro t ht
    have htAbs : |t| ≤ U := abs_le.mpr ht
    have hargPos : 0 < (q : ℝ) * (|t| + 2) := by positivity
    have harg : (q : ℝ) * (|t| + 2) ≤ (q : ℝ) * (U + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hq0
    have hlog : Real.log ((q : ℝ) * (|t| + 2)) ≤ L := by
      dsimp [L]
      exact Real.log_le_log hargPos harg
    have hp := hpointwise q hq chi hchi t
    calc
      _ ≤ 10 * (A : ℝ) * Real.log ((q : ℝ) * (|t| + 2)) := hp
      _ ≤ 10 * (A : ℝ) * L := by gcongr
      _ = K := rfl
  have hraw :=
    norm_intervalIntegral_dirichletExplicitFormulaIntegrand_leftEdge_le
      chi hx hU0 hK0 hintegrable hlogBound
  have hxpos : 0 < x := by linarith
  have hxPlusThree : x + 3 ≤ x ^ 3 := by
    have hxSq : (3 : ℝ) ≤ x ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx)
        (show (0 : ℝ) ≤ x + 2 by linarith)]
    have hmul : 0 ≤ x * (x ^ 2 - 3) :=
      mul_nonneg hxpos.le (sub_nonneg.mpr hxSq)
    nlinarith
  have hxPlusTwo : x + 2 ≤ x ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx)
      (show (0 : ℝ) ≤ x + 1 by linarith)]
  have hqSq : (q : ℝ) ≤ (q : ℝ) ^ 2 := by
    nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hqOne)]
  have hqCubeStep : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 := by
    have hmul : 0 ≤ (q : ℝ) ^ 2 * ((q : ℝ) - 1) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hqOne)
    nlinarith
  have hqCube : (q : ℝ) ≤ (q : ℝ) ^ 3 := hqSq.trans hqCubeStep
  have hUxOne : U ≤ x + 1 := by
    calc
      U ≤ T + 1 := hU.2
      _ ≤ x + 1 := by linarith
  have hleftArg : (q : ℝ) * (U + 2) ≤
      ((q : ℝ) * x) ^ 3 := by
    calc
      (q : ℝ) * (U + 2) ≤ (q : ℝ) * (x + 3) := by
        exact mul_le_mul_of_nonneg_left (by linarith) hq0
      _ ≤ (q : ℝ) * x ^ 3 :=
        mul_le_mul_of_nonneg_left hxPlusThree hq0
      _ ≤ (q : ℝ) ^ 3 * x ^ 3 :=
        mul_le_mul_of_nonneg_right hqCube (by positivity)
      _ = ((q : ℝ) * x) ^ 3 := by ring
  have hrightArg : U + 1 ≤ ((q : ℝ) * x) ^ 2 := by
    have hxqx : x ≤ (q : ℝ) * x := by
      calc
        x = 1 * x := by ring
        _ ≤ (q : ℝ) * x := mul_le_mul_of_nonneg_right hqOne hxpos.le
    calc
      U + 1 ≤ x + 2 := by linarith
      _ ≤ x ^ 2 := hxPlusTwo
      _ ≤ ((q : ℝ) * x) ^ 2 := pow_le_pow_left₀ hxpos.le hxqx 2
  have hqxFour : (4 : ℝ) ≤ (q : ℝ) * x := by
    nlinarith [mul_le_mul hqTwo hx (by norm_num : (0 : ℝ) ≤ 2) hq0]
  have hQ0 : 0 ≤ Q := by
    dsimp [Q]
    exact Real.log_nonneg (by linarith)
  have hLQ : L ≤ 3 * Q := by
    calc
      L = Real.log ((q : ℝ) * (U + 2)) := rfl
      _ ≤ Real.log (((q : ℝ) * x) ^ 3) :=
        Real.log_le_log (by positivity) hleftArg
      _ = 3 * Q := by rw [Real.log_pow]; simp [Q]
  have hRQ : R ≤ 2 * Q := by
    calc
      R = Real.log (U + 1) := rfl
      _ ≤ Real.log (((q : ℝ) * x) ^ 2) :=
        Real.log_le_log (by linarith) hrightArg
      _ = 2 * Q := by rw [Real.log_pow]; simp [Q]
  have hLR : L * R ≤ 6 * Q ^ 2 := by
    calc
      L * R ≤ (3 * Q) * (2 * Q) :=
        mul_le_mul hLQ hRQ hR0 (by positivity)
      _ = 6 * Q ^ 2 := by ring
  have hsource :
      ‖∫ t in -U..U, dirichletExplicitFormulaIntegrand chi x
          (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤
        720 * (A : ℝ) * Q ^ 2 := by
    calc
      _ ≤ 12 * K * R := by simpa [R] using hraw
      _ = (120 * (A : ℝ)) * (L * R) := by simp [K]; ring
      _ ≤ (120 * (A : ℝ)) * (6 * Q ^ 2) :=
        mul_le_mul_of_nonneg_left hLR (by positivity)
      _ = 720 * (A : ℝ) * Q ^ 2 := by ring
  have hTpos : 0 < T := by linarith
  have hratio : (1 : ℝ) ≤ x / T :=
    (le_div_iff₀ hTpos).2 (by simpa using hTx)
  calc
    _ ≤ 720 * (A : ℝ) * Q ^ 2 := hsource
    _ ≤ (720 * (A : ℝ) * Q ^ 2) * (x / T) :=
      le_mul_of_one_le_right (by positivity) hratio
    _ = 720 * (A : ℝ) * x *
        Real.log ((q : ℝ) * x) ^ 2 / T := by simp [Q]; ring

theorem
    exists_nat_norm_intervalIntegral_dirichletExplicitFormulaIntegrand_modOne_leftEdge_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (x T U : ℝ), 2 ≤ T → T ≤ x →
        U ∈ Set.Icc T (T + 1) →
          ‖∫ t in -U..U,
              dirichletExplicitFormulaIntegrand
                (1 : DirichletCharacter ℂ 1) x
                  (((-1 / 2 : ℝ) : ℂ) + t * Complex.I)‖ ≤
            720 * (A : ℝ) * x * Real.log x ^ 2 / T := by
  obtain ⟨A, hA, hpointwise⟩ :=
    exists_nat_norm_logDeriv_LFunction_modOne_leftEdge_le
  refine ⟨A, hA, ?_⟩
  intro x T U hT hTx hU
  let L : ℝ := Real.log (U + 2)
  let R : ℝ := Real.log (U + 1)
  let Q : ℝ := Real.log x
  let K : ℝ := 10 * (A : ℝ) * L
  have hx : 2 ≤ x := hT.trans hTx
  have hU0 : 0 ≤ U := by linarith [hT, hU.1]
  have hL0 : 0 ≤ L := by
    dsimp [L]
    exact Real.log_nonneg (by linarith)
  have hR0 : 0 ≤ R := by
    dsimp [R]
    exact Real.log_nonneg (by linarith)
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hintegrable :=
    intervalIntegrable_dirichletExplicitFormulaIntegrand_modOne_leftEdge x U
  have hlogBound : ∀ t ∈ Icc (-U) U,
      ‖logDeriv (DirichletCharacter.LFunction
        (1 : DirichletCharacter ℂ 1))
          (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤ K := by
    intro t ht
    have htAbs : |t| ≤ U := abs_le.mpr ht
    have hlog : Real.log (|t| + 2) ≤ L := by
      dsimp [L]
      exact Real.log_le_log (by positivity) (by linarith)
    have hp := hpointwise t
    calc
      _ ≤ 10 * (A : ℝ) * Real.log (|t| + 2) := hp
      _ ≤ 10 * (A : ℝ) * L := by gcongr
      _ = K := rfl
  have hraw :=
    norm_intervalIntegral_dirichletExplicitFormulaIntegrand_leftEdge_le
      (1 : DirichletCharacter ℂ 1) hx hU0 hK0 hintegrable hlogBound
  have hxpos : 0 < x := by linarith
  have hxPlusThree : x + 3 ≤ x ^ 3 := by
    have hxSq : (3 : ℝ) ≤ x ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx)
        (show (0 : ℝ) ≤ x + 2 by linarith)]
    have hmul : 0 ≤ x * (x ^ 2 - 3) :=
      mul_nonneg hxpos.le (sub_nonneg.mpr hxSq)
    nlinarith
  have hxPlusTwo : x + 2 ≤ x ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx)
      (show (0 : ℝ) ≤ x + 1 by linarith)]
  have hUxOne : U ≤ x + 1 := by
    calc
      U ≤ T + 1 := hU.2
      _ ≤ x + 1 := by linarith
  have hleftArg : U + 2 ≤ x ^ 3 :=
    (by linarith : U + 2 ≤ x + 3).trans hxPlusThree
  have hrightArg : U + 1 ≤ x ^ 2 :=
    (by linarith : U + 1 ≤ x + 2).trans hxPlusTwo
  have hQ0 : 0 ≤ Q := by
    dsimp [Q]
    exact Real.log_nonneg (by linarith)
  have hLQ : L ≤ 3 * Q := by
    calc
      L = Real.log (U + 2) := rfl
      _ ≤ Real.log (x ^ 3) := Real.log_le_log (by linarith) hleftArg
      _ = 3 * Q := by rw [Real.log_pow]; simp [Q]
  have hRQ : R ≤ 2 * Q := by
    calc
      R = Real.log (U + 1) := rfl
      _ ≤ Real.log (x ^ 2) := Real.log_le_log (by linarith) hrightArg
      _ = 2 * Q := by rw [Real.log_pow]; simp [Q]
  have hLR : L * R ≤ 6 * Q ^ 2 := by
    calc
      L * R ≤ (3 * Q) * (2 * Q) :=
        mul_le_mul hLQ hRQ hR0 (by positivity)
      _ = 6 * Q ^ 2 := by ring
  have hsource :
      ‖∫ t in -U..U,
          dirichletExplicitFormulaIntegrand
            (1 : DirichletCharacter ℂ 1) x
              (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤
        720 * (A : ℝ) * Q ^ 2 := by
    calc
      _ ≤ 12 * K * R := by simpa [R] using hraw
      _ = (120 * (A : ℝ)) * (L * R) := by simp [K]; ring
      _ ≤ (120 * (A : ℝ)) * (6 * Q ^ 2) :=
        mul_le_mul_of_nonneg_left hLR (by positivity)
      _ = 720 * (A : ℝ) * Q ^ 2 := by ring
  have hTpos : 0 < T := by linarith
  have hratio : (1 : ℝ) ≤ x / T :=
    (le_div_iff₀ hTpos).2 (by simpa using hTx)
  calc
    _ ≤ 720 * (A : ℝ) * Q ^ 2 := hsource
    _ ≤ (720 * (A : ℝ) * Q ^ 2) * (x / T) :=
      le_mul_of_one_le_right (by positivity) hratio
    _ = 720 * (A : ℝ) * x * Real.log x ^ 2 / T := by simp [Q]; ring

end

section
open Complex Set

section RiemannZetaHorizontalLogDerivative
theorem log_riemannZetaSelectedHeightScale_le_two_mul
    {T U : ℝ} (hT : 2 ≤ T) (hU : U ∈ Icc T (T + 1)) :
    Real.log (|U| + 2) ≤ 2 * Real.log (T + 2) := by
  have hU0 : 0 ≤ U := by linarith [hT, hU.1]
  have hheight : U + 2 ≤ (T + 2) ^ 2 := by
    nlinarith [hU.2, sq_nonneg T]
  calc
    Real.log (|U| + 2) ≤ Real.log ((T + 2) ^ 2) := by
      rw [abs_of_nonneg hU0]
      exact Real.log_le_log (by linarith) hheight
    _ = 2 * Real.log (T + 2) := by
      rw [Real.log_pow]
      norm_num

end RiemannZetaHorizontalLogDerivative

theorem exists_nat_norm_logDeriv_LFunction_modOne_horizontal_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ C : ℕ, 2 ≤ C →
        ∀ (T U sigma : ℝ), 2 ≤ T →
          U ∈ Icc T (T + 1) →
            -1 ≤ sigma → sigma ≤ 3 →
              (∀ rho : ℂ,
                (rho ≠ 1 ∨ (1 : DirichletCharacter ℂ 1) ≠ 1) →
                  DirichletCharacter.LFunction
                      (1 : DirichletCharacter ℂ 1) rho = 0 →
                    (1 / ((C : ℝ) * Real.log (T + 2)) ≤
                      |U - rho.im|) ∧
                    (1 / ((C : ℝ) * Real.log (T + 2)) ≤
                      |U + rho.im|)) →
                ‖logDeriv (DirichletCharacter.LFunction
                    (1 : DirichletCharacter ℂ 1))
                    ((sigma : ℂ) + U * I)‖ ≤
                  10 * (A : ℝ) * C * Real.log (T + 2) ^ 2 ∧
                ‖logDeriv (DirichletCharacter.LFunction
                    (1 : DirichletCharacter ℂ 1))
                    ((sigma : ℂ) - U * I)‖ ≤
                  10 * (A : ℝ) * C * Real.log (T + 2) ^ 2 := by
  obtain ⟨Af, hAf, hfixed⟩ :=
    exists_nat_norm_logDeriv_riemannZeta₁_sub_radiusSix_divisor_finsum_le
  obtain ⟨Ad, _hAd, hmass⟩ :=
    exists_nat_finsum_divisor_riemannZeta₁_radiusSix_le
  let A := max Af Ad
  refine ⟨A, hAf.trans (Nat.le_max_left Af Ad), ?_⟩
  intro C hC T U sigma hT hU hsigmaLower hsigmaUpper hclear
  let L : ℝ := Real.log (T + 2)
  let delta : ℝ := 1 / ((C : ℝ) * L)
  have hLone : (1 : ℝ) ≤ L := by
    simpa [L] using one_le_riemannZetaHorizontalLogScale hT
  have hL0 : 0 ≤ L := zero_le_one.trans hLone
  have hCreal : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hC0 : (0 : ℝ) ≤ C := by positivity
  have hdelta : 0 < delta :=
    one_div_pos.mpr (mul_pos (by linarith) (by linarith))
  have hU0 : 0 ≤ U := by linarith [hT, hU.1]
  have hheightLog : Real.log (|U| + 2) ≤ 2 * L := by
    simpa [L] using log_riemannZetaSelectedHeightScale_le_two_mul hT hU
  have hAfA : Af ≤ A := Nat.le_max_left Af Ad
  have hAdA : Ad ≤ A := Nat.le_max_right Af Ad
  have hAfAReal : (Af : ℝ) ≤ A := by exact_mod_cast hAfA
  have hAdAReal : (Ad : ℝ) ≤ A := by exact_mod_cast hAdA
  have hA37 : 37 ≤ A := hAf.trans hAfA
  have hA0 : (0 : ℝ) ≤ A := by positivity
  have hbound : ∀ (t : ℝ), |t| = U →
      (∀ rho : ℂ, riemannZeta rho = 0 → rho ≠ 1 →
        delta ≤ |t - rho.im|) →
      ∀ (r : ℝ), -1 ≤ r → r ≤ 3 →
        ‖logDeriv riemannZeta ((r : ℂ) + t * I)‖ ≤
          10 * (A : ℝ) * C * L ^ 2 := by
    intro t htAbs hclearSigned r hrLower hrUpper
    let s : ℂ := (r : ℂ) + t * I
    let D : ℂ → ℤ := MeromorphicOn.divisor riemannZeta₁
      (closedBall ((2 : ℂ) + t * I) 6)
    have hlogt : Real.log (|t| + 2) ≤ 2 * L := by
      simpa [htAbs, abs_of_nonneg hU0] using hheightLog
    have hlogt0 : 0 ≤ Real.log (|t| + 2) :=
      Real.log_nonneg (by linarith [abs_nonneg t])
    have hsDisk : s ∈ closedBall ((2 : ℂ) + t * I) 3 := by
      rw [mem_closedBall, Complex.dist_eq]
      have hsSub : s - ((2 : ℂ) + t * I) = ((r - 2 : ℝ) : ℂ) := by
        dsimp [s]
        push_cast
        ring
      rw [hsSub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor
      · linarith
      · linarith
    have hsOne : s ≠ 1 := by
      intro hsEq
      have ht0 : 0 < |t| := by
        rw [htAbs]
        linarith [hT, hU.1]
      exact (abs_pos.mp ht0) (by simpa [s] using congrArg Complex.im hsEq)
    have hsZeta : riemannZeta s ≠ 0 := by
      intro hsZero
      have hsep := hclearSigned s hsZero hsOne
      have hsim : s.im = t := by simp [s]
      rw [hsim, sub_self, abs_zero] at hsep
      linarith
    have hsZetaOne : riemannZeta₁ s ≠ 0 := by
      intro hsZero
      have hfactor := riemannZeta_eq_inv_sub_mul hsOne
      rw [hsZero, mul_zero] at hfactor
      exact hsZeta hfactor
    have hresidual0 := hfixed t s hsDisk hsZetaOne
    have hprodResidual :
        (Af : ℝ) * Real.log (|t| + 2) ≤ (A : ℝ) * (2 * L) :=
      mul_le_mul hAfAReal hlogt hlogt0 hA0
    have hresidual :
        ‖logDeriv riemannZeta₁ s -
            ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
          32 * (A : ℝ) * L / 3 := by
      calc
        _ ≤ 16 * ((Af : ℝ) * Real.log (|t| + 2)) / 3 := by
          simpa [D] using hresidual0
        _ ≤ 16 * ((A : ℝ) * (2 * L)) / 3 := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hprodResidual (by norm_num))
            (by norm_num)
        _ = 32 * (A : ℝ) * L / 3 := by ring
    have hDfinite : D.support.Finite := by
      simpa [D] using divisor_riemannZeta₁_closedBall_support_finite
        ((2 : ℂ) + t * I) 6
    have hDnonneg : 0 ≤ D := by
      intro rho
      exact (divisor_riemannZeta₁_nonneg
        (closedBall ((2 : ℂ) + t * I) 6)) rho
    have hDsep : ∀ rho ∈ D.support, delta ≤ ‖s - rho‖ := by
      intro rho hrho
      have hrhoDisk : rho ∈ closedBall ((2 : ℂ) + t * I) 6 :=
        (MeromorphicOn.divisor riemannZeta₁
          (closedBall ((2 : ℂ) + t * I) 6)).supportWithinDomain
            (by simpa [D] using hrho)
      have hrhoReg : riemannZeta₁ rho = 0 :=
        (mem_support_divisor_riemannZeta₁_iff hrhoDisk).1
          (by simpa [D] using hrho)
      have hrhoOne : rho ≠ 1 := by
        intro h
        subst rho
        rw [riemannZeta₁_one] at hrhoReg
        exact one_ne_zero hrhoReg
      have hrhoZero : riemannZeta rho = 0 := by
        have hfactor := riemannZeta_eq_inv_sub_mul hrhoOne
        rw [hrhoReg, mul_zero] at hfactor
        exact hfactor
      calc
        delta ≤ |t - rho.im| := hclearSigned rho hrhoZero hrhoOne
        _ = |(s - rho).im| := by simp [s]
        _ ≤ ‖s - rho‖ := Complex.abs_im_le_norm _
    have hsum0 := norm_finsum_intCast_div_sub_le
      D hDfinite hDnonneg hdelta hDsep
    have hmass0 := hmass t
    have hprodMass :
        (Ad : ℝ) * Real.log (|t| + 2) ≤ (A : ℝ) * (2 * L) :=
      mul_le_mul hAdAReal hlogt hlogt0 hA0
    have hmassBound : ((∑ᶠ rho : ℂ, D rho : ℤ) : ℝ) ≤
        4 * (A : ℝ) * L := by
      calc
        _ ≤ 2 * (Ad : ℝ) * Real.log (|t| + 2) := by
          simpa [D] using hmass0
        _ ≤ 2 * ((A : ℝ) * (2 * L)) := by nlinarith
        _ = 4 * (A : ℝ) * L := by ring
    have hsum : ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
        4 * (A : ℝ) * C * L ^ 2 := by
      calc
        _ ≤ ((∑ᶠ rho : ℂ, D rho : ℤ) : ℝ) / delta := hsum0
        _ ≤ (4 * (A : ℝ) * L) / delta :=
          div_le_div_of_nonneg_right hmassBound hdelta.le
        _ = 4 * (A : ℝ) * C * L ^ 2 := by
          dsimp [delta]
          field_simp
    have hTnorm : 2 ≤ ‖s - 1‖ := by
      calc
        2 ≤ |t| := by simpa [htAbs] using hT.trans hU.1
        _ = |(s - 1).im| := by simp [s]
        _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm _
    have hpole : ‖(s - 1)⁻¹‖ ≤ 1 / 2 := by
      rw [norm_inv]
      simpa [one_div] using
        one_div_le_one_div_of_le (by norm_num) hTnorm
    have hrelation :=
      neg_logDeriv_riemannZeta_eq_pole_sub_regularized_of_ne_zero
        s hsOne hsZeta
    have hCLtwo : (2 : ℝ) ≤ (C : ℝ) * L := by
      nlinarith [mul_le_mul hCreal hLone
        (by norm_num : (0 : ℝ) ≤ 1) hC0]
    have hAL0 : 0 ≤ (A : ℝ) * L := mul_nonneg hA0 hL0
    have hscaleProduct : 2 * ((A : ℝ) * L) ≤
        ((C : ℝ) * L) * ((A : ℝ) * L) :=
      mul_le_mul_of_nonneg_right hCLtwo hAL0
    have hhalf : (1 / 2 : ℝ) ≤
        (2 / 3) * (A : ℝ) * C * L ^ 2 := by
      have hAreal : (37 : ℝ) ≤ A := by exact_mod_cast hA37
      nlinarith [mul_le_mul hCreal hLone
        (by norm_num : (0 : ℝ) ≤ 1) hC0]
    have hregularTotal : ‖logDeriv riemannZeta₁ s‖ ≤
        ‖logDeriv riemannZeta₁ s -
          ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ +
        ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ := by
      calc
        ‖logDeriv riemannZeta₁ s‖ =
            ‖(logDeriv riemannZeta₁ s -
                ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)) +
              ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    calc
      ‖logDeriv riemannZeta s‖ =
          ‖logDeriv riemannZeta₁ s - (s - 1)⁻¹‖ := by
        have heq : logDeriv riemannZeta s =
            logDeriv riemannZeta₁ s - (s - 1)⁻¹ := by
          linear_combination -hrelation
        rw [heq]
      _ ≤ ‖logDeriv riemannZeta₁ s‖ + ‖(s - 1)⁻¹‖ := norm_sub_le _ _
      _ ≤ (‖logDeriv riemannZeta₁ s -
            ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ +
          ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖) +
            ‖(s - 1)⁻¹‖ := add_le_add hregularTotal le_rfl
      _ ≤ 32 * (A : ℝ) * L / 3 +
          4 * (A : ℝ) * C * L ^ 2 + 1 / 2 :=
        (add_le_add) (add_le_add hresidual hsum) hpole
      _ ≤ 10 * (A : ℝ) * C * L ^ 2 := by
        nlinarith [hscaleProduct, hhalf]
  constructor
  · have hu := hbound U (abs_of_nonneg hU0)
        (fun rho hrho hrhoOne =>
          (hclear rho (Or.inl hrhoOne) (by simpa using hrho)).1)
        sigma hsigmaLower hsigmaUpper
    simpa [L, DirichletCharacter.LFunction_modOne_eq] using hu
  · have hl := hbound (-U) (by rw [abs_neg, abs_of_nonneg hU0])
        (fun rho hrho hrhoOne => by
          have hc :=
            (hclear rho (Or.inl hrhoOne) (by simpa using hrho)).2
          convert hc using 1
          rw [show -U - rho.im = -(U + rho.im) by ring, abs_neg])
        sigma hsigmaLower hsigmaUpper
    simpa [L, sub_eq_add_neg, DirichletCharacter.LFunction_modOne_eq]
      using hl

end

section
open Complex Set
open scoped Interval

theorem
    exists_nat_norm_intervalIntegral_dirichletExplicitFormulaIntegrand_modOne_horizontal_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ C : ℕ, 2 ≤ C →
        ∀ (x T U : ℝ), 2 ≤ T → T ≤ x →
          U ∈ Icc T (T + 1) →
            (∀ rho : ℂ,
              (rho ≠ 1 ∨ (1 : DirichletCharacter ℂ 1) ≠ 1) →
                DirichletCharacter.LFunction
                    (1 : DirichletCharacter ℂ 1) rho = 0 →
                  (1 / ((C : ℝ) * Real.log (T + 2)) ≤
                    |U - rho.im|) ∧
                  (1 / ((C : ℝ) * Real.log (T + 2)) ≤
                    |U + rho.im|)) →
              ‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
                  dirichletExplicitFormulaIntegrand
                    (1 : DirichletCharacter ℂ 1) x
                    ((sigma : ℂ) + U * I)‖ ≤
                640 * (A : ℝ) * C * x * Real.log x ^ 2 / T ∧
              ‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
                  dirichletExplicitFormulaIntegrand
                    (1 : DirichletCharacter ℂ 1) x
                    ((sigma : ℂ) - U * I)‖ ≤
                640 * (A : ℝ) * C * x * Real.log x ^ 2 / T := by
  obtain ⟨A, hA, hpointwise⟩ :=
    exists_nat_norm_logDeriv_LFunction_modOne_horizontal_le
  refine ⟨A, hA, ?_⟩
  intro C hC x T U hT hTx hU hclear
  let a : ℝ := -1 / 2
  let b : ℝ := 1 + 1 / Real.log x
  let L : ℝ := Real.log (T + 2)
  let Q : ℝ := Real.log x
  let K : ℝ := 10 * (A : ℝ) * C * L ^ 2
  have hx : 2 ≤ x := hT.trans hTx
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hab : a ≤ b := by
    dsimp [a, b]
    linarith [one_div_pos.mpr hlogx]
  have hlogHalf : (1 / 2 : ℝ) < Real.log x := by
    have hlogTwo : Real.log 2 ≤ Real.log x :=
      Real.log_le_log (by norm_num) hx
    nlinarith [Real.log_two_gt_d9]
  have hinvLog : 1 / Real.log x ≤ 2 := by
    apply (div_le_iff₀ hlogx).2
    nlinarith
  have hbThree : b ≤ 3 := by dsimp [b]; linarith
  have hlength : b - a ≤ 4 := by dsimp [a]; linarith
  have hTpos : 0 < T := by linarith
  have hU0 : 0 ≤ U := by linarith [hT, hU.1]
  have htUpper : T ≤ |U| := by
    simpa [abs_of_nonneg hU0] using hU.1
  have htLower : T ≤ |-U| := by simpa [abs_neg] using htUpper
  have hLone : (1 : ℝ) ≤ L := by
    simpa [L] using one_le_riemannZetaHorizontalLogScale hT
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hintegrable :=
    intervalIntegrable_dirichletExplicitFormulaIntegrand_modOne_horizontal
      hC hT hU hclear hx
  have hupperLog : ∀ r ∈ Icc a b,
      ‖logDeriv (DirichletCharacter.LFunction
        (1 : DirichletCharacter ℂ 1)) ((r : ℂ) + U * I)‖ ≤ K := by
    intro r hr
    have hp := hpointwise C hC T U r hT hU
      (by dsimp [a] at hr; linarith [hr.1])
      (hr.2.trans hbThree) hclear
    simpa [K, L] using hp.1
  have hlowerLog : ∀ r ∈ Icc a b,
      ‖logDeriv (DirichletCharacter.LFunction
        (1 : DirichletCharacter ℂ 1))
          ((r : ℂ) + ((-U : ℝ) : ℂ) * I)‖ ≤ K := by
    intro r hr
    have hp := hpointwise C hC T U r hT hU
      (by dsimp [a] at hr; linarith [hr.1])
      (hr.2.trans hbThree) hclear
    simpa [K, L, sub_eq_add_neg] using hp.2
  have hlowerIntegrable : IntervalIntegrable
      (fun r : ℝ => dirichletExplicitFormulaIntegrand
        (1 : DirichletCharacter ℂ 1) x
          ((r : ℂ) + ((-U : ℝ) : ℂ) * I)) volume a b := by
    simpa [a, b, sub_eq_add_neg] using hintegrable.2
  have hupperRaw :=
    norm_intervalIntegral_dirichletExplicitFormulaIntegrand_horizontal_le
      (1 : DirichletCharacter ℂ 1)
      (x := x) (a := a) (b := b) (t := U) (T := T) (K := K)
      hx hab (by simp [b]) hTpos htUpper hK0
      (by simpa [a, b] using hintegrable.1) hupperLog
  have hlowerRaw :=
    norm_intervalIntegral_dirichletExplicitFormulaIntegrand_horizontal_le
      (1 : DirichletCharacter ℂ 1)
      (x := x) (a := a) (b := b) (t := -U) (T := T) (K := K)
      hx hab (by simp [b]) hTpos htLower hK0 hlowerIntegrable hlowerLog
  have hL0 : 0 ≤ L := zero_le_one.trans hLone
  have hargPos : 0 < T + 2 := by linarith
  have harg : T + 2 ≤ x ^ 2 := by
    have hxpoly : x + 2 ≤ x ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx)
        (by linarith : 0 ≤ x + 1)]
    nlinarith
  have hLQ : L ≤ 2 * Q := by
    calc
      L = Real.log (T + 2) := rfl
      _ ≤ Real.log (x ^ 2) := Real.log_le_log hargPos harg
      _ = 2 * Q := by rw [Real.log_pow]; simp [Q]
  have hLsq : L ^ 2 ≤ 4 * Q ^ 2 := by
    calc
      L ^ 2 ≤ (2 * Q) ^ 2 := pow_le_pow_left₀ hL0 hLQ 2
      _ = 4 * Q ^ 2 := by ring
  have hselectedUpper :
      ‖∫ r in a..b, dirichletExplicitFormulaIntegrand
          (1 : DirichletCharacter ℂ 1) x ((r : ℂ) + U * I)‖ ≤
        160 * (A : ℝ) * C * x * L ^ 2 / T := by
    calc
      _ ≤ (4 * K * x / T) * (b - a) := hupperRaw
      _ ≤ (4 * K * x / T) * 4 :=
        mul_le_mul_of_nonneg_left hlength (by positivity)
      _ = 160 * (A : ℝ) * C * x * L ^ 2 / T := by
        simp [K]
        ring
  have hselectedLower :
      ‖∫ r in a..b, dirichletExplicitFormulaIntegrand
          (1 : DirichletCharacter ℂ 1) x
            ((r : ℂ) + ((-U : ℝ) : ℂ) * I)‖ ≤
        160 * (A : ℝ) * C * x * L ^ 2 / T := by
    calc
      _ ≤ (4 * K * x / T) * (b - a) := hlowerRaw
      _ ≤ (4 * K * x / T) * 4 :=
        mul_le_mul_of_nonneg_left hlength (by positivity)
      _ = 160 * (A : ℝ) * C * x * L ^ 2 / T := by
        simp [K]
        ring
  have hcoefficient : 0 ≤ 160 * (A : ℝ) * C * x := by positivity
  have hsourceNumerator :
      160 * (A : ℝ) * C * x * L ^ 2 ≤
        640 * (A : ℝ) * C * x * Q ^ 2 := by
    calc
      _ ≤ (160 * (A : ℝ) * C * x) * (4 * Q ^ 2) :=
        mul_le_mul_of_nonneg_left hLsq hcoefficient
      _ = 640 * (A : ℝ) * C * x * Q ^ 2 := by ring
  constructor
  · have hfinal := hselectedUpper.trans
      (div_le_div_of_nonneg_right hsourceNumerator hTpos.le)
    simpa [a, b, L, Q] using hfinal
  · have hfinal := hselectedLower.trans
      (div_le_div_of_nonneg_right hsourceNumerator hTpos.le)
    simpa [a, b, L, Q, sub_eq_add_neg] using hfinal

end

section
open Complex Set
open scoped Interval

theorem
    exists_nat_norm_dirichletExplicitFormulaNormalizedRightEdge_sub_mainZeroTerms_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∃ C : ℕ, 2 ≤ C ∧
        ∀ (q : ℕ) [NeZero q]
          (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
            ∀ T : ℝ, 2 ≤ T →
              ∃ U : ℝ, U ∈ Set.Icc T (T + 1) ∧
                (∀ rho : ℂ,
                  (rho ≠ 1 ∨ chi ≠ 1) →
                    DirichletCharacter.LFunction chi rho = 0 →
                      (1 / ((C : ℝ) *
                          Real.log ((q : ℝ) * (T + 2))) ≤
                        |U - rho.im|) ∧
                      (1 / ((C : ℝ) *
                          Real.log ((q : ℝ) * (T + 2))) ≤
                        |U + rho.im|)) ∧
                ∀ x : ℝ, T ≤ x →
                  ‖dirichletExplicitFormulaNormalizedRightEdge chi x U -
                      dirichletExplicitFormulaMainZeroTerms chi x T‖ ≤
                    1700 * (A : ℝ) * C *
                      dirichletExplicitFormulaErrorScale x q T := by
  obtain ⟨Aph, hAph, hprimitiveHorizontal⟩ :=
    exists_nat_norm_intervalIntegral_dirichletExplicitFormulaIntegrand_primitive_horizontal_le
  obtain ⟨Azh, hAzh, hzetaHorizontal⟩ :=
    exists_nat_norm_intervalIntegral_dirichletExplicitFormulaIntegrand_modOne_horizontal_le
  obtain ⟨Apl, hApl, hprimitiveLeft⟩ :=
    exists_nat_norm_intervalIntegral_dirichletExplicitFormulaIntegrand_primitive_leftEdge_le
  obtain ⟨Azl, hAzl, hzetaLeft⟩ :=
    exists_nat_norm_intervalIntegral_dirichletExplicitFormulaIntegrand_modOne_leftEdge_le
  obtain ⟨As, hAs, hshell⟩ :=
    exists_nat_norm_dirichletNontrivialZeroKernelSum_selected_sub_requested_le
  obtain ⟨C, hC, hselect⟩ :=
    exists_nat_guardedLFunctionZero_twoSided_clearance
  let A := Aph + Azh + Apl + Azl + As
  have hA : 37 ≤ A := by
    dsimp [A]
    omega
  have hAphA : Aph ≤ A := by dsimp [A]; omega
  have hAzhA : Azh ≤ A := by dsimp [A]; omega
  have hAplA : Apl ≤ A := by dsimp [A]; omega
  have hAzlA : Azl ≤ A := by dsimp [A]; omega
  have hAsA : As ≤ A := by dsimp [A]; omega
  refine ⟨A, hA, C, hC, ?_⟩
  intro q _ chi hchi T hT
  obtain ⟨U, hU, hclear⟩ := hselect q chi T hT
  refine ⟨U, hU, hclear, ?_⟩
  intro x hTx
  let E := dirichletExplicitFormulaErrorScale x q T
  have hx : 2 ≤ x := hT.trans hTx
  have hxone : 1 < x := one_lt_two.trans_le hx
  have hTpos : 0 < T := zero_lt_two.trans_le hT
  have hUpos : 0 < U := by linarith [hT, hU.1]
  have hCReal : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hCNonneg : (0 : ℝ) ≤ C := by linarith
  have hE : 0 ≤ E := by
    dsimp [E, dirichletExplicitFormulaErrorScale]
    positivity
  have hscaleWithC :
      ∀ (Ai : ℕ), Ai ≤ A → ∀ K : ℝ, 0 ≤ K →
        K * (Ai : ℝ) * C * E ≤ K * (A : ℝ) * C * E := by
    intro Ai hAi K hK
    apply mul_le_mul_of_nonneg_right _ hE
    apply mul_le_mul_of_nonneg_right _ hCNonneg
    apply mul_le_mul_of_nonneg_left _ hK
    exact_mod_cast hAi
  have hscaleWithoutC :
      ∀ (Ai : ℕ), Ai ≤ A → ∀ K : ℝ, 0 ≤ K →
        K * (Ai : ℝ) * E ≤ K * (A : ℝ) * E := by
    intro Ai hAi K hK
    apply mul_le_mul_of_nonneg_right _ hE
    apply mul_le_mul_of_nonneg_left _ hK
    exact_mod_cast hAi
  have hinside :
      ({pntCandidate |
        pntCandidate ∈ Complex.Rectangle
          ((((-1 / 2 : ℝ) : ℂ) - U * I))
          ((((1 + 1 / Real.log x : ℝ) : ℂ) + U * I)) ∧
         (((chi) = 1 ∧ pntCandidate = 1) ∨
           ((pntCandidate ≠ 1 ∨ (chi) ≠ 1) ∧
             DirichletCharacter.LFunction (chi) pntCandidate = 0))}) ⊆
        interior (Complex.Rectangle
          (((-1 / 2 : ℝ) : ℂ) - U * I)
          (((1 + 1 / Real.log x : ℝ) : ℂ) + U * I)) := by
    convert
      dirichletExplicitFormulaCandidateSingularities_subset_interior_of_clearance
        chi 0 C hxone hT hU hC hclear using 1 <;> norm_num
  have hcontour :=
    dirichletExplicitFormulaNormalizedRightEdge_eq_sum_add_remainder
      chi hxone hUpos hinside
  have hcandidates :=
    sum_shallowCandidateContribution_eq_mainZeroTerms_add_correction_of_isPrimitive
      chi hchi x U hxone
  have hcorrection :=
    norm_dirichletExplicitFormulaShallowMainTermCorrection_le_four_mul_errorScale
      chi hT hTx
  have hshellRaw := hshell q chi hchi x T U hT hTx hU
  have hedgeBounds :
      (‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
          dirichletExplicitFormulaIntegrand chi x
            ((sigma : ℂ) + U * I)‖ ≤
          640 * (A : ℝ) * C * E) ∧
      (‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
          dirichletExplicitFormulaIntegrand chi x
            ((sigma : ℂ) - U * I)‖ ≤
          640 * (A : ℝ) * C * E) ∧
      ‖∫ t in -U..U,
          dirichletExplicitFormulaIntegrand chi x
            (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤
        720 * (A : ℝ) * E := by
    by_cases hqOne : q = 1
    · subst q
      have hchiOne : chi = (1 : DirichletCharacter ℂ 1) :=
        Subsingleton.elim _ _
      subst chi
      have hclearOne : ∀ rho : ℂ,
          (rho ≠ 1 ∨ (1 : DirichletCharacter ℂ 1) ≠ 1) →
            DirichletCharacter.LFunction
                (1 : DirichletCharacter ℂ 1) rho = 0 →
              (1 / ((C : ℝ) * Real.log (T + 2)) ≤
                |U - rho.im|) ∧
              (1 / ((C : ℝ) * Real.log (T + 2)) ≤
                |U + rho.im|) := by
        simpa using hclear
      have hh := hzetaHorizontal C hC x T U hT hTx hU hclearOne
      have hl := hzetaLeft x T U hT hTx hU
      have hhUpper :
          ‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
              dirichletExplicitFormulaIntegrand
                (1 : DirichletCharacter ℂ 1) x
                ((sigma : ℂ) + U * I)‖ ≤
            640 * (Azh : ℝ) * C * E := by
        calc
          _ ≤ 640 * (Azh : ℝ) * C * x * Real.log x ^ 2 / T := hh.1
          _ = 640 * (Azh : ℝ) * C * E := by
            dsimp [E, dirichletExplicitFormulaErrorScale]
            ring_nf
      have hhLower :
          ‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
              dirichletExplicitFormulaIntegrand
                (1 : DirichletCharacter ℂ 1) x
                ((sigma : ℂ) - U * I)‖ ≤
            640 * (Azh : ℝ) * C * E := by
        calc
          _ ≤ 640 * (Azh : ℝ) * C * x * Real.log x ^ 2 / T := hh.2
          _ = 640 * (Azh : ℝ) * C * E := by
            dsimp [E, dirichletExplicitFormulaErrorScale]
            ring_nf
      have hlBound :
          ‖∫ t in -U..U,
              dirichletExplicitFormulaIntegrand
                (1 : DirichletCharacter ℂ 1) x
                (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤
            720 * (Azl : ℝ) * E := by
        calc
          _ ≤ 720 * (Azl : ℝ) * x * Real.log x ^ 2 / T := hl
          _ = 720 * (Azl : ℝ) * E := by
            dsimp [E, dirichletExplicitFormulaErrorScale]
            ring_nf
      exact ⟨hhUpper.trans (hscaleWithC Azh hAzhA 640 (by norm_num)),
        hhLower.trans (hscaleWithC Azh hAzhA 640 (by norm_num)),
        hlBound.trans (hscaleWithoutC Azl hAzlA 720 (by norm_num))⟩
    · have hq : 1 < q := by
        have hqpos := Nat.pos_of_ne_zero (NeZero.ne q)
        omega
      have hh :=
        hprimitiveHorizontal C hC q hq chi hchi x T U hT hTx hU hclear
      have hl := hprimitiveLeft q hq chi hchi x T U hT hTx hU
      have hlogEq :
          Real.log ((q : ℝ) * x) = Real.log (x * (q : ℝ)) := by
        rw [mul_comm]
      have hhUpper :
          ‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
              dirichletExplicitFormulaIntegrand chi x
                ((sigma : ℂ) + U * I)‖ ≤
            640 * (Aph : ℝ) * C * E := by
        calc
          _ ≤ 640 * (Aph : ℝ) * C * x *
              Real.log ((q : ℝ) * x) ^ 2 / T := hh.1
          _ = 640 * (Aph : ℝ) * C * E := by
            rw [hlogEq]
            dsimp [E, dirichletExplicitFormulaErrorScale]
            ring_nf
      have hhLower :
          ‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
              dirichletExplicitFormulaIntegrand chi x
                ((sigma : ℂ) - U * I)‖ ≤
            640 * (Aph : ℝ) * C * E := by
        calc
          _ ≤ 640 * (Aph : ℝ) * C * x *
              Real.log ((q : ℝ) * x) ^ 2 / T := hh.2
          _ = 640 * (Aph : ℝ) * C * E := by
            rw [hlogEq]
            dsimp [E, dirichletExplicitFormulaErrorScale]
            ring_nf
      have hlBound :
          ‖∫ t in -U..U,
              dirichletExplicitFormulaIntegrand chi x
                (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤
            720 * (Apl : ℝ) * E := by
        calc
          _ ≤ 720 * (Apl : ℝ) * x *
              Real.log ((q : ℝ) * x) ^ 2 / T := hl
          _ = 720 * (Apl : ℝ) * E := by
            rw [hlogEq]
            dsimp [E, dirichletExplicitFormulaErrorScale]
            ring_nf
      exact ⟨hhUpper.trans (hscaleWithC Aph hAphA 640 (by norm_num)),
        hhLower.trans (hscaleWithC Aph hAphA 640 (by norm_num)),
        hlBound.trans (hscaleWithoutC Apl hAplA 720 (by norm_num))⟩
  have hremainder :=
    norm_dirichletExplicitFormulaShallowContourRemainder_le
      chi hCReal hE hedgeBounds.2.1 hedgeBounds.1 hedgeBounds.2.2
  have hshellBound :
      ‖dirichletNontrivialZeroKernelSum chi x U -
          dirichletNontrivialZeroKernelSum chi x T‖ ≤
        32 * (A : ℝ) * E := by
    exact hshellRaw.trans (hscaleWithoutC As hAsA 32 (by norm_num))
  have hmainDifference :
      ‖dirichletExplicitFormulaMainZeroTerms chi x U -
          dirichletExplicitFormulaMainZeroTerms chi x T‖ =
        ‖dirichletNontrivialZeroKernelSum chi x U -
          dirichletNontrivialZeroKernelSum chi x T‖ := by
    have heq :
        dirichletExplicitFormulaMainZeroTerms chi x U -
            dirichletExplicitFormulaMainZeroTerms chi x T =
          -(dirichletNontrivialZeroKernelSum chi x U -
            dirichletNontrivialZeroKernelSum chi x T) := by
      simp only [dirichletExplicitFormulaMainZeroTerms]
      ring_nf
    rw [heq, norm_neg]
  have hdecomp :
      dirichletExplicitFormulaNormalizedRightEdge chi x U -
          dirichletExplicitFormulaMainZeroTerms chi x T =
        dirichletExplicitFormulaShallowContourRemainder chi x U +
          dirichletExplicitFormulaShallowMainTermCorrection chi x +
          (dirichletExplicitFormulaMainZeroTerms chi x U -
            dirichletExplicitFormulaMainZeroTerms chi x T) := by
    rw [hcontour, hcandidates]
    ring_nf
  rw [hdecomp]
  calc
    _ ≤ ‖dirichletExplicitFormulaShallowContourRemainder chi x U‖ +
          ‖dirichletExplicitFormulaShallowMainTermCorrection chi x‖ +
          ‖dirichletExplicitFormulaMainZeroTerms chi x U -
            dirichletExplicitFormulaMainZeroTerms chi x T‖ := norm_add₃_le
    _ ≤ 1640 * (A : ℝ) * C * E + 4 * E + 32 * (A : ℝ) * E := by
      rw [hmainDifference]
      gcongr
    _ ≤ 1700 * (A : ℝ) * C * E := by
      have hAReal : (37 : ℝ) ≤ A := by exact_mod_cast hA
      have hANonneg : (0 : ℝ) ≤ A := by linarith
      have hAE : 0 ≤ (A : ℝ) * E := mul_nonneg hANonneg hE
      nlinarith [mul_nonneg (sub_nonneg.mpr hCReal) hAE,
        mul_nonneg (sub_nonneg.mpr hAReal) hE]
    _ = 1700 * (A : ℝ) * C *
        dirichletExplicitFormulaErrorScale x q T := by rfl

end

section
open Complex
open scoped Interval

noncomputable def dirichletPerronKernel
    (y alpha U : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
    ∫ t in -U..U,
      (y : ℂ) ^ ((alpha : ℂ) + t * I) /
        ((alpha : ℂ) + t * I)

noncomputable def dirichletPerronNaturalWeight (x n : ℕ) : ℝ :=
  if n = 0 then 0
  else if n < x then 1
  else if n = x then 1 / 2
  else 0

@[simp]
theorem dirichletPerronNaturalWeight_zero (x : ℕ) :
    dirichletPerronNaturalWeight x 0 = 0 := by
  simp [dirichletPerronNaturalWeight]

@[simp]
theorem dirichletPerronNaturalWeight_of_pos_of_lt
    {x n : ℕ} (hn : 0 < n) (hnx : n < x) :
    dirichletPerronNaturalWeight x n = 1 := by
  simp [dirichletPerronNaturalWeight, hn.ne', hnx]

@[simp]
theorem dirichletPerronNaturalWeight_self {x : ℕ} (hx : 0 < x) :
    dirichletPerronNaturalWeight x x = 1 / 2 := by
  simp [dirichletPerronNaturalWeight, hx.ne']

@[simp]
theorem dirichletPerronNaturalWeight_of_lt
    {x n : ℕ} (hxn : x < n) :
    dirichletPerronNaturalWeight x n = 0 := by
  have hn : n ≠ 0 := (Nat.zero_lt_of_lt hxn).ne'
  simp [dirichletPerronNaturalWeight, hn,
    Nat.not_lt.mpr hxn.le, hxn.ne']

section DirichletPerronKernel

theorem integral_inv_perronLine
    {alpha U : ℝ} (halpha : 0 < alpha) :
    (∫ t in -U..U, (1 : ℂ) / ((alpha : ℂ) + t * I)) =
      ((2 * Real.arctan (U / alpha) : ℝ) : ℂ) := by
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [I_mul_integral_div_add_mul_I halpha.ne' 1]
  simp [neg_div, div_neg, Real.arctan_neg]
  ring

theorem arctan_le_self_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    Real.arctan z ≤ z := by
  have h := intervalIntegral.integral_mono_on hz
    (intervalIntegral.intervalIntegrable_inv_one_add_sq (a := 0) (b := z))
    (show IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 z by
      exact intervalIntegrable_const)
    (fun t _ => inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t]))
  simpa using h

end DirichletPerronKernel

theorem dirichletPerronKernel_one_eq_arctan
    {alpha U : ℝ} (halpha : 0 < alpha) :
    dirichletPerronKernel 1 alpha U =
      ((Real.arctan (U / alpha) / Real.pi : ℝ) : ℂ) := by
  rw [dirichletPerronKernel]
  have hfun :
      (∫ t in -U..U,
        ((1 : ℝ) : ℂ) ^ ((alpha : ℂ) + t * I) /
          ((alpha : ℂ) + t * I)) =
        ∫ t in -U..U, (1 : ℂ) / ((alpha : ℂ) + t * I) := by
    apply intervalIntegral.integral_congr
    intro t _
    simp
  rw [hfun, integral_inv_perronLine halpha]
  push_cast
  field_simp [Real.pi_ne_zero]

theorem norm_dirichletPerronKernel_one_sub_half_le
    {alpha U : ℝ} (halpha : 0 < alpha) (hU : 0 < U) :
    ‖dirichletPerronKernel 1 alpha U - (1 / 2 : ℂ)‖ ≤
      alpha / (Real.pi * U) := by
  rw [dirichletPerronKernel_one_eq_arctan halpha]
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hratio : 0 < U / alpha := div_pos hU halpha
  have hnonpos :
      Real.arctan (U / alpha) / Real.pi - 1 / 2 ≤ 0 := by
    rw [sub_nonpos, div_le_iff₀ Real.pi_pos]
    nlinarith [Real.arctan_lt_pi_div_two (U / alpha)]
  rw [abs_of_nonpos hnonpos]
  have hinv : (U / alpha)⁻¹ = alpha / U := by
    field_simp
  have hidentity :
      -(Real.arctan (U / alpha) / Real.pi - 1 / 2) =
        Real.arctan (alpha / U) / Real.pi := by
    rw [← hinv, Real.arctan_inv_of_pos hratio]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hidentity]
  calc
    Real.arctan (alpha / U) / Real.pi ≤
        (alpha / U) / Real.pi :=
      div_le_div_of_nonneg_right
        (arctan_le_self_of_nonneg (div_nonneg halpha.le hU.le))
        Real.pi_pos.le
    _ = alpha / (Real.pi * U) := by field_simp

end

section
open Set
open scoped Interval

section DirichletSineRemainder

noncomputable def laplaceSineIntegrand (u t : ℝ) : ℝ :=
  Real.exp (-u * t) * Real.sin u

noncomputable def dirichletSineRemainderIntegrand (X t : ℝ) : ℝ :=
  Real.exp (-X * t) * (Real.cos X + t * Real.sin X) / (1 + t ^ 2)

theorem abs_cos_add_mul_sin_le_sqrt (X t : ℝ) :
    |Real.cos X + t * Real.sin X| ≤ Real.sqrt (1 + t ^ 2) := by
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (t * Real.cos X - Real.sin X), Real.cos_sq_add_sin_sq X]

theorem norm_dirichletSineRemainderIntegrand_le_exp (X t : ℝ) :
    ‖dirichletSineRemainderIntegrand X t‖ ≤ Real.exp (-X * t) := by
  have hden : 0 < 1 + t ^ 2 := by positivity
  have hsqrt : Real.sqrt (1 + t ^ 2) ≤ 1 + t ^ 2 := by
    rw [Real.sqrt_le_left hden.le]
    nlinarith [sq_nonneg t]
  rw [dirichletSineRemainderIntegrand, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos hden]
  calc
    Real.exp (-X * t) * |Real.cos X + t * Real.sin X| / (1 + t ^ 2)
        ≤ Real.exp (-X * t) * Real.sqrt (1 + t ^ 2) / (1 + t ^ 2) := by
          gcongr
          exact abs_cos_add_mul_sin_le_sqrt X t
    _ ≤ Real.exp (-X * t) * (1 + t ^ 2) / (1 + t ^ 2) := by gcongr
    _ = Real.exp (-X * t) := by field_simp

theorem integrableOn_dirichletSineRemainderIntegrand_Ioi {X : ℝ} (hX : 0 < X) :
    IntegrableOn (dirichletSineRemainderIntegrand X) (Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (a := -X) (by linarith) 0).mono' ?_ ?_
  · unfold dirichletSineRemainderIntegrand
    exact ((by fun_prop : Continuous fun t : ℝ ↦
        Real.exp (-X * t) * (Real.cos X + t * Real.sin X)).div
      (by fun_prop : Continuous fun t : ℝ ↦ 1 + t ^ 2)
      (fun t ↦ by positivity)).aestronglyMeasurable
  filter_upwards with t
  exact norm_dirichletSineRemainderIntegrand_le_exp X t

theorem integral_laplaceSineIntegrand {u : ℝ} (hu : 0 < u) :
    ∫ t in Ioi 0, laplaceSineIntegrand u t = Real.sinc u := by
  unfold laplaceSineIntegrand
  rw [integral_mul_const, integral_exp_mul_Ioi (a := -u) (by linarith)]
  rw [Real.sinc_of_ne_zero hu.ne']
  simp
  field_simp

theorem integral_norm_laplaceSineIntegrand_le_one {u : ℝ} (hu : 0 < u) :
    ∫ t in Ioi 0, ‖laplaceSineIntegrand u t‖ ≤ 1 := by
  calc
    ∫ t in Ioi 0, ‖laplaceSineIntegrand u t‖ =
        (∫ t in Ioi 0, Real.exp (-u * t)) * |Real.sin u| := by
          unfold laplaceSineIntegrand
          simp_rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          rw [integral_mul_const]
    _ = |Real.sin u| / u := by
      rw [integral_exp_mul_Ioi (a := -u) (by linarith)]
      simp
      field_simp
    _ ≤ 1 := by
      rw [div_le_one hu]
      simpa [abs_of_pos hu] using (Real.abs_sin_le_abs : |Real.sin u| ≤ |u|)

theorem integrable_laplaceSineIntegrand_prod (X : ℝ) :
    Integrable (Function.uncurry laplaceSineIntegrand)
      ((volume.restrict (Ioc 0 X)).prod (volume.restrict (Ioi 0))) := by
  have hmeas : AEStronglyMeasurable (Function.uncurry laplaceSineIntegrand)
      ((volume.restrict (Ioc 0 X)).prod (volume.restrict (Ioi 0))) := by
    unfold laplaceSineIntegrand Function.uncurry
    fun_prop
  rw [integrable_prod_iff hmeas]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := hu.1
    simpa [laplaceSineIntegrand] using
      (integrableOn_exp_mul_Ioi (a := -u) (by linarith) 0).mul_const (Real.sin u)
  · refine (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mono'
      hmeas.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact integral_norm_laplaceSineIntegrand_le_one hu.1

theorem hasDerivAt_laplaceSineAntiderivative (t u : ℝ) :
    HasDerivAt
      (fun v : ℝ ↦
        -Real.exp (-v * t) * (Real.cos v + t * Real.sin v) / (1 + t ^ 2))
      (laplaceSineIntegrand u t) u := by
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  have hexp : HasDerivAt (fun v : ℝ ↦ Real.exp (-v * t))
      (-t * Real.exp (-u * t)) u := by
    simpa only [Pi.neg_apply, id_eq, mul_neg, neg_mul, one_mul, mul_one, mul_comm] using
      ((hasDerivAt_id u).neg.mul_const t).exp
  have htrig : HasDerivAt (fun v : ℝ ↦ Real.cos v + t * Real.sin v)
      (-Real.sin u + t * Real.cos u) u :=
    (Real.hasDerivAt_cos u).add ((Real.hasDerivAt_sin u).const_mul t)
  have hvalue :
      -((-t * Real.exp (-u * t)) * (Real.cos u + t * Real.sin u) +
          Real.exp (-u * t) * (-Real.sin u + t * Real.cos u)) / (1 + t ^ 2) =
        laplaceSineIntegrand u t := by
    unfold laplaceSineIntegrand
    field_simp [hden]
    ring_nf
  exact (by
    simpa only [Pi.mul_apply, Pi.neg_apply, Pi.div_apply, neg_mul] using
      ((hexp.mul htrig).neg.div_const (1 + t ^ 2)).congr_deriv hvalue)

theorem intervalIntegral_laplaceSineIntegrand (X t : ℝ) :
    ∫ u in (0 : ℝ)..X, laplaceSineIntegrand u t =
      (1 - Real.exp (-X * t) * (Real.cos X + t * Real.sin X)) / (1 + t ^ 2) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_laplaceSineAntiderivative t u)
    (Continuous.intervalIntegrable (by unfold laplaceSineIntegrand; fun_prop) 0 X)]
  simp only [Real.exp_zero, Real.cos_zero, Real.sin_zero, neg_zero, zero_mul]
  ring

theorem integral_sinc_eq_pi_div_two_sub_remainder {X : ℝ} (hX : 0 < X) :
    ∫ u in (0 : ℝ)..X, Real.sinc u =
      Real.pi / 2 - ∫ t in Ioi 0, dirichletSineRemainderIntegrand X t := by
  have hprod := integrable_laplaceSineIntegrand_prod X
  have hprod' : Integrable (Function.uncurry laplaceSineIntegrand)
      ((volume.restrict (uIoc 0 X)).prod (volume.restrict (Ioi 0))) := by
    simpa [uIoc_of_le hX.le] using hprod
  have hswap := MeasureTheory.intervalIntegral_integral_swap hprod'
  have hleft :
      (∫ u in (0 : ℝ)..X, ∫ t in Ioi 0, laplaceSineIntegrand u t) =
        ∫ u in (0 : ℝ)..X, Real.sinc u := by
    apply intervalIntegral.integral_congr_Ioo_of_le hX.le
    intro u hu
    exact integral_laplaceSineIntegrand hu.1
  have hright :
      (∫ t in Ioi 0, ∫ u in (0 : ℝ)..X, laplaceSineIntegrand u t) =
        Real.pi / 2 - ∫ t in Ioi 0, dirichletSineRemainderIntegrand X t := by
    simp_rw [intervalIntegral_laplaceSineIntegrand]
    have hbase : IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (Ioi 0) :=
      integrable_inv_one_add_sq.integrableOn
    have hrem := integrableOn_dirichletSineRemainderIntegrand_Ioi hX
    rw [show (fun t : ℝ ↦
          (1 - Real.exp (-X * t) * (Real.cos X + t * Real.sin X)) / (1 + t ^ 2)) =
        (fun t ↦ (1 + t ^ 2)⁻¹ - dirichletSineRemainderIntegrand X t) by
          funext t
          rw [dirichletSineRemainderIntegrand]
          ring]
    rw [integral_sub hbase hrem, integral_Ioi_inv_one_add_sq]
    simp
  rw [← hleft, hswap, hright]

end DirichletSineRemainder

theorem abs_integral_sinc_sub_pi_div_two_le_inv
    {X : ℝ} (hX : 0 < X) :
    |(∫ u in (0 : ℝ)..X, Real.sinc u) - Real.pi / 2| ≤ X ^ (-1 : ℤ) := by
  rw [integral_sinc_eq_pi_div_two_sub_remainder hX]
  have hrem := integrableOn_dirichletSineRemainderIntegrand_Ioi hX
  calc
    |(Real.pi / 2 - ∫ t in Ioi 0, dirichletSineRemainderIntegrand X t) - Real.pi / 2| =
        |∫ t in Ioi 0, dirichletSineRemainderIntegrand X t| := by ring_nf; simp
    _ ≤ ∫ t in Ioi 0, ‖dirichletSineRemainderIntegrand X t‖ :=
      by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm
            (dirichletSineRemainderIntegrand X) (μ := volume.restrict (Ioi 0)))
    _ ≤ ∫ t in Ioi 0, Real.exp (-X * t) := by
      exact integral_mono_ae hrem.norm
        (integrableOn_exp_mul_Ioi (a := -X) (by linarith) 0)
        (ae_of_all _ fun t ↦ norm_dirichletSineRemainderIntegrand_le_exp X t)
    _ = X ^ (-1 : ℤ) := by
      rw [integral_exp_mul_Ioi (a := -X) (by linarith)]
      simp [zpow_neg]

theorem abs_integral_sinc_sub_sign_pi_div_two_le_inv_abs
    {X : ℝ} (hX : X ≠ 0) :
    |(∫ u in (0 : ℝ)..X, Real.sinc u) -
      Real.sign X * (Real.pi / 2)| ≤ |X| ^ (-1 : ℤ) := by
  rcases lt_or_gt_of_ne hX with hXneg | hXpos
  · have h := abs_integral_sinc_sub_pi_div_two_le_inv
      (X := -X) (by linarith)
    have hneg : (∫ u in (0 : ℝ)..(-X), Real.sinc u) =
        -(∫ u in (0 : ℝ)..X, Real.sinc u) := by
      simpa only [Real.sinc_neg, neg_zero, neg_neg,
        intervalIntegral.integral_symm X 0] using
        (intervalIntegral.integral_comp_neg Real.sinc (a := 0) (b := -X))
    simp only [hneg, sub_eq_add_neg, ← neg_add, abs_neg] at h
    simpa [Real.sign_of_neg hXneg, abs_of_neg hXneg] using h
  · simpa [Real.sign_of_pos hXpos, abs_of_pos hXpos] using
      abs_integral_sinc_sub_pi_div_two_le_inv hXpos

end

section
open Complex Set
open scoped Interval

section DirichletPerronCentral
theorem dirichletExplicitFormulaKernel_imaginary
    {y t : ℝ} (hy : 0 < y) :
    dirichletExplicitFormulaKernel y ((t : ℂ) * I) =
      ∫ u in (0 : ℝ)..Real.log y,
        Complex.exp (((t : ℂ) * I) * (u : ℂ)) := by
  by_cases ht : t = 0
  · subst t
    simp [dirichletExplicitFormulaKernel_zero]
  · have htI : (t : ℂ) * I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) I_ne_zero
    rw [dirichletExplicitFormulaKernel_eq_cpow_sub_one_div hy htI,
      integral_exp_mul_complex htI]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
      ← Complex.ofReal_log hy.le]
    simp
    ring_nf

theorem integral_exp_imaginary_frequency
    (U u : ℝ) :
    (∫ t in -U..U,
      Complex.exp (((t : ℂ) * I) * (u : ℂ))) =
      ((2 * U * Real.sinc (U * u) : ℝ) : ℂ) := by
  by_cases hu : u = 0
  · subst u
    simp
    ring
  have hchange := intervalIntegral.integral_comp_mul_left
    (f := fun v : ℝ => Complex.exp ((v : ℂ) * I)) hu
    (a := -U) (b := U)
  have hpoint (t : ℝ) :
      Complex.exp (((t : ℂ) * I) * (u : ℂ)) =
        Complex.exp (((u * t : ℝ) : ℂ) * I) := by
    congr 1
    push_cast
    ring
  calc
    (∫ t in -U..U,
        Complex.exp (((t : ℂ) * I) * (u : ℂ))) =
        ∫ t in -U..U,
          Complex.exp (((u * t : ℝ) : ℂ) * I) := by
      apply intervalIntegral.integral_congr
      intro t _
      exact hpoint t
    _ = (u : ℂ)⁻¹ *
        ∫ v in u * (-U)..u * U,
          Complex.exp ((v : ℂ) * I) := by
      simpa [smul_eq_mul] using hchange
    _ = (u : ℂ)⁻¹ *
        ∫ v in -(U * u)..(U * u),
          Complex.exp ((v : ℂ) * I) := by
      congr 2 <;> ring
    _ = (u : ℂ)⁻¹ *
        ((2 * (U * u) * Real.sinc (U * u) : ℝ) : ℂ) := by
      rw [integral_exp_mul_I_eq_sinc]
      congr 1
      push_cast
      ring
    _ = ((2 * U * Real.sinc (U * u) : ℝ) : ℂ) := by
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hu]

theorem integral_dirichletExplicitFormulaKernel_imaginary
    {y U : ℝ} (hy : 0 < y) (hU : 0 < U) :
    (∫ t in -U..U,
      dirichletExplicitFormulaKernel y ((t : ℂ) * I)) =
      ((2 : ℝ) : ℂ) *
        (∫ u in (0 : ℝ)..(U * Real.log y), Real.sinc u) := by
  let L := Real.log y
  let F : ℝ → ℝ → ℂ := fun t u =>
    Complex.exp (((t : ℂ) * I) * (u : ℂ))
  have hcont : ContinuousOn F.uncurry
      (uIcc (-U) U ×ˢ uIcc 0 L) := by
    apply Continuous.continuousOn
    fun_prop
  have hIntegrable : IntegrableOn F.uncurry
      (uIoc (-U) U ×ˢ uIoc 0 L) :=
    (ContinuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc) hcont).mono_set
        (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap
    (F := F) hIntegrable
  calc
    (∫ t in -U..U,
        dirichletExplicitFormulaKernel y ((t : ℂ) * I)) =
        ∫ t in -U..U, ∫ u in (0 : ℝ)..L, F t u := by
      apply intervalIntegral.integral_congr
      intro t _
      simpa [F, L] using dirichletExplicitFormulaKernel_imaginary
        (y := y) (t := t) hy
    _ = ∫ u in (0 : ℝ)..L, ∫ t in -U..U, F t u := hswap
    _ = ∫ u in (0 : ℝ)..L,
        ((2 * U * Real.sinc (U * u) : ℝ) : ℂ) := by
      apply intervalIntegral.integral_congr
      intro u _
      exact integral_exp_imaginary_frequency U u
    _ = ((2 * U : ℝ) : ℂ) *
        (∫ u in (0 : ℝ)..L, (Real.sinc (U * u) : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro u _
      push_cast
      ring
    _ = ((2 * U : ℝ) : ℂ) *
        ((U : ℂ)⁻¹ *
          ∫ u in (0 : ℝ)..(U * L), (Real.sinc u : ℂ)) := by
      rw [intervalIntegral.integral_comp_mul_left
        (fun u : ℝ => (Real.sinc u : ℂ)) hU.ne']
      simp
    _ = ((2 : ℝ) : ℂ) *
        (∫ u in (0 : ℝ)..(U * Real.log y), Real.sinc u) := by
      rw [← intervalIntegral.integral_ofReal]
      dsimp [L]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hU.ne']

theorem norm_dirichletExplicitFormulaKernel_horizontal_le_five_div
    {y r t U : ℝ} (hy : 0 < y) (hyUpper : y ≤ 2)
    (hr : 0 ≤ r) (hrUpper : r ≤ 2) (hU : 0 < U)
    (hUt : U ≤ |t|) :
    ‖dirichletExplicitFormulaKernel y ((r : ℂ) + t * I)‖ ≤ 5 / U := by
  have hs : (r : ℂ) + t * I ≠ 0 := by
    intro hs
    have him := congrArg Complex.im hs
    simp at him
    subst t
    simp at hUt
    linarith
  have hden : U ≤ ‖(r : ℂ) + t * I‖ := by
    calc
      U ≤ |t| := hUt
      _ = |((r : ℂ) + t * I).im| := by simp
      _ ≤ ‖(r : ℂ) + t * I‖ := Complex.abs_im_le_norm _
  have hpow :
      ‖(y : ℂ) ^ ((r : ℂ) + t * I)‖ ≤ 4 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
      mul_zero, zero_mul, sub_zero, add_zero]
    calc
      y ^ r ≤ (2 : ℝ) ^ r := Real.rpow_le_rpow hy.le hyUpper hr
      _ ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hrUpper
      _ = 4 := by norm_num
  rw [dirichletExplicitFormulaKernel_eq_cpow_sub_one_div hy hs,
    norm_div]
  have hdenPos : 0 < ‖(r : ℂ) + t * I‖ := hU.trans_le hden
  calc
    ‖(y : ℂ) ^ ((r : ℂ) + t * I) - 1‖ /
        ‖(r : ℂ) + t * I‖ ≤
        (‖(y : ℂ) ^ ((r : ℂ) + t * I)‖ + 1) /
          ‖(r : ℂ) + t * I‖ := by
      gcongr
      simpa using norm_sub_le
        ((y : ℂ) ^ ((r : ℂ) + t * I)) 1
    _ ≤ 5 / ‖(r : ℂ) + t * I‖ := by
      apply div_le_div_of_nonneg_right ?_ hdenPos.le
      linarith
    _ ≤ 5 / U := div_le_div_of_nonneg_left (by norm_num) hU hden

theorem norm_regularized_vertical_difference_le
    {y alpha U : ℝ} (hyLower : 1 / 2 ≤ y) (hyUpper : y ≤ 2)
    (halpha : 0 < alpha) (halphaUpper : alpha ≤ 2)
    (hU : 0 < U) :
    ‖(∫ t in -U..U,
        dirichletExplicitFormulaKernel y ((alpha : ℂ) + t * I)) -
      ∫ t in -U..U,
        dirichletExplicitFormulaKernel y ((t : ℂ) * I)‖ ≤
      10 * alpha / U := by
  have hy : 0 < y := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hyLower
  let bottom : ℂ := ∫ r in (0 : ℝ)..alpha,
    dirichletExplicitFormulaKernel y ((r : ℂ) - U * I)
  let top : ℂ := ∫ r in (0 : ℝ)..alpha,
    dirichletExplicitFormulaKernel y ((r : ℂ) + U * I)
  let right : ℂ := ∫ t in -U..U,
    dirichletExplicitFormulaKernel y ((alpha : ℂ) + t * I)
  let left : ℂ := ∫ t in -U..U,
    dirichletExplicitFormulaKernel y ((t : ℂ) * I)
  have hboundary :=
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (dirichletExplicitFormulaKernel y)
      (Complex.mk 0 (-U)) (Complex.mk alpha U)
      (differentiable_dirichletExplicitFormulaKernel y).differentiableOn
  have hboundary' : bottom - top + I * right - I * left = 0 := by
    simpa [bottom, top, right, left, smul_eq_mul, mul_comm,
      sub_eq_add_neg] using hboundary
  have hsolve : I * (right - left) = top - bottom := by
    linear_combination hboundary'
  have hnorm : ‖right - left‖ ≤ ‖top‖ + ‖bottom‖ := by
    calc
      ‖right - left‖ = ‖I * (right - left)‖ := by simp
      _ = ‖top - bottom‖ := by rw [hsolve]
      _ ≤ ‖top‖ + ‖bottom‖ := norm_sub_le _ _
  have htop : ‖top‖ ≤ 5 * alpha / U := by
    dsimp [top]
    calc
      ‖∫ r in (0 : ℝ)..alpha,
          dirichletExplicitFormulaKernel y ((r : ℂ) + U * I)‖ ≤
          (5 / U) * |alpha - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (by
          intro r hr
          rw [uIoc_of_le halpha.le] at hr
          exact norm_dirichletExplicitFormulaKernel_horizontal_le_five_div
            hy hyUpper hr.1.le (hr.2.trans halphaUpper) hU (le_abs_self U))
      _ = 5 * alpha / U := by rw [sub_zero, abs_of_pos halpha]; ring
  have hbottom : ‖bottom‖ ≤ 5 * alpha / U := by
    dsimp [bottom]
    calc
      ‖∫ r in (0 : ℝ)..alpha,
          dirichletExplicitFormulaKernel y ((r : ℂ) - U * I)‖ ≤
          (5 / U) * |alpha - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (by
          intro r hr
          rw [uIoc_of_le halpha.le] at hr
          have hbound :=
            norm_dirichletExplicitFormulaKernel_horizontal_le_five_div
              (y := y) (r := r) (t := -U) hy hyUpper hr.1.le
                (hr.2.trans halphaUpper) hU
                  (by simpa only [abs_neg] using le_abs_self U)
          have heq : (r : ℂ) - U * I = (r : ℂ) + ((-U : ℝ) : ℂ) * I := by
            push_cast
            ring
          rw [heq]
          exact hbound)
      _ = 5 * alpha / U := by rw [sub_zero, abs_of_pos halpha]; ring
  change ‖right - left‖ ≤ 10 * alpha / U
  exact hnorm.trans <| calc
    ‖top‖ + ‖bottom‖ ≤
        5 * alpha / U + 5 * alpha / U := add_le_add htop hbottom
    _ = 10 * alpha / U := by ring

theorem dirichletPerronKernel_eq_regularized_add_endpoint
    {y alpha U : ℝ} (hy : 0 < y) (halpha : 0 < alpha) :
    dirichletPerronKernel y alpha U =
      (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
        (∫ t in -U..U,
          dirichletExplicitFormulaKernel y ((alpha : ℂ) + t * I)) +
      dirichletPerronKernel 1 alpha U := by
  let R : ℝ → ℂ := fun t =>
    dirichletExplicitFormulaKernel y ((alpha : ℂ) + t * I)
  let P : ℝ → ℂ := fun t => (1 : ℂ) / ((alpha : ℂ) + t * I)
  have hR : Continuous R :=
    (differentiable_dirichletExplicitFormulaKernel y).continuous.comp
      (by fun_prop)
  have hP : Continuous P := by
    apply continuous_const.div₀
    · fun_prop
    · intro t ht
      exact halpha.ne' (by simpa using congrArg Complex.re ht)
  rw [dirichletPerronKernel, dirichletPerronKernel]
  have hpoint (t : ℝ) :
      (y : ℂ) ^ ((alpha : ℂ) + t * I) /
          ((alpha : ℂ) + t * I) = R t + P t := by
    have hs : (alpha : ℂ) + t * I ≠ 0 := by
      intro hs
      exact halpha.ne' (by simpa using congrArg Complex.re hs)
    dsimp [R, P]
    rw [dirichletExplicitFormulaKernel_eq_cpow_sub_one_div hy hs]
    field_simp
    ring
  have hone (t : ℝ) :
      ((1 : ℝ) : ℂ) ^ ((alpha : ℂ) + t * I) /
          ((alpha : ℂ) + t * I) = P t := by simp [P]
  rw [intervalIntegral.integral_congr (fun t _ => hpoint t),
    intervalIntegral.integral_add
      (hR.intervalIntegrable _ _) (hP.intervalIntegrable _ _),
    intervalIntegral.integral_congr (fun t _ => hone t)]
  ring

end DirichletPerronCentral

theorem norm_dirichletPerronKernel_sub_half_add_sinc_le
    {y alpha U : ℝ}
    (hyLower : 1 / 2 ≤ y) (hyUpper : y ≤ 2)
    (halpha : 0 < alpha) (halphaUpper : alpha ≤ 2)
    (hU : 0 < U) :
    ‖dirichletPerronKernel y alpha U -
      (((1 / 2 +
        (∫ u in (0 : ℝ)..(U * Real.log y), Real.sinc u) /
          Real.pi : ℝ)) : ℂ)‖ ≤
      20 / (Real.pi * U) := by
  have hy : 0 < y := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hyLower
  let right : ℂ := ∫ t in -U..U,
    dirichletExplicitFormulaKernel y ((alpha : ℂ) + t * I)
  let left : ℂ := ∫ t in -U..U,
    dirichletExplicitFormulaKernel y ((t : ℂ) * I)
  let S : ℝ := ∫ u in (0 : ℝ)..(U * Real.log y), Real.sinc u
  let c : ℂ := (((2 * Real.pi : ℝ) : ℂ)⁻¹)
  have hdiff : ‖right - left‖ ≤ 10 * alpha / U :=
    norm_regularized_vertical_difference_le
      hyLower hyUpper halpha halphaUpper hU
  have hleft : left = ((2 : ℝ) : ℂ) * (S : ℂ) :=
    integral_dirichletExplicitFormulaKernel_imaginary hy hU
  have hsplit :
      dirichletPerronKernel y alpha U =
        c * right + dirichletPerronKernel 1 alpha U :=
    dirichletPerronKernel_eq_regularized_add_endpoint hy halpha
  have hc : ‖c‖ = 1 / (2 * Real.pi) := by
    dsimp [c]
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    norm_num
  have hsinc : c * left = ((S / Real.pi : ℝ) : ℂ) := by
    rw [hleft]
    dsimp [c]
    push_cast
    field_simp [Real.pi_ne_zero]
  have hendpoint := norm_dirichletPerronKernel_one_sub_half_le halpha hU
  rw [hsplit]
  have hrewrite :
      c * right + dirichletPerronKernel 1 alpha U -
          (((1 / 2 + S / Real.pi : ℝ)) : ℂ) =
        c * (right - left) +
          (dirichletPerronKernel 1 alpha U - (1 / 2 : ℂ)) := by
    rw [mul_sub, hsinc]
    push_cast
    ring
  change ‖c * right + dirichletPerronKernel 1 alpha U -
      (((1 / 2 + S / Real.pi : ℝ)) : ℂ)‖ ≤ _
  rw [hrewrite]
  calc
    ‖c * (right - left) +
        (dirichletPerronKernel 1 alpha U - (1 / 2 : ℂ))‖ ≤
        ‖c‖ * ‖right - left‖ +
          ‖dirichletPerronKernel 1 alpha U - (1 / 2 : ℂ)‖ := by
      simpa [norm_mul] using norm_add_le
        (c * (right - left))
        (dirichletPerronKernel 1 alpha U - (1 / 2 : ℂ))
    _ ≤ (1 / (2 * Real.pi)) * (10 * alpha / U) +
          alpha / (Real.pi * U) := add_le_add
      (mul_le_mul_of_nonneg_left hdiff (by positivity) |>.trans_eq (by rw [hc]))
      hendpoint
    _ ≤ 20 / (Real.pi * U) := by
      field_simp [Real.pi_ne_zero, hU.ne']
      nlinarith

end

section
open Complex
open scoped Interval

section DirichletPerronCentralNatural
theorem abs_half_add_sincIntegral_sub_step_le
    {A : ℝ} (hA : A ≠ 0) :
    |1 / 2 +
        (∫ u in (0 : ℝ)..A, Real.sinc u) / Real.pi -
          (if 0 < A then 1 else 0)| ≤
      min 1 (1 / |A|) := by
  let S : ℝ := ∫ u in (0 : ℝ)..A, Real.sinc u
  have hAabs : 0 < |A| := abs_pos.mpr hA
  by_cases hlarge : 1 ≤ |A|
  · rw [min_eq_right ((div_le_one hAabs).2 hlarge)]
    have htail :=
      abs_integral_sinc_sub_sign_pi_div_two_le_inv_abs hA
    by_cases hApos : 0 < A
    · rw [ite_eq_left hApos, Real.sign_of_pos hApos] at *
      have htailS : |S - Real.pi / 2| ≤ |A| ^ (-1 : ℤ) := by
        simpa [S] using htail
      calc
        |1 / 2 + S / Real.pi - 1| =
            |S - Real.pi / 2| / Real.pi := by
          rw [show 1 / 2 + S / Real.pi - 1 =
              (S - Real.pi / 2) / Real.pi by
            field_simp [Real.pi_ne_zero]
            ring,
            abs_div, abs_of_pos Real.pi_pos]
        _ ≤ (|A| ^ (-1 : ℤ)) / Real.pi :=
          div_le_div_of_nonneg_right htailS Real.pi_pos.le
        _ ≤ 1 / |A| := by
          rw [zpow_neg_one]
          have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
          have hinv : 0 ≤ |A|⁻¹ := inv_nonneg.mpr hAabs.le
          rw [one_div]
          exact (div_le_iff₀ Real.pi_pos).2
            (by simpa using mul_le_mul_of_nonneg_left hpi hinv)
    · have hAneg : A < 0 := lt_of_le_of_ne (le_of_not_gt hApos) hA
      rw [ite_eq_right hApos, Real.sign_of_neg hAneg] at *
      have htailS : |S + Real.pi / 2| ≤ |A| ^ (-1 : ℤ) := by
        simpa [S] using htail
      calc
        |1 / 2 + S / Real.pi - 0| =
            |S + Real.pi / 2| / Real.pi := by
          rw [show 1 / 2 + S / Real.pi - 0 =
              (S + Real.pi / 2) / Real.pi by
            field_simp [Real.pi_ne_zero]
            ring,
            abs_div, abs_of_pos Real.pi_pos]
        _ ≤ (|A| ^ (-1 : ℤ)) / Real.pi :=
          div_le_div_of_nonneg_right htailS Real.pi_pos.le
        _ ≤ 1 / |A| := by
          rw [zpow_neg_one]
          have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
          have hinv : 0 ≤ |A|⁻¹ := inv_nonneg.mpr hAabs.le
          rw [one_div]
          exact (div_le_iff₀ Real.pi_pos).2
            (by simpa using mul_le_mul_of_nonneg_left hpi hinv)
  · have hsmall : |A| ≤ 1 := le_of_not_ge hlarge
    rw [min_eq_left]
    · have hS : |S| ≤ |A| := by
        have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0 : ℝ)) (b := A) (C := (1 : ℝ)) (f := Real.sinc)
          (fun u _ => by
            simpa [Real.norm_eq_abs] using Real.abs_sinc_le_one u)
        simpa [S, Real.norm_eq_abs] using hbound
      have hInvPi : 1 / Real.pi ≤ 1 / 2 := by
        rw [div_le_iff₀ Real.pi_pos]
        linarith [Real.pi_gt_three]
      have hStep :
          |(1 / 2 : ℝ) - (if 0 < A then 1 else 0)| = 1 / 2 := by
        split_ifs <;> norm_num
      calc
        |1 / 2 + S / Real.pi - (if 0 < A then 1 else 0)| =
            |((1 / 2 : ℝ) - (if 0 < A then 1 else 0)) +
              S / Real.pi| := by congr 1; ring
        _ ≤ |(1 / 2 : ℝ) - (if 0 < A then 1 else 0)| +
            |S / Real.pi| := abs_add_le _ _
        _ = 1 / 2 + |S| / Real.pi := by
          rw [hStep, abs_div, abs_of_pos Real.pi_pos]
        _ ≤ 1 / 2 + 1 / Real.pi := by
          gcongr
          exact hS.trans hsmall
        _ ≤ 1 := by linarith
    · exact (one_le_div hAabs).2 hsmall

theorem one_div_abs_log_div_le
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hyUpper : y < 2 * x) (hne : x ≠ y) :
    1 / |Real.log (x / y)| ≤ 2 * x / |x - y| := by
  by_cases hxy : x < y
  · have hratio : 0 < y / x := div_pos hy hx
    have hratioInv : (y / x)⁻¹ = x / y := by field_simp
    have hlower := Real.one_sub_inv_le_log_of_pos hratio
    rw [hratioInv] at hlower
    have hrewrite : 1 - x / y = (y - x) / y := by field_simp
    rw [hrewrite] at hlower
    have hlogInv : Real.log (y / x) = -Real.log (x / y) := by
      rw [show y / x = (x / y)⁻¹ by field_simp, Real.log_inv]
    rw [hlogInv] at hlower
    have hlogNeg : Real.log (x / y) < 0 :=
      Real.log_neg (div_pos hx hy) ((div_lt_one hy).2 hxy)
    have hdiff : 0 < y - x := sub_pos.mpr hxy
    rw [abs_of_neg hlogNeg, abs_of_neg (sub_neg.mpr hxy)]
    have hrecip :
        1 / (-Real.log (x / y)) ≤ y / (y - x) := by
      have hbase : 0 < (y - x) / y := div_pos hdiff hy
      calc
        1 / (-Real.log (x / y)) ≤ 1 / ((y - x) / y) :=
          one_div_le_one_div_of_le hbase hlower
        _ = y / (y - x) := by field_simp
    calc
      1 / -Real.log (x / y) ≤ y / (y - x) := hrecip
      _ ≤ 2 * x / (y - x) :=
        div_le_div_of_nonneg_right hyUpper.le hdiff.le
      _ = 2 * x / -(x - y) := by congr 1; ring
  · have hyx : y < x := lt_of_le_of_ne (le_of_not_gt hxy) hne.symm
    have hratio : 0 < x / y := div_pos hx hy
    have hlower := Real.one_sub_inv_le_log_of_pos hratio
    have hrewrite : 1 - (x / y)⁻¹ = (x - y) / x := by field_simp
    rw [hrewrite] at hlower
    have hlogPos : 0 < Real.log (x / y) :=
      Real.log_pos ((one_lt_div hy).2 hyx)
    have hdiff : 0 < x - y := sub_pos.mpr hyx
    rw [abs_of_pos hlogPos, abs_of_pos hdiff]
    calc
      1 / Real.log (x / y) ≤ 1 / ((x - y) / x) :=
        one_div_le_one_div_of_le (div_pos hdiff hx) hlower
      _ = x / (x - y) := by field_simp
      _ ≤ 2 * x / (x - y) := by
        exact div_le_div_of_nonneg_right (by linarith) hdiff.le

theorem min_log_error_le_distance_error
    {x y U : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hyUpper : y < 2 * x) (hne : x ≠ y) (hU : 0 < U) :
    min 1 (1 / (U * |Real.log (x / y)|)) ≤
      min 1 (2 * x / (U * |x - y|)) := by
  apply min_le_min_left
  have hbase := one_div_abs_log_div_le hx hy hyUpper hne
  have hlog : Real.log (x / y) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (div_pos hx hy) (by
      intro hratio
      apply hne
      exact (div_eq_one_iff_eq hy.ne').mp hratio)
  have hdiff : x - y ≠ 0 := sub_ne_zero.mpr hne
  calc
    1 / (U * |Real.log (x / y)|) =
        (1 / |Real.log (x / y)|) / U := by
      field_simp [hU.ne', hlog]
    _ ≤ (2 * x / |x - y|) / U :=
      div_le_div_of_nonneg_right hbase hU.le
    _ = 2 * x / (U * |x - y|) := by
      field_simp [hU.ne', hdiff]

end DirichletPerronCentralNatural

theorem norm_dirichletPerronKernel_sub_naturalWeight_central_le
    {x n : ℕ} {alpha U : ℝ}
    (hx : 0 < x) (hn : 0 < n)
    (hLower : (x : ℝ) / 2 < (n : ℝ))
    (hUpper : (n : ℝ) < 2 * x) (hne : n ≠ x)
    (halpha : 0 < alpha) (halphaUpper : alpha ≤ 2)
    (hU : 0 < U) :
    ‖dirichletPerronKernel ((x : ℝ) / n) alpha U -
      (dirichletPerronNaturalWeight x n : ℂ)‖ ≤
      min 1 (2 * (x : ℝ) /
        (U * |(x : ℝ) - n|)) + 20 / (Real.pi * U) := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let y : ℝ := (x : ℝ) / n
  have hy : 0 < y := div_pos hxR hnR
  have hyLower : (1 / 2 : ℝ) ≤ y := by
    dsimp [y]
    rw [le_div_iff₀ hnR]
    nlinarith
  have hyUpper : y ≤ 2 := by
    dsimp [y]
    rw [div_le_iff₀ hnR]
    nlinarith
  have hxy : (x : ℝ) ≠ (n : ℝ) := by exact_mod_cast hne.symm
  have hyOne : y ≠ 1 := by
    intro hyOne
    apply hxy
    exact (div_eq_one_iff_eq hnR.ne').mp hyOne
  have hlog : Real.log y ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one hy hyOne
  have hA : U * Real.log y ≠ 0 := mul_ne_zero hU.ne' hlog
  let S : ℝ := ∫ u in (0 : ℝ)..(U * Real.log y), Real.sinc u
  let approx : ℂ := ((1 / 2 + S / Real.pi : ℝ) : ℂ)
  have hcentral :
      ‖dirichletPerronKernel y alpha U - approx‖ ≤
        20 / (Real.pi * U) :=
    norm_dirichletPerronKernel_sub_half_add_sinc_le
      hyLower hyUpper halpha halphaUpper hU
  have hstepRaw := abs_half_add_sincIntegral_sub_step_le hA
  change |1 / 2 + S / Real.pi -
      (if 0 < U * Real.log y then 1 else 0)| ≤
    min 1 (1 / |U * Real.log y|) at hstepRaw
  have hweight :
      (if 0 < U * Real.log y then (1 : ℝ) else 0) =
        dirichletPerronNaturalWeight x n := by
    rcases lt_or_gt_of_ne hne with hnx | hxn
    · have hyOneLt : 1 < y := by
        dsimp [y]
        rw [lt_div_iff₀ hnR]
        have hnxR : (n : ℝ) < x := by exact_mod_cast hnx
        simpa using hnxR
      have hApos : 0 < U * Real.log y :=
        mul_pos hU (Real.log_pos hyOneLt)
      rw [ite_eq_left hApos,
        dirichletPerronNaturalWeight_of_pos_of_lt hn hnx]
    · have hyLtOne : y < 1 := by
        dsimp [y]
        exact (div_lt_one hnR).2 (by exact_mod_cast hxn)
      have hAneg : U * Real.log y < 0 :=
        mul_neg_of_pos_of_neg hU (Real.log_neg hy hyLtOne)
      rw [ite_eq_right hAneg.not_gt,
        dirichletPerronNaturalWeight_of_lt hxn]
  have hstep :
      ‖approx - (dirichletPerronNaturalWeight x n : ℂ)‖ ≤
        min 1 (1 / (U * |Real.log y|)) := by
    rw [hweight, abs_mul, abs_of_pos hU] at hstepRaw
    dsimp [approx]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hstepRaw
  have hdistance :
      min 1 (1 / (U * |Real.log y|)) ≤
        min 1 (2 * (x : ℝ) / (U * |(x : ℝ) - n|)) := by
    dsimp [y]
    exact min_log_error_le_distance_error hxR hnR hUpper hxy hU
  change ‖dirichletPerronKernel y alpha U -
    (dirichletPerronNaturalWeight x n : ℂ)‖ ≤ _
  calc
    ‖dirichletPerronKernel y alpha U -
        (dirichletPerronNaturalWeight x n : ℂ)‖ =
        ‖(dirichletPerronKernel y alpha U - approx) +
          (approx - (dirichletPerronNaturalWeight x n : ℂ))‖ := by
      congr 1
      ring
    _ ≤ ‖dirichletPerronKernel y alpha U - approx‖ +
        ‖approx - (dirichletPerronNaturalWeight x n : ℂ)‖ :=
      norm_add_le _ _
    _ ≤ 20 / (Real.pi * U) +
        min 1 (1 / (U * |Real.log y|)) := add_le_add hcentral hstep
    _ ≤ 20 / (Real.pi * U) +
        min 1 (2 * (x : ℝ) / (U * |(x : ℝ) - n|)) :=
      (add_le_add_right) hdistance _
    _ = min 1 (2 * (x : ℝ) / (U * |(x : ℝ) - n|)) +
        20 / (Real.pi * U) := add_comm _ _

end

section
open Complex Set
open scoped Interval

section DirichletPerronLowBase

noncomputable def dirichletPerronQuotient
    (y : ℝ) (s : ℂ) : ℂ :=
  (y : ℂ) ^ s / s

theorem differentiableOn_dirichletPerronQuotient_positiveRectangle
    {y alpha R U : ℝ} (hy : 0 < y) (halpha : 0 < alpha)
    (halphaR : alpha ≤ R) :
    DifferentiableOn ℂ (dirichletPerronQuotient y)
      ([[alpha, R]] ×ℂ [[-U, U]]) := by
  apply DifferentiableOn.fun_div
  · exact (differentiable_id.const_cpow
      (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).differentiableOn
  · exact differentiableOn_id
  · intro s hs
    rw [Complex.mem_reProdIm, uIcc_of_le halphaR] at hs
    intro hsZero
    have hre := congrArg Complex.re hsZero
    simp at hre
    linarith [hs.1.1]

theorem norm_dirichletPerronQuotient_horizontal_le
    {y alpha R U t : ℝ} (hy : 0 < y) (hyOne : y < 1)
    (halphaR : alpha ≤ R) (hU : 0 < U) (hUt : U ≤ |t|) :
    ‖∫ r in alpha..R,
      dirichletPerronQuotient y ((r : ℂ) + t * I)‖ ≤
      y ^ alpha / (U * (-Real.log y)) := by
  have hlog : Real.log y < 0 := Real.log_neg hy hyOne
  let g : ℝ → ℝ := fun r => y ^ r / U
  have hg : Continuous g :=
    (Real.continuous_const_rpow hy.ne').div_const U
  have hpoint (r : ℝ) :
      ‖dirichletPerronQuotient y ((r : ℂ) + t * I)‖ ≤ g r := by
    rw [dirichletPerronQuotient, norm_div,
      Complex.norm_cpow_eq_rpow_re_of_pos hy]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
      mul_zero, zero_mul, sub_zero, add_zero]
    have hden : U ≤ ‖(r : ℂ) + t * I‖ := by
      calc
        U ≤ |t| := hUt
        _ = |((r : ℂ) + t * I).im| := by simp
        _ ≤ ‖(r : ℂ) + t * I‖ := Complex.abs_im_le_norm _
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le r) hU hden
  have hderiv (r : ℝ) :
      HasDerivAt (fun u : ℝ => y ^ u / (U * Real.log y)) (g r) r := by
    have hraw := (Real.hasStrictDerivAt_const_rpow hy r).hasDerivAt
      |>.div_const (U * Real.log y)
    have hcoeff :
        y ^ r * Real.log y / (U * Real.log y) = y ^ r / U := by
      field_simp [hU.ne', hlog.ne]
    simpa [g, hcoeff] using hraw
  have hgInt : IntervalIntegrable g volume alpha R :=
    hg.intervalIntegrable _ _
  calc
    ‖∫ r in alpha..R,
        dirichletPerronQuotient y ((r : ℂ) + t * I)‖ ≤
        ∫ r in alpha..R, g r :=
      intervalIntegral.norm_integral_le_of_norm_le halphaR
        (Eventually.of_forall fun r _ => hpoint r) hgInt
    _ = y ^ R / (U * Real.log y) -
        y ^ alpha / (U * Real.log y) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ => hderiv r) hgInt
    _ = (y ^ alpha - y ^ R) / (U * (-Real.log y)) := by ring
    _ ≤ y ^ alpha / (U * (-Real.log y)) := by
      have hden : 0 < U * (-Real.log y) := mul_pos hU (neg_pos.mpr hlog)
      exact div_le_div_of_nonneg_right
        (by linarith [Real.rpow_nonneg hy.le R]) hden.le

theorem norm_dirichletPerronQuotient_farVertical_le
    {y alpha R U : ℝ} (hy : 0 < y) (halpha : 0 < alpha)
    (halphaR : alpha ≤ R) :
    ‖∫ t in -U..U,
      dirichletPerronQuotient y ((R : ℂ) + t * I)‖ ≤
      (y ^ R / alpha) * (2 * |U|) := by
  change ‖∫ t in -U..U,
      (y : ℂ) ^ ((R : ℂ) + t * I) / ((R : ℂ) + t * I)‖ ≤
    (y ^ R / alpha) * (2 * |U|)
  calc
    ‖∫ t in -U..U,
        (y : ℂ) ^ ((R : ℂ) + t * I) / ((R : ℂ) + t * I)‖ ≤
        (y ^ R / alpha) * |U - (-U)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (a := -U) (b := U) (C := y ^ R / alpha) (by
        intro t _
        change ‖(y : ℂ) ^ ((R : ℂ) + t * I) /
          ((R : ℂ) + t * I)‖ ≤ y ^ R / alpha
        rw [norm_div,
          Complex.norm_cpow_eq_rpow_re_of_pos hy]
        simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
          mul_zero, zero_mul, sub_zero, add_zero]
        have hden : alpha ≤ ‖(R : ℂ) + t * I‖ := by
          calc
            alpha ≤ R := halphaR
            _ = |((R : ℂ) + t * I).re| := by
              simp [abs_of_nonneg (halpha.le.trans halphaR)]
            _ ≤ ‖(R : ℂ) + t * I‖ := Complex.abs_re_le_norm _
        exact div_le_div_of_nonneg_left
          (Real.rpow_nonneg hy.le R) halpha hden)
    _ = (y ^ R / alpha) * (2 * |U|) := by
      rw [show |U - (-U)| = 2 * |U| by
        rw [show U - (-U) = 2 * U by ring, abs_mul]
        norm_num]

theorem norm_dirichletPerronQuotient_vertical_le
    {y alpha U : ℝ} (hy : 0 < y) (hyOne : y < 1)
    (halpha : 0 < alpha) (hU : 0 < U) :
    ‖∫ t in -U..U,
      dirichletPerronQuotient y ((alpha : ℂ) + t * I)‖ ≤
      2 * (y ^ alpha / (U * (-Real.log y))) := by
  let H : ℝ := y ^ alpha / (U * (-Real.log y))
  have hfinite (R : ℝ) (halphaR : alpha ≤ R) :
      ‖∫ t in -U..U,
        dirichletPerronQuotient y ((alpha : ℂ) + t * I)‖ ≤
        2 * H + (y ^ R / alpha) * (2 * U) := by
    let bottom : ℂ := ∫ r in alpha..R,
      dirichletPerronQuotient y ((r : ℂ) - U * I)
    let top : ℂ := ∫ r in alpha..R,
      dirichletPerronQuotient y ((r : ℂ) + U * I)
    let right : ℂ := ∫ t in -U..U,
      dirichletPerronQuotient y ((R : ℂ) + t * I)
    let left : ℂ := ∫ t in -U..U,
      dirichletPerronQuotient y ((alpha : ℂ) + t * I)
    have hboundary :=
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        (dirichletPerronQuotient y)
        (Complex.mk alpha (-U)) (Complex.mk R U)
        (differentiableOn_dirichletPerronQuotient_positiveRectangle
          hy halpha halphaR)
    have hboundary' : bottom - top + I * right - I * left = 0 := by
      simpa [bottom, top, right, left, smul_eq_mul, mul_comm,
        sub_eq_add_neg] using hboundary
    have hsolve : I * left = bottom - top + I * right := by
      linear_combination -hboundary'
    have hnorm : ‖left‖ ≤ ‖bottom‖ + ‖top‖ + ‖right‖ := by
      calc
        ‖left‖ = ‖I * left‖ := by simp
        _ = ‖bottom - top + I * right‖ := by rw [hsolve]
        _ ≤ ‖bottom - top‖ + ‖I * right‖ := norm_add_le _ _
        _ ≤ (‖bottom‖ + ‖top‖) + ‖right‖ := by
          gcongr
          · exact norm_sub_le _ _
          · simp
    have hbottom : ‖bottom‖ ≤ H := by
      dsimp [bottom, H]
      have hbound := norm_dirichletPerronQuotient_horizontal_le
        (y := y) (alpha := alpha) (R := R) (U := U) (t := -U)
        hy hyOne halphaR hU (by simp [abs_of_pos hU])
      convert hbound using 1
      · apply congrArg norm
        apply intervalIntegral.integral_congr
        intro r _
        apply congrArg (dirichletPerronQuotient y)
        push_cast
        ring
    have htop : ‖top‖ ≤ H :=
      norm_dirichletPerronQuotient_horizontal_le
        hy hyOne halphaR hU (le_abs_self U)
    have hright : ‖right‖ ≤ (y ^ R / alpha) * (2 * U) := by
      simpa [abs_of_pos hU] using
        norm_dirichletPerronQuotient_farVertical_le
          (U := U) hy halpha halphaR
    change ‖left‖ ≤ 2 * H + (y ^ R / alpha) * (2 * U)
    exact hnorm.trans <| calc
      ‖bottom‖ + ‖top‖ + ‖right‖ ≤
          H + H + (y ^ R / alpha) * (2 * U) :=
        (add_le_add) (add_le_add hbottom htop) hright
      _ = 2 * H + (y ^ R / alpha) * (2 * U) := by ring
  have hyLimit : Tendsto (fun R : ℝ => y ^ R) atTop (nhds 0) :=
    tendsto_rpow_atTop_of_base_lt_one y (by linarith) hyOne
  have hlimit : Tendsto
      (fun R : ℝ => 2 * H + (y ^ R / alpha) * (2 * U))
      atTop (nhds (2 * H)) := by
    simpa using tendsto_const_nhds.add
      ((hyLimit.div_const alpha).mul_const (2 * U))
  exact ge_of_tendsto hlimit <|
    (eventually_ge_atTop alpha).mono fun R hR => hfinite R hR

theorem one_lt_pi_mul_log_two :
    (1 : ℝ) < Real.pi * Real.log 2 := by
  have hmul :
      (3 : ℝ) * 0.6931471803 < Real.pi * Real.log 2 :=
    mul_lt_mul Real.pi_gt_three Real.log_two_gt_d9.le
      (by norm_num) Real.pi_pos.le
  exact (by norm_num : (1 : ℝ) < 3 * 0.6931471803).trans hmul

end DirichletPerronLowBase

theorem norm_dirichletPerronKernel_lowBase_le
    {y alpha U : ℝ} (hy : 0 < y) (hyUpper : y ≤ 1 / 2)
    (halpha : 0 < alpha) (hU : 0 < U) :
    ‖dirichletPerronKernel y alpha U‖ ≤ y ^ alpha / U := by
  have hyOne : y < 1 := hyUpper.trans_lt (by norm_num)
  have hlog : Real.log y < 0 := Real.log_neg hy hyOne
  have hraw := norm_dirichletPerronQuotient_vertical_le
    hy hyOne halpha hU
  rw [dirichletPerronKernel, norm_mul]
  change ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹)‖ *
      ‖∫ t in -U..U,
        dirichletPerronQuotient y ((alpha : ℂ) + t * I)‖ ≤
    y ^ alpha / U
  rw [norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
  have hsharp :
      (1 / (2 * Real.pi)) *
        ‖∫ t in -U..U,
          dirichletPerronQuotient y ((alpha : ℂ) + t * I)‖ ≤
        y ^ alpha / (Real.pi * U * (-Real.log y)) := by
    calc
      (1 / (2 * Real.pi)) *
          ‖∫ t in -U..U,
            dirichletPerronQuotient y ((alpha : ℂ) + t * I)‖ ≤
          (1 / (2 * Real.pi)) *
            (2 * (y ^ alpha / (U * (-Real.log y)))) :=
        mul_le_mul_of_nonneg_left hraw (by positivity)
      _ = y ^ alpha / (Real.pi * U * (-Real.log y)) := by
        field_simp [Real.pi_ne_zero, hU.ne', hlog.ne]
  have hfactor : (2 * Real.pi)⁻¹ = 1 / (2 * Real.pi) := by
    simp [div_eq_mul_inv]
  rw [hfactor]
  apply hsharp.trans
  have hlogHalf : Real.log y ≤ -Real.log 2 := by
    calc
      Real.log y ≤ Real.log (1 / 2 : ℝ) :=
        Real.log_le_log hy hyUpper
      _ = -Real.log 2 := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
          Real.log_inv]
  have hden : U ≤ Real.pi * U * (-Real.log y) := by
    calc
      U = U * 1 := by ring
      _ ≤ U * (Real.pi * Real.log 2) :=
        mul_le_mul_of_nonneg_left one_lt_pi_mul_log_two.le hU.le
      _ ≤ U * (Real.pi * (-Real.log y)) := by
        gcongr
        linarith
      _ = Real.pi * U * (-Real.log y) := by ring
  exact div_le_div_of_nonneg_left
    (Real.rpow_nonneg hy.le alpha) hU hden

section DirichletPerronHighBase

noncomputable def dirichletPerronHighQuotient
    (y : ℝ) (s : ℂ) : ℂ :=
  (y : ℂ) ^ s / s

theorem dirichletPerronHighQuotient_eq_kernel_add_inv
    {y : ℝ} (hy : 0 < y) {s : ℂ} (hs : s ≠ 0) :
    dirichletPerronHighQuotient y s =
      dirichletExplicitFormulaKernel y s + 1 / s := by
  rw [dirichletPerronHighQuotient,
    dirichletExplicitFormulaKernel_eq_cpow_sub_one_div hy hs]
  field_simp
  ring

theorem integral_dirichletPerronHighQuotient_eq_kernel_add_inv
    {y a b : ℝ} (hy : 0 < y) (g : ℝ → ℂ)
    (hg : Continuous g) (hgZero : ∀ t, g t ≠ 0) :
    (∫ t in a..b, dirichletPerronHighQuotient y (g t)) =
      (∫ t in a..b, dirichletExplicitFormulaKernel y (g t)) +
        ∫ t in a..b, 1 / g t := by
  have hkernel : Continuous fun t : ℝ =>
      dirichletExplicitFormulaKernel y (g t) :=
    (differentiable_dirichletExplicitFormulaKernel y).continuous.comp hg
  have hinv : Continuous fun t : ℝ => (1 : ℂ) / g t := by
    apply continuous_const.div₀ hg
    intro t ht
    exact (hgZero t ht).elim
  rw [intervalIntegral.integral_congr (fun t _ =>
      dirichletPerronHighQuotient_eq_kernel_add_inv hy (hgZero t)),
    intervalIntegral.integral_add
      (hkernel.intervalIntegrable _ _) (hinv.intervalIntegrable _ _)]

theorem norm_dirichletPerronHighQuotient_horizontal_le
    {y alpha R U t : ℝ} (hy : 0 < y) (hyOne : 1 < y)
    (horder : -R ≤ alpha) (hU : 0 < U) (hUt : U ≤ |t|) :
    ‖∫ r in -R..alpha,
      dirichletPerronHighQuotient y ((r : ℂ) + t * I)‖ ≤
      y ^ alpha / (U * Real.log y) := by
  have hlog : 0 < Real.log y := Real.log_pos hyOne
  let g : ℝ → ℝ := fun r => y ^ r / U
  have hg : Continuous g :=
    (Real.continuous_const_rpow hy.ne').div_const U
  have hpoint (r : ℝ) :
      ‖dirichletPerronHighQuotient y ((r : ℂ) + t * I)‖ ≤ g r := by
    rw [dirichletPerronHighQuotient, norm_div,
      Complex.norm_cpow_eq_rpow_re_of_pos hy]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
      mul_zero, zero_mul, sub_zero, add_zero]
    have hden : U ≤ ‖(r : ℂ) + t * I‖ := by
      calc
        U ≤ |t| := hUt
        _ = |((r : ℂ) + t * I).im| := by simp
        _ ≤ ‖(r : ℂ) + t * I‖ := Complex.abs_im_le_norm _
    exact div_le_div_of_nonneg_left
      (Real.rpow_nonneg hy.le r) hU hden
  have hderiv (r : ℝ) :
      HasDerivAt (fun u : ℝ => y ^ u / (U * Real.log y)) (g r) r := by
    have hraw := (Real.hasStrictDerivAt_const_rpow hy r).hasDerivAt
      |>.div_const (U * Real.log y)
    have hcoeff :
        y ^ r * Real.log y / (U * Real.log y) = y ^ r / U := by
      field_simp [hU.ne', hlog.ne']
    simpa [g, hcoeff] using hraw
  have hgInt : IntervalIntegrable g volume (-R) alpha :=
    hg.intervalIntegrable _ _
  calc
    ‖∫ r in -R..alpha,
        dirichletPerronHighQuotient y ((r : ℂ) + t * I)‖ ≤
        ∫ r in -R..alpha, g r :=
      intervalIntegral.norm_integral_le_of_norm_le horder
        (Eventually.of_forall fun r _ => hpoint r) hgInt
    _ = y ^ alpha / (U * Real.log y) -
        y ^ (-R) / (U * Real.log y) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ => hderiv r) hgInt
    _ ≤ y ^ alpha / (U * Real.log y) := by
      have hden : 0 < U * Real.log y := mul_pos hU hlog
      exact sub_le_self _ (div_nonneg
        (Real.rpow_nonneg hy.le (-R)) hden.le)

theorem norm_dirichletPerronHighQuotient_farVertical_le
    {y alpha R U : ℝ} (hy : 0 < y) (halpha : 0 < alpha)
    (halphaR : alpha ≤ R) :
    ‖∫ t in -U..U,
      dirichletPerronHighQuotient y (((-R : ℝ) : ℂ) + t * I)‖ ≤
      (y ^ (-R) / alpha) * (2 * |U|) := by
  change ‖∫ t in -U..U,
      (y : ℂ) ^ (((-R : ℝ) : ℂ) + t * I) /
        (((-R : ℝ) : ℂ) + t * I)‖ ≤
    (y ^ (-R) / alpha) * (2 * |U|)
  calc
    ‖∫ t in -U..U,
        (y : ℂ) ^ (((-R : ℝ) : ℂ) + t * I) /
          (((-R : ℝ) : ℂ) + t * I)‖ ≤
        (y ^ (-R) / alpha) * |U - (-U)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (a := -U) (b := U) (C := y ^ (-R) / alpha) (by
        intro t _
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy]
        simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
          mul_zero, zero_mul, sub_zero, add_zero]
        have hden : alpha ≤ ‖(((-R : ℝ) : ℂ) + t * I)‖ := by
          calc
            alpha ≤ R := halphaR
            _ = |(((-R : ℝ) : ℂ) + t * I).re| := by
              simp [abs_of_nonneg (halpha.le.trans halphaR)]
            _ ≤ ‖(((-R : ℝ) : ℂ) + t * I)‖ := Complex.abs_re_le_norm _
        exact div_le_div_of_nonneg_left
          (Real.rpow_nonneg hy.le (-R)) halpha hden)
    _ = (y ^ (-R) / alpha) * (2 * |U|) := by
      rw [show |U - (-U)| = 2 * |U| by
        rw [show U - (-U) = 2 * U by ring, abs_mul]
        norm_num]

theorem norm_dirichletPerronHighQuotient_vertical_sub_residue_le
    {y alpha U : ℝ} (hy : 0 < y) (hyOne : 1 < y)
    (halpha : 0 < alpha) (hU : 0 < U) :
    ‖(∫ t in -U..U,
        dirichletPerronHighQuotient y ((alpha : ℂ) + t * I)) -
      ((2 * Real.pi : ℝ) : ℂ)‖ ≤
      2 * (y ^ alpha / (U * Real.log y)) := by
  let H : ℝ := y ^ alpha / (U * Real.log y)
  have hfinite (R : ℝ) (halphaR : alpha ≤ R) :
      ‖(∫ t in -U..U,
          dirichletPerronHighQuotient y ((alpha : ℂ) + t * I)) -
        ((2 * Real.pi : ℝ) : ℂ)‖ ≤
        2 * H + (y ^ (-R) / alpha) * (2 * U) := by
    let bottom : ℂ := ∫ r in -R..alpha,
      dirichletPerronHighQuotient y ((r : ℂ) - U * I)
    let top : ℂ := ∫ r in -R..alpha,
      dirichletPerronHighQuotient y ((r : ℂ) + U * I)
    let right : ℂ := ∫ t in -U..U,
      dirichletPerronHighQuotient y ((alpha : ℂ) + t * I)
    let left : ℂ := ∫ t in -U..U,
      dirichletPerronHighQuotient y (((-R : ℝ) : ℂ) + t * I)
    have hRpos : 0 < R := halpha.trans_le halphaR
    have hbottomSplit : bottom =
        (∫ r in -R..alpha,
          dirichletExplicitFormulaKernel y ((r : ℂ) - U * I)) +
        ∫ r in -R..alpha, 1 / ((r : ℂ) - U * I) := by
      dsimp [bottom]
      exact integral_dirichletPerronHighQuotient_eq_kernel_add_inv hy
        (fun r : ℝ => (r : ℂ) - U * I) (by fun_prop) (fun r hr => by
          exact hU.ne' (by simpa using congrArg Complex.im hr))
    have htopSplit : top =
        (∫ r in -R..alpha,
          dirichletExplicitFormulaKernel y ((r : ℂ) + U * I)) +
        ∫ r in -R..alpha, 1 / ((r : ℂ) + U * I) := by
      dsimp [top]
      exact integral_dirichletPerronHighQuotient_eq_kernel_add_inv hy
        (fun r : ℝ => (r : ℂ) + U * I) (by fun_prop) (fun r hr => by
          exact hU.ne' (by simpa using congrArg Complex.im hr))
    have hrightSplit : right =
        (∫ t in -U..U,
          dirichletExplicitFormulaKernel y ((alpha : ℂ) + t * I)) +
        ∫ t in -U..U, 1 / ((alpha : ℂ) + t * I) := by
      dsimp [right]
      exact integral_dirichletPerronHighQuotient_eq_kernel_add_inv hy
        (fun t : ℝ => (alpha : ℂ) + t * I) (by fun_prop) (fun t ht => by
          exact halpha.ne' (by simpa using congrArg Complex.re ht))
    have hleftSplit : left =
        (∫ t in -U..U,
          dirichletExplicitFormulaKernel y (((-R : ℝ) : ℂ) + t * I)) +
        ∫ t in -U..U, 1 / (((-R : ℝ) : ℂ) + t * I) := by
      dsimp [left]
      exact integral_dirichletPerronHighQuotient_eq_kernel_add_inv hy
        (fun t : ℝ => (((-R : ℝ) : ℂ) + t * I)) (by fun_prop)
          (fun t ht => by
            exact hRpos.ne' (by simpa using congrArg Complex.re ht))
    have hregularized :=
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        (dirichletExplicitFormulaKernel y)
        (Complex.mk (-R) (-U)) (Complex.mk alpha U)
        (differentiable_dirichletExplicitFormulaKernel y).differentiableOn
    have hregularized' :
        (∫ r in -R..alpha,
          dirichletExplicitFormulaKernel y ((r : ℂ) - U * I)) -
        (∫ r in -R..alpha,
          dirichletExplicitFormulaKernel y ((r : ℂ) + U * I)) +
        I * (∫ t in -U..U,
          dirichletExplicitFormulaKernel y ((alpha : ℂ) + t * I)) -
        I * (∫ t in -U..U,
          dirichletExplicitFormulaKernel y (((-R : ℝ) : ℂ) + t * I)) = 0 := by
      simpa [smul_eq_mul, sub_eq_add_neg] using hregularized
    have hpoleWedge :=
      wedgeIntegral_add_wedgeIntegral_div_sub_eq_two_pi_I_mul
        (Complex.mk (-R) (-U)) (Complex.mk alpha U) 0 1
        (by simp; linarith) (by simpa using halpha)
        (by simpa using hU) (by simpa using hU)
    rw [Complex.wedgeIntegral_add_wedgeIntegral_eq] at hpoleWedge
    have hpole :
        (∫ r in -R..alpha, 1 / ((r : ℂ) - U * I)) -
        (∫ r in -R..alpha, 1 / ((r : ℂ) + U * I)) +
        I * (∫ t in -U..U, 1 / ((alpha : ℂ) + t * I)) -
        I * (∫ t in -U..U, 1 / (((-R : ℝ) : ℂ) + t * I)) =
          2 * Real.pi * I := by
      simpa [smul_eq_mul, sub_eq_add_neg] using hpoleWedge
    have hboundary :
        bottom - top + I * right - I * left = 2 * Real.pi * I := by
      rw [hbottomSplit, htopSplit, hrightSplit, hleftSplit]
      linear_combination hregularized' + hpole
    have hsolve :
        I * (right - ((2 * Real.pi : ℝ) : ℂ)) =
          top - bottom + I * left := by
      calc
        I * (right - ((2 * Real.pi : ℝ) : ℂ)) =
            I * right - 2 * Real.pi * I := by
          push_cast
          ring
        _ = top - bottom + I * left := by
          linear_combination hboundary
    have hnorm :
        ‖right - ((2 * Real.pi : ℝ) : ℂ)‖ ≤
          ‖top‖ + ‖bottom‖ + ‖left‖ := by
      calc
        ‖right - ((2 * Real.pi : ℝ) : ℂ)‖ =
            ‖I * (right - ((2 * Real.pi : ℝ) : ℂ))‖ := by simp
        _ = ‖top - bottom + I * left‖ := by rw [hsolve]
        _ ≤ ‖top - bottom‖ + ‖I * left‖ := norm_add_le _ _
        _ ≤ (‖top‖ + ‖bottom‖) + ‖left‖ := by
          gcongr
          · exact norm_sub_le _ _
          · simp
    have horder : -R ≤ alpha := by linarith
    have hbottom : ‖bottom‖ ≤ H := by
      dsimp [bottom, H]
      have hbound := norm_dirichletPerronHighQuotient_horizontal_le
        (y := y) (alpha := alpha) (R := R) (U := U) (t := -U)
        hy hyOne horder hU (by simp [abs_of_pos hU])
      convert hbound using 1
      apply congrArg norm
      apply intervalIntegral.integral_congr
      intro r _
      apply congrArg (dirichletPerronHighQuotient y)
      push_cast
      ring
    have htop : ‖top‖ ≤ H :=
      norm_dirichletPerronHighQuotient_horizontal_le
        hy hyOne horder hU (le_abs_self U)
    have hleft : ‖left‖ ≤ (y ^ (-R) / alpha) * (2 * U) := by
      simpa [left, abs_of_pos hU] using
        norm_dirichletPerronHighQuotient_farVertical_le
          (U := U) hy halpha halphaR
    change ‖right - ((2 * Real.pi : ℝ) : ℂ)‖ ≤
      2 * H + (y ^ (-R) / alpha) * (2 * U)
    exact hnorm.trans <| calc
      ‖top‖ + ‖bottom‖ + ‖left‖ ≤
          H + H + (y ^ (-R) / alpha) * (2 * U) :=
        (add_le_add) (add_le_add htop hbottom) hleft
      _ = 2 * H + (y ^ (-R) / alpha) * (2 * U) := by ring
  have hyLimit : Tendsto (fun R : ℝ => y ^ (-R)) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (tendsto_rpow_atBot_of_base_gt_one y hyOne).comp
        tendsto_neg_atTop_atBot
  have hlimit : Tendsto
      (fun R : ℝ => 2 * H + (y ^ (-R) / alpha) * (2 * U))
      atTop (nhds (2 * H)) := by
    simpa using tendsto_const_nhds.add
      ((hyLimit.div_const alpha).mul_const (2 * U))
  exact ge_of_tendsto hlimit <|
    (eventually_ge_atTop alpha).mono fun R hR => hfinite R hR

end DirichletPerronHighBase

theorem norm_dirichletPerronKernel_sub_one_highBase_le
    {y alpha U : ℝ} (hyLower : 2 ≤ y)
    (halpha : 0 < alpha) (hU : 0 < U) :
    ‖dirichletPerronKernel y alpha U - 1‖ ≤ y ^ alpha / U := by
  have hy : 0 < y := (by norm_num : (0 : ℝ) < 2).trans_le hyLower
  have hyOne : 1 < y := (by norm_num : (1 : ℝ) < 2).trans_le hyLower
  have hlog : 0 < Real.log y := Real.log_pos hyOne
  have hraw := norm_dirichletPerronHighQuotient_vertical_sub_residue_le
    hy hyOne halpha hU
  rw [dirichletPerronKernel]
  change ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹) *
      (∫ t in -U..U,
        dirichletPerronHighQuotient y ((alpha : ℂ) + t * I)) - 1‖ ≤
    y ^ alpha / U
  have hscale :
      (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
        ((2 * Real.pi : ℝ) : ℂ) = 1 := by
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (by norm_num) Real.pi_ne_zero))
  have hnormalize :
      (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
          (∫ t in -U..U,
            dirichletPerronHighQuotient y ((alpha : ℂ) + t * I)) - 1 =
        (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
          ((∫ t in -U..U,
            dirichletPerronHighQuotient y ((alpha : ℂ) + t * I)) -
              ((2 * Real.pi : ℝ) : ℂ)) := by
    rw [mul_sub, hscale]
  rw [hnormalize, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
  have hsharp :
      (1 / (2 * Real.pi)) *
          ‖(∫ t in -U..U,
              dirichletPerronHighQuotient y ((alpha : ℂ) + t * I)) -
            ((2 * Real.pi : ℝ) : ℂ)‖ ≤
        y ^ alpha / (Real.pi * U * Real.log y) := by
    calc
      (1 / (2 * Real.pi)) *
          ‖(∫ t in -U..U,
              dirichletPerronHighQuotient y ((alpha : ℂ) + t * I)) -
            ((2 * Real.pi : ℝ) : ℂ)‖ ≤
          (1 / (2 * Real.pi)) *
            (2 * (y ^ alpha / (U * Real.log y))) :=
        mul_le_mul_of_nonneg_left hraw (by positivity)
      _ = y ^ alpha / (Real.pi * U * Real.log y) := by
        field_simp [Real.pi_ne_zero, hU.ne', hlog.ne']
  have hfactor : (2 * Real.pi)⁻¹ = 1 / (2 * Real.pi) := by
    simp [div_eq_mul_inv]
  rw [hfactor]
  apply hsharp.trans
  have hlogTwo : Real.log 2 ≤ Real.log y :=
    Real.log_le_log (by norm_num) hyLower
  have hpiLogTwo : (1 : ℝ) ≤ Real.pi * Real.log 2 := by
    have hmul :
        (3 : ℝ) * 0.6931471803 < Real.pi * Real.log 2 :=
      mul_lt_mul Real.pi_gt_three Real.log_two_gt_d9.le
        (by norm_num) Real.pi_pos.le
    exact ((by norm_num : (1 : ℝ) < 3 * 0.6931471803).trans hmul).le
  have hden : U ≤ Real.pi * U * Real.log y := by
    calc
      U = U * 1 := by ring
      _ ≤ U * (Real.pi * Real.log 2) :=
        mul_le_mul_of_nonneg_left hpiLogTwo hU.le
      _ ≤ U * (Real.pi * Real.log y) := by gcongr
      _ = Real.pi * U * Real.log y := by ring
  exact div_le_div_of_nonneg_left
    (Real.rpow_nonneg hy.le alpha) hU hden

theorem norm_dirichletPerronKernel_sub_naturalWeight_outer_le
    {x n : ℕ} {alpha U : ℝ}
    (hx : 0 < x) (hn : 0 < n)
    (hOuter : (n : ℝ) ≤ (x : ℝ) / 2 ∨
      2 * x ≤ (n : ℝ))
    (halpha : 0 < alpha) (hU : 0 < U) :
    ‖dirichletPerronKernel ((x : ℝ) / n) alpha U -
      (dirichletPerronNaturalWeight x n : ℂ)‖ ≤
      (((x : ℝ) / n) ^ alpha) / U := by
  have hnReal : (0 : ℝ) < n := by exact_mod_cast hn
  have hxReal : (0 : ℝ) < x := by exact_mod_cast hx
  rcases hOuter with hLower | hUpper
  · have hnx : n < x := by
      exact_mod_cast (show (n : ℝ) < x by linarith)
    have hyLower : (2 : ℝ) ≤ (x : ℝ) / n := by
      rw [le_div_iff₀ hnReal]
      linarith
    rw [dirichletPerronNaturalWeight_of_pos_of_lt hn hnx]
    simpa using norm_dirichletPerronKernel_sub_one_highBase_le
      hyLower halpha hU
  · have hxn : x < n := by
      exact_mod_cast (show (x : ℝ) < n by linarith)
    have hy : (0 : ℝ) < (x : ℝ) / n := div_pos hxReal hnReal
    have hyUpper : (x : ℝ) / n ≤ 1 / 2 := by
      rw [div_le_iff₀ hnReal]
      linarith
    rw [dirichletPerronNaturalWeight_of_lt hxn]
    simpa using norm_dirichletPerronKernel_lowBase_le
      hy hyUpper halpha hU

end

section
open Complex

noncomputable def dirichletPerronNearError
    (x : ℕ) (U : ℝ) (n : ℕ) : ℝ :=
  if 0 < n ∧ (x : ℝ) / 2 < (n : ℝ) ∧
      (n : ℝ) < 2 * x ∧ n ≠ x then
    min 1 (2 * (x : ℝ) /
      (U * |(x : ℝ) - n|))
  else 0

@[simp]
theorem dirichletPerronNearError_zero (x : ℕ) (U : ℝ) :
    dirichletPerronNearError x U 0 = 0 := by
  simp [dirichletPerronNearError]

@[simp]
theorem dirichletPerronNearError_self (x : ℕ) (U : ℝ) :
    dirichletPerronNearError x U x = 0 := by
  simp [dirichletPerronNearError]

section DirichletPerronOneTerm
theorem quarter_le_div_rpow
    {x n : ℕ} {alpha : ℝ}
    (hx : 0 < x) (hn : 0 < n)
    (hUpper : (n : ℝ) < 2 * x)
    (halpha : 0 < alpha) (halphaUpper : alpha ≤ 2) :
    (1 / 4 : ℝ) ≤ ((x : ℝ) / n) ^ alpha := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let y : ℝ := (x : ℝ) / n
  have hy : 0 < y := div_pos hxR hnR
  have hyLower : (1 / 2 : ℝ) ≤ y := by
    dsimp [y]
    rw [le_div_iff₀ hnR]
    nlinarith
  by_cases hyOne : y ≤ 1
  · have hsquare : (1 / 4 : ℝ) ≤ y ^ (2 : ℕ) := by
      nlinarith
    have hsquareReal : (1 / 4 : ℝ) ≤ y ^ (2 : ℝ) := by
      simpa [Real.rpow_two] using hsquare
    have hpower : y ^ (2 : ℝ) ≤ y ^ alpha :=
      Real.rpow_le_rpow_of_exponent_ge hy hyOne halphaUpper
    simpa [y] using hsquareReal.trans hpower
  · have hone : (1 : ℝ) ≤ y := le_of_not_ge hyOne
    have hpower : (1 : ℝ) ≤ y ^ alpha :=
      Real.one_le_rpow hone halpha.le
    dsimp [y] at hpower ⊢
    linarith

theorem central_constant_le_ratio_power
    {x n : ℕ} {alpha U : ℝ}
    (hx : 0 < x) (hn : 0 < n)
    (hUpper : (n : ℝ) < 2 * x)
    (halpha : 0 < alpha) (halphaUpper : alpha ≤ 2)
    (hU : 0 < U) :
    20 / (Real.pi * U) ≤
      32 * (((x : ℝ) / n) ^ alpha) / U := by
  have hquarter := quarter_le_div_rpow hx hn hUpper
    halpha halphaUpper
  have hpi : 20 / Real.pi ≤ (8 : ℝ) := by
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith [Real.pi_gt_three]
  have hpow :
      20 / Real.pi ≤ 32 * (((x : ℝ) / n) ^ alpha) := by
    nlinarith
  calc
    20 / (Real.pi * U) = (20 / Real.pi) / U := by ring
    _ ≤ (32 * (((x : ℝ) / n) ^ alpha)) / U :=
      div_le_div_of_nonneg_right hpow hU.le

theorem endpoint_constant_le
    {alpha U : ℝ} (halphaUpper : alpha ≤ 2) (hU : 0 < U) :
    alpha / (Real.pi * U) ≤ 32 / U := by
  have hpi : alpha / Real.pi ≤ (32 : ℝ) := by
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith [Real.pi_gt_three]
  calc
    alpha / (Real.pi * U) = (alpha / Real.pi) / U := by ring
    _ ≤ 32 / U := div_le_div_of_nonneg_right hpi hU.le

end DirichletPerronOneTerm

theorem norm_dirichletPerronKernel_sub_naturalWeight_le
    {x n : ℕ} {alpha U : ℝ}
    (hx : 0 < x) (hn : 0 < n)
    (halpha : 0 < alpha) (halphaUpper : alpha ≤ 2)
    (hU : 0 < U) :
    ‖dirichletPerronKernel ((x : ℝ) / n) alpha U -
      (dirichletPerronNaturalWeight x n : ℂ)‖ ≤
      dirichletPerronNearError x U n +
        32 * (((x : ℝ) / n) ^ alpha) / U := by
  by_cases hne : n = x
  · subst n
    have hxR0 : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
    have hendpoint :=
      norm_dirichletPerronKernel_one_sub_half_le halpha hU
    have hbound := endpoint_constant_le halphaUpper hU
    simpa [dirichletPerronNaturalWeight_self hx, hxR0] using
      hendpoint.trans hbound
  · by_cases hLower : (x : ℝ) / 2 < (n : ℝ)
    · by_cases hUpper : (n : ℝ) < 2 * x
      · have hcentral :=
          norm_dirichletPerronKernel_sub_naturalWeight_central_le
            hx hn hLower hUpper hne halpha halphaUpper hU
        rw [dirichletPerronNearError,
          ite_eq_left ⟨hn, hLower, hUpper, hne⟩]
        exact hcentral.trans <| add_le_add (le_refl _)
          (central_constant_le_ratio_power hx hn hUpper
            halpha halphaUpper hU)
      · have hOuter :
          (n : ℝ) ≤ (x : ℝ) / 2 ∨ 2 * x ≤ (n : ℝ) :=
          Or.inr (le_of_not_gt hUpper)
        have houter :=
          norm_dirichletPerronKernel_sub_naturalWeight_outer_le
            hx hn hOuter halpha hU
        rw [dirichletPerronNearError, ite_eq_right (by
          intro h
          exact hUpper h.2.2.1)]
        have hyNonneg : (0 : ℝ) ≤ ((x : ℝ) / n) ^ alpha :=
          Real.rpow_nonneg (div_nonneg (by positivity) (by positivity)) _
        exact houter.trans (by
          simp only [zero_add]
          have hfactor : (1 : ℝ) ≤ 32 := by norm_num
          calc
            ((x : ℝ) / n) ^ alpha / U =
                1 * (((x : ℝ) / n) ^ alpha / U) := by ring
            _ ≤ 32 * (((x : ℝ) / n) ^ alpha / U) :=
              mul_le_mul_of_nonneg_right hfactor
                (div_nonneg hyNonneg hU.le)
            _ = 32 * ((x : ℝ) / n) ^ alpha / U := by ring)
    · have hOuter :
        (n : ℝ) ≤ (x : ℝ) / 2 ∨ 2 * x ≤ (n : ℝ) :=
        Or.inl (le_of_not_gt hLower)
      have houter :=
        norm_dirichletPerronKernel_sub_naturalWeight_outer_le
          hx hn hOuter halpha hU
      rw [dirichletPerronNearError, ite_eq_right (by
        intro h
        exact hLower h.2.1)]
      have hyNonneg : (0 : ℝ) ≤ ((x : ℝ) / n) ^ alpha :=
        Real.rpow_nonneg (div_nonneg (by positivity) (by positivity)) _
      exact houter.trans (by
        simp only [zero_add]
        have hfactor : (1 : ℝ) ≤ 32 := by norm_num
        calc
          ((x : ℝ) / n) ^ alpha / U =
              1 * (((x : ℝ) / n) ^ alpha / U) := by ring
          _ ≤ 32 * (((x : ℝ) / n) ^ alpha / U) :=
            mul_le_mul_of_nonneg_right hfactor
              (div_nonneg hyNonneg hU.le)
          _ = 32 * ((x : ℝ) / n) ^ alpha / U := by ring)

end

section
open Complex

noncomputable def dirichletPerronStarredSum
    (a : ℕ → ℂ) (x : ℕ) : ℂ :=
  (∑ n ∈ Finset.Ico 1 x, a n) + (1 / 2 : ℂ) * a x

noncomputable def dirichletPerronNearMass
    (a : ℕ → ℂ) (x : ℕ) (U : ℝ) : ℝ :=
  ∑' n : ℕ, ‖a n‖ * dirichletPerronNearError x U n

noncomputable def dirichletPerronCoefficientMass
    (a : ℕ → ℂ) (alpha : ℝ) : ℝ :=
  ∑' n : ℕ, ‖LSeries.term a (alpha : ℂ) n‖

noncomputable def dirichletPerronIntegral
    (a : ℕ → ℂ) (y alpha U : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
    ∫ t in -U..U,
      LSeries a ((alpha : ℂ) + t * I) *
        (y : ℂ) ^ ((alpha : ℂ) + t * I) /
          ((alpha : ℂ) + t * I)

section DirichletPerronSeries
theorem cpow_div_of_pos
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℂ) :
    ((x / y : ℝ) : ℂ) ^ s = (x : ℂ) ^ s / (y : ℂ) ^ s := by
  simpa only [Complex.ofReal_div] using
    Complex.div_cpow_ofReal_nonneg hx.le hy.le s

theorem norm_perron_series_term_le
    {a : ℕ → ℂ} {x : ℕ} {alpha : ℝ}
    (hx : 0 < x) (halpha : 0 < alpha) (n : ℕ) (t : ℝ) :
    ‖LSeries.term a ((alpha : ℂ) + t * I) n *
        (x : ℂ) ^ ((alpha : ℂ) + t * I) /
          ((alpha : ℂ) + t * I)‖ ≤
      ‖LSeries.term a (alpha : ℂ) n‖ * ((x : ℝ) ^ alpha / alpha) := by
  let s : ℂ := (alpha : ℂ) + t * I
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hsRe : s.re = alpha := by simp [s]
  have hsNorm : alpha ≤ ‖s‖ := by
    have h := Complex.abs_re_le_norm s
    simpa [hsRe, abs_of_pos halpha] using h
  have hsNormPos : 0 < ‖s‖ := halpha.trans_le hsNorm
  have hterm : ‖LSeries.term a s n‖ = ‖LSeries.term a (alpha : ℂ) n‖ := by
    simp only [LSeries.norm_term_eq, hsRe, Complex.ofReal_re]
  have hxPow : ‖(x : ℂ) ^ s‖ = (x : ℝ) ^ alpha := by
    simpa [hsRe] using Complex.norm_cpow_eq_rpow_re_of_pos hxR s
  have hpowNonneg : 0 ≤ (x : ℝ) ^ alpha := Real.rpow_nonneg hxR.le _
  have hdiv : (x : ℝ) ^ alpha / ‖s‖ ≤ (x : ℝ) ^ alpha / alpha :=
    div_le_div_of_nonneg_left hpowNonneg halpha hsNorm
  change ‖LSeries.term a s n * (x : ℂ) ^ s / s‖ ≤ _
  rw [norm_div, norm_mul, hterm, hxPow]
  calc
    ‖LSeries.term a (alpha : ℂ) n‖ * (x : ℝ) ^ alpha / ‖s‖ =
        ‖LSeries.term a (alpha : ℂ) n‖ *
          ((x : ℝ) ^ alpha / ‖s‖) := by ring
    _ ≤ ‖LSeries.term a (alpha : ℂ) n‖ *
          ((x : ℝ) ^ alpha / alpha) :=
      mul_le_mul_of_nonneg_left hdiv (norm_nonneg _)

theorem integral_perron_series_term_eq
    {a : ℕ → ℂ} {x n : ℕ} {alpha U : ℝ}
    (hx : 0 < x) (hn : 0 < n) :
    (∫ t in -U..U,
      LSeries.term a ((alpha : ℂ) + t * I) n *
        (x : ℂ) ^ ((alpha : ℂ) + t * I) /
          ((alpha : ℂ) + t * I)) =
      a n * (∫ t in -U..U,
        (((x : ℝ) / n : ℝ) : ℂ) ^ ((alpha : ℂ) + t * I) /
          ((alpha : ℂ) + t * I)) := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  change LSeries.term a ((alpha : ℂ) + t * I) n *
      (x : ℂ) ^ ((alpha : ℂ) + t * I) /
        ((alpha : ℂ) + t * I) =
    a n * ((((x : ℝ) / n : ℝ) : ℂ) ^ ((alpha : ℂ) + t * I) /
      ((alpha : ℂ) + t * I))
  rw [LSeries.term_of_ne_zero hn.ne', cpow_div_of_pos hxR hnR]
  simp only [Complex.ofReal_natCast]
  ring

theorem hasSum_perron_kernel_integrals
    {a : ℕ → ℂ} {x : ℕ} {alpha U : ℝ}
    (hsum : LSeriesSummable a (alpha : ℂ))
    (hx : 0 < x) (halpha : 0 < alpha) :
    HasSum (fun n : ℕ => if n = 0 then 0 else
      a n * dirichletPerronKernel ((x : ℝ) / n) alpha U)
        (dirichletPerronIntegral a x alpha U) := by
  let F : ℕ → ℝ → ℂ := fun n t =>
    LSeries.term a ((alpha : ℂ) + t * I) n *
      (x : ℂ) ^ ((alpha : ℂ) + t * I) /
        ((alpha : ℂ) + t * I)
  let G : ℝ → ℂ := fun t =>
    LSeries a ((alpha : ℂ) + t * I) *
      (x : ℂ) ^ ((alpha : ℂ) + t * I) /
        ((alpha : ℂ) + t * I)
  let bound : ℕ → ℝ → ℝ := fun n _ =>
    ‖LSeries.term a (alpha : ℂ) n‖ * ((x : ℝ) ^ alpha / alpha)
  have hnorm : Summable fun n : ℕ => ‖LSeries.term a (alpha : ℂ) n‖ := hsum.norm
  have hboundSummable : Summable fun n : ℕ =>
      ‖LSeries.term a (alpha : ℂ) n‖ * ((x : ℝ) ^ alpha / alpha) :=
    hnorm.mul_right _
  have hinterchange : HasSum (fun n : ℕ => ∫ t in -U..U, F n t)
      (∫ t in -U..U, G t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_ ?_
    · intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simpa [F] using
          (continuous_const.aestronglyMeasurable :
            AEStronglyMeasurable (fun _ : ℝ => (0 : ℂ))).restrict
      · have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
        have hxR : (0 : ℝ) < x := by exact_mod_cast hx
        have hs : Continuous fun t : ℝ => (alpha : ℂ) + t * I := by fun_prop
        have hsne : ∀ t : ℝ, (alpha : ℂ) + t * I ≠ 0 := by
          intro t ht
          have hre := congrArg Complex.re ht
          simp at hre
          linarith
        have hnPow : Continuous fun t : ℝ =>
            (n : ℂ) ^ ((alpha : ℂ) + t * I) := by
          exact continuous_const.cpow hs fun _ => by
            simpa only [← Complex.ofReal_natCast] using
              Complex.ofReal_mem_slitPlane.mpr hnR
        have hnPowNe : ∀ t : ℝ,
            (n : ℂ) ^ ((alpha : ℂ) + t * I) ≠ 0 := by
          intro t
          exact Complex.cpow_ne_zero_iff.mpr <| Or.inl <|
            Nat.cast_ne_zero.mpr hn
        have hxPow : Continuous fun t : ℝ =>
            (x : ℂ) ^ ((alpha : ℂ) + t * I) := by
          exact continuous_const.cpow hs fun _ => by
            simpa only [← Complex.ofReal_natCast] using
              Complex.ofReal_mem_slitPlane.mpr hxR
        have hterm : Continuous fun t : ℝ =>
            a n / (n : ℂ) ^ ((alpha : ℂ) + t * I) :=
          continuous_const.div hnPow hnPowNe
        exact (show Continuous (F n) by
          simp only [F, LSeries.term_of_ne_zero hn]
          exact (hterm.mul hxPow).div hs hsne).aestronglyMeasurable
    · intro n
      exact ae_of_all _ fun t _ => norm_perron_series_term_le hx halpha n t
    · exact ae_of_all _ fun _ _ => hboundSummable
    · simpa only [bound, tsum_mul_right] using
        (intervalIntegrable_const : IntervalIntegrable
          (fun _ : ℝ =>
            (∑' n : ℕ, ‖LSeries.term a (alpha : ℂ) n‖) *
              ((x : ℝ) ^ alpha / alpha)) volume (-U) U)
    · exact ae_of_all _ fun t _ => by
        have htSum : LSeriesSummable a ((alpha : ℂ) + t * I) :=
          hsum.of_re_le_re (by simp)
        let K : ℂ := (x : ℂ) ^ ((alpha : ℂ) + t * I) /
          ((alpha : ℂ) + t * I)
        have hG : G t = LSeries a ((alpha : ℂ) + t * I) * K := by
          dsimp [G, K]
          ring
        rw [hG]
        exact (htSum.LSeriesHasSum.mul_right K).congr_fun fun n => by
          dsimp [F, K]
          ring
  have hscaled := hinterchange.mul_left (((2 * Real.pi : ℝ) : ℂ)⁻¹)
  rw [dirichletPerronIntegral]
  refine hscaled.congr_fun ?_
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [F]
  · rw [ite_eq_right hn]
    rw [integral_perron_series_term_eq hx (Nat.pos_of_ne_zero hn)]
    rw [dirichletPerronKernel]
    ring

theorem tsum_naturalWeight_eq_starredSum
    {a : ℕ → ℂ} {x : ℕ} (hx : 0 < x) :
    (∑' n : ℕ, if n = 0 then 0 else
      a n * (dirichletPerronNaturalWeight x n : ℂ)) =
        dirichletPerronStarredSum a x := by
  rw [tsum_eq_sum (s := Finset.Ico 1 (x + 1)) (by
    intro n hn
    have hnot : ¬(1 ≤ n ∧ n < x + 1) := by
      simpa only [Finset.mem_Ico] using hn
    by_cases hnZero : n = 0
    · simp [hnZero]
    · have hnx : x < n := by omega
      simp [hnZero, dirichletPerronNaturalWeight,
        not_lt_of_ge hnx.le, ne_of_gt hnx])]
  rw [Finset.sum_Ico_succ_top (Nat.one_le_iff_ne_zero.mpr hx.ne')]
  rw [dirichletPerronStarredSum]
  congr 1
  · apply Finset.sum_congr rfl
    intro n hn
    have hmem := Finset.mem_Ico.mp hn
    have hnZero : n ≠ 0 := by omega
    simp [dirichletPerronNaturalWeight, hnZero, hmem.2]
  · simp [dirichletPerronNaturalWeight, hx.ne']
    ring

theorem summable_perron_nearMass
    (a : ℕ → ℂ) (x : ℕ) (U : ℝ) :
    Summable fun n : ℕ => ‖a n‖ * dirichletPerronNearError x U n := by
  refine summable_of_ne_finset_zero (s := Finset.range (2 * x)) ?_
  intro n hn
  have hnLower : 2 * x ≤ n := by simpa using hn
  have hnLowerR : (2 : ℝ) * x ≤ n := by exact_mod_cast hnLower
  rw [dirichletPerronNearError, ite_eq_right]
  · simp
  · intro h
    exact (not_lt_of_ge hnLowerR) h.2.2.1

theorem ratio_mass_identity
    {a : ℕ → ℂ} {x n : ℕ} {alpha U : ℝ} (hn : 0 < n) :
    ‖a n‖ * (32 * (((x : ℝ) / n) ^ alpha) / U) =
      (32 * (x : ℝ) ^ alpha / U) *
        ‖LSeries.term a (alpha : ℂ) n‖ := by
  rw [LSeries.norm_term_eq, ite_eq_right hn.ne', Complex.ofReal_re,
    Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  ring

end DirichletPerronSeries

theorem intervalIntegrable_dirichletPerronLSeriesIntegrand
    {a : ℕ → ℂ} {y alpha U : ℝ}
    (hsum : LSeriesSummable a (alpha : ℂ))
    (hy : 0 < y) (halpha : 0 < alpha) :
    IntervalIntegrable
      (fun t : ℝ =>
        LSeries a ((alpha : ℂ) + t * I) *
          (y : ℂ) ^ ((alpha : ℂ) + t * I) /
            ((alpha : ℂ) + t * I))
      volume (-U) U := by
  let s : ℝ → ℂ := fun t => (alpha : ℂ) + t * I
  have hs : Continuous s := by fun_prop
  have hsne (t : ℝ) : s t ≠ 0 := by
    intro ht
    exact halpha.ne' (by simpa [s] using congrArg Complex.re ht)
  have htermContinuous (n : ℕ) :
      Continuous fun t : ℝ => LSeries.term a (s t) n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using
        (continuous_const : Continuous fun _ : ℝ => (0 : ℂ))
    · have hnReal : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hpow : Continuous fun t : ℝ => (n : ℂ) ^ s t := by
        exact continuous_const.cpow hs fun _ => by
          simpa only [← Complex.ofReal_natCast] using
            Complex.ofReal_mem_slitPlane.mpr hnReal
      have hpowNe (t : ℝ) : (n : ℂ) ^ s t ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr <| Or.inl <|
          Nat.cast_ne_zero.mpr hn
      simp only [LSeries.term_of_ne_zero hn]
      exact continuous_const.div hpow hpowNe
  have hLMeasurable : AEStronglyMeasurable
      (fun t : ℝ => LSeries a (s t))
      (volume.restrict (Set.uIoc (-U) U)) := by
    have hmeas : AEMeasurable
        (fun t : ℝ => ∑' n : ℕ, LSeries.term a (s t) n)
        (volume.restrict (Set.uIoc (-U) U)) :=
      AEMeasurable.tsum fun n => (htermContinuous n).aemeasurable
    simpa only [LSeries] using hmeas.aestronglyMeasurable
  have hyPow : Continuous fun t : ℝ => (y : ℂ) ^ s t :=
    continuous_const.cpow hs fun _ =>
      Complex.ofReal_mem_slitPlane.mpr hy
  have hscalar : Continuous fun t : ℝ => (y : ℂ) ^ s t / s t :=
    hyPow.div hs hsne
  have hintegrandMeasurable : AEStronglyMeasurable
      (fun t : ℝ => LSeries a (s t) * (y : ℂ) ^ s t / s t)
      (volume.restrict (Set.uIoc (-U) U)) := by
    convert hLMeasurable.mul hscalar.aestronglyMeasurable using 1
    ext t
    simp only [Pi.mul_apply]
    ring
  let M : ℝ :=
    dirichletPerronCoefficientMass a alpha * (y ^ alpha / alpha)
  have hmassNonneg : 0 ≤ dirichletPerronCoefficientMass a alpha :=
    tsum_nonneg fun _ => norm_nonneg _
  have hbound (t : ℝ) :
      ‖LSeries a (s t) * (y : ℂ) ^ s t / s t‖ ≤ M := by
    have hsRe : (s t).re = alpha := by simp [s]
    have hline : LSeriesSummable a (s t) :=
      hsum.of_re_le_re (by simp [s])
    have hL : ‖LSeries a (s t)‖ ≤
        dirichletPerronCoefficientMass a alpha := by
      calc
        ‖LSeries a (s t)‖ ≤ ∑' n : ℕ, ‖LSeries.term a (s t) n‖ :=
          norm_tsum_le_tsum_norm hline.norm
        _ = dirichletPerronCoefficientMass a alpha := by
          rw [dirichletPerronCoefficientMass]
          apply tsum_congr
          intro n
          simp only [LSeries.norm_term_eq, hsRe, Complex.ofReal_re]
    have hsNorm : alpha ≤ ‖s t‖ := by
      have h := Complex.abs_re_le_norm (s t)
      simpa [hsRe, abs_of_pos halpha] using h
    have hyNorm : ‖(y : ℂ) ^ s t / s t‖ ≤ y ^ alpha / alpha := by
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy, hsRe]
      exact div_le_div_of_nonneg_left
        (Real.rpow_nonneg hy.le alpha) halpha hsNorm
    rw [show LSeries a (s t) * (y : ℂ) ^ s t / s t =
        LSeries a (s t) * ((y : ℂ) ^ s t / s t) by ring,
      norm_mul]
    dsimp [M]
    calc
      ‖LSeries a (s t)‖ * ‖(y : ℂ) ^ s t / s t‖ ≤
          dirichletPerronCoefficientMass a alpha *
            ‖(y : ℂ) ^ s t / s t‖ :=
        mul_le_mul_of_nonneg_right hL (norm_nonneg _)
      _ ≤ dirichletPerronCoefficientMass a alpha *
          (y ^ alpha / alpha) :=
        mul_le_mul_of_nonneg_left hyNorm hmassNonneg
  change IntervalIntegrable
    (fun t : ℝ => LSeries a (s t) * (y : ℂ) ^ s t / s t)
    volume (-U) U
  exact intervalIntegrable_const.mono_fun' hintegrandMeasurable
    (ae_restrict_of_forall_mem measurableSet_uIoc fun t _ => hbound t)

theorem norm_dirichletPerronStarredSum_sub_integral_le
    {a : ℕ → ℂ} {x : ℕ} {alpha U : ℝ}
    (hsum : LSeriesSummable a (alpha : ℂ))
    (hx : 0 < x) (halpha : 0 < alpha)
    (halphaUpper : alpha ≤ 2) (hU : 0 < U) :
    ‖dirichletPerronStarredSum a x -
      dirichletPerronIntegral a x alpha U‖ ≤
      dirichletPerronNearMass a x U +
        (32 * (x : ℝ) ^ alpha / U) *
          dirichletPerronCoefficientMass a alpha := by
  let weighted : ℕ → ℂ := fun n => if n = 0 then 0 else
    a n * (dirichletPerronNaturalWeight x n : ℂ)
  let kernel : ℕ → ℂ := fun n => if n = 0 then 0 else
    a n * dirichletPerronKernel ((x : ℝ) / n) alpha U
  let majorant : ℕ → ℝ := fun n =>
    ‖a n‖ * dirichletPerronNearError x U n +
      (32 * (x : ℝ) ^ alpha / U) *
        ‖LSeries.term a (alpha : ℂ) n‖
  have hweighted : Summable weighted := by
    refine summable_of_ne_finset_zero (s := Finset.Ico 1 (x + 1)) ?_
    intro n hn
    have hnot : ¬(1 ≤ n ∧ n < x + 1) := by
      simpa only [Finset.mem_Ico] using hn
    by_cases hnZero : n = 0
    · simp [weighted, hnZero]
    · have hnx : x < n := by omega
      simp [weighted, hnZero, dirichletPerronNaturalWeight,
        not_lt_of_ge hnx.le, ne_of_gt hnx]
  have hkernelHasSum : HasSum kernel (dirichletPerronIntegral a x alpha U) := by
    simpa only [kernel] using hasSum_perron_kernel_integrals hsum hx halpha
  have hnear := summable_perron_nearMass a x U
  have hcoefficient : Summable fun n : ℕ =>
      (32 * (x : ℝ) ^ alpha / U) *
        ‖LSeries.term a (alpha : ℂ) n‖ :=
    hsum.norm.mul_left _
  have hmajorant : Summable majorant := hnear.add hcoefficient
  have hterm : ∀ n : ℕ, ‖weighted n - kernel n‖ ≤ majorant n := by
    intro n
    dsimp [weighted, kernel, majorant]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [dirichletPerronNearError]
    · have hnPos := Nat.pos_of_ne_zero hn
      simp only [ite_eq_right hn]
      have hscalar := norm_dirichletPerronKernel_sub_naturalWeight_le
        hx hnPos halpha halphaUpper hU
      have hmul := mul_le_mul_of_nonneg_left hscalar (norm_nonneg (a n))
      rw [← norm_mul, mul_sub, norm_sub_rev] at hmul
      calc
        ‖a n * (dirichletPerronNaturalWeight x n : ℂ) -
            a n * dirichletPerronKernel ((x : ℝ) / n) alpha U‖
            ≤ ‖a n‖ * (dirichletPerronNearError x U n +
                32 * (((x : ℝ) / n) ^ alpha) / U) := hmul
        _ = ‖a n‖ * dirichletPerronNearError x U n +
            (32 * (x : ℝ) ^ alpha / U) *
              ‖LSeries.term a (alpha : ℂ) n‖ := by
          rw [mul_add, ratio_mass_identity hnPos]
  have herrorNorm : Summable fun n : ℕ => ‖weighted n - kernel n‖ :=
    hmajorant.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  have hstar : ∑' n : ℕ, weighted n = dirichletPerronStarredSum a x := by
    simpa only [weighted] using tsum_naturalWeight_eq_starredSum (a := a) hx
  calc
    ‖dirichletPerronStarredSum a x -
        dirichletPerronIntegral a x alpha U‖ =
        ‖∑' n : ℕ, (weighted n - kernel n)‖ := by
      rw [← hstar, ← hkernelHasSum.tsum_eq,
        hweighted.tsum_sub hkernelHasSum.summable]
    _ ≤ ∑' n : ℕ, ‖weighted n - kernel n‖ :=
      norm_tsum_le_tsum_norm herrorNorm
    _ ≤ ∑' n : ℕ, majorant n :=
      herrorNorm.tsum_le_tsum hterm hmajorant
    _ = dirichletPerronNearMass a x U +
        (32 * (x : ℝ) ^ alpha / U) *
          dirichletPerronCoefficientMass a alpha := by
      rw [hnear.tsum_add hcoefficient, tsum_mul_left]
      rfl

end

section
open Complex

section DirichletPerronVonMangoldt

theorem sum_inv_abs_sub_lower (x : ℕ) :
    (∑ n ∈ Finset.Ico 1 x,
      |(x : ℝ) - n|⁻¹) = (harmonic (x - 1) : ℝ) := by
  calc
    (∑ n ∈ Finset.Ico 1 x, |(x : ℝ) - n|⁻¹) =
        ∑ n ∈ Finset.Ico 1 x, (((x - n : ℕ) : ℝ))⁻¹ := by
      apply Finset.sum_congr rfl
      intro n hn
      have hnx := (Finset.mem_Ico.mp hn).2.le
      have hnonneg : (0 : ℝ) ≤ (x : ℝ) - n :=
        sub_nonneg.mpr (by exact_mod_cast hnx)
      rw [abs_of_nonneg hnonneg, Nat.cast_sub hnx]
    _ = ∑ k ∈ Finset.Ico 1 x, ((k : ℝ))⁻¹ := by
      simpa using Finset.sum_Ico_reflect
        (fun k : ℕ => ((k : ℝ))⁻¹) 1 (m := x) (n := x) (Nat.le_succ x)
    _ = (harmonic (x - 1) : ℝ) := by
      by_cases hx : x = 0
      · simp [hx]
      have hxid : (x - 1) + 1 = x := by omega
      simpa [hxid] using sum_Ico_inv_eq_harmonic (x - 1)

theorem sum_inv_abs_sub_upper (x : ℕ) :
    (∑ n ∈ Finset.Ico (x + 1) (2 * x),
      |(x : ℝ) - n|⁻¹) = (harmonic (x - 1) : ℝ) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [show x + 1 = 1 + x by omega, two_mul,
    ← Finset.sum_Ico_add (fun n : ℕ => |(x : ℝ) - n|⁻¹) 1 x x]
  have hxid : (x - 1) + 1 = x := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hx)
  simp [harmonic_eq_sum_Icc, ← Finset.Ico_add_one_right_eq_Icc, hxid]

theorem tsum_inv_abs_sub_ne_le
    (x : ℕ) :
    (∑' n : ℕ,
      if 0 < n ∧ (n : ℝ) < 2 * x ∧ n ≠ x then
        |(x : ℝ) - n|⁻¹ else 0) ≤
      2 * (harmonic x : ℝ) := by
  rw [tsum_eq_sum (s := Finset.Ico 1 (2 * x)) (by
    intro n hn
    have hnOut : n < 1 ∨ 2 * x ≤ n := by
      simp only [Finset.mem_Ico] at hn
      omega
    split_ifs with h
    · rcases hnOut with hnLow | hnHigh
      · omega
      · have hnHighReal : 2 * (x : ℝ) ≤ n := by
          exact_mod_cast hnHigh
        have hnot : ¬ (n : ℝ) < 2 * x := not_lt.mpr hnHighReal
        exact (hnot h.2.1).elim
    · rfl)]
  rw [← Finset.sum_filter]
  let S := (Finset.Ico 1 (2 * x)).filter fun n => n ≠ x
  have hfilter :
      (Finset.Ico 1 (2 * x)).filter
          (fun n : ℕ => 0 < n ∧ (n : ℝ) < 2 * x ∧ n ≠ x) = S := by
    ext n
    simp only [S, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · intro h
      exact ⟨h.1, h.2.2.2⟩
    · intro h
      have hnPos : 0 < n := by omega
      have hnUpper : (n : ℝ) < 2 * x := by exact_mod_cast h.1.2
      exact ⟨h.1, hnPos, hnUpper, h.2⟩
  have hsplit : S = Finset.Ico 1 x ∪ Finset.Ico (x + 1) (2 * x) := by
    ext n
    simp only [S, Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
    omega
  rw [hfilter, hsplit, Finset.sum_union]
  · rw [sum_inv_abs_sub_lower, sum_inv_abs_sub_upper]
    have hmono : (harmonic (x - 1) : ℝ) ≤ (harmonic x : ℝ) := by
      by_cases hx : x = 0
      · simp [hx]
      have hxid : x = (x - 1) + 1 := by omega
      have hharmonic :
          harmonic x = harmonic (x - 1) + ((x : ℚ))⁻¹ := by
        calc
          harmonic x = harmonic ((x - 1) + 1) := congrArg harmonic hxid
          _ = harmonic (x - 1) + (((x - 1 + 1 : ℕ) : ℚ))⁻¹ :=
            harmonic_succ (x - 1)
          _ = harmonic (x - 1) + ((x : ℚ))⁻¹ := by rw [← hxid]
      rw [hharmonic, Rat.cast_add]
      exact le_add_of_nonneg_right (by positivity)
    linarith
  · simp only [Finset.disjoint_left, Finset.mem_Ico]
    omega

theorem one_le_log_natCast_of_four_le
    {x : ℕ} (hx : 4 ≤ x) :
    (1 : ℝ) ≤ Real.log x := by
  have hlogTwo : (1 / 2 : ℝ) < Real.log 2 :=
    (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans
      Real.log_two_gt_d9
  calc
    (1 : ℝ) ≤ 2 * Real.log 2 := by linarith
    _ = Real.log 4 := Real.log_four_eq.symm
    _ ≤ Real.log (x : ℝ) := by
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hx)

theorem summable_dirichletPerronNearMass
    (a : ℕ → ℂ) (x : ℕ) (U : ℝ) :
    Summable fun n : ℕ => ‖a n‖ * dirichletPerronNearError x U n :=
  summable_perron_nearMass a x U

theorem summable_inv_abs_sub_ne (x : ℕ) :
    Summable fun n : ℕ =>
      if 0 < n ∧ (n : ℝ) < 2 * x ∧ n ≠ x then
        |(x : ℝ) - n|⁻¹ else 0 := by
  refine summable_of_ne_finset_zero (s := Finset.Ico 1 (2 * x)) ?_
  intro n hn
  rw [ite_eq_right]
  intro h
  apply hn
  exact Finset.mem_Ico.mpr ⟨h.1, by exact_mod_cast h.2.1⟩

theorem dirichletPerronCoefficientMass_twist_vonMangoldt_le
    {q : ℕ} (chi : DirichletCharacter ℂ q)
    {sigma : ℝ} (hsigma : 1 < sigma) :
    dirichletPerronCoefficientMass
        ((fun n : ℕ => chi n) *
          fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) sigma ≤
      ∑' n : ℕ,
        ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ sigma := by
  let f : ℕ → ℂ :=
    (fun n : ℕ => chi n) *
      fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  let g : ℕ → ℂ :=
    fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  have hf : LSeriesSummable f (sigma : ℂ) := by
    simpa [f] using
      DirichletCharacter.LSeriesSummable_twist_vonMangoldt chi hsigma
  have hg : LSeriesSummable g (sigma : ℂ) := by
    simpa [g] using
      ArithmeticFunction.LSeriesSummable_vonMangoldt hsigma
  have hcoeff (n : ℕ) : ‖f n‖ ≤ ‖g n‖ := by
    simp only [f, g, Pi.mul_apply, norm_mul]
    exact (mul_le_mul_of_nonneg_right
      (chi.norm_le_one (n : ZMod q)) (norm_nonneg _)).trans_eq
        (one_mul _)
  have hterm (n : ℕ) :
      ‖LSeries.term f (sigma : ℂ) n‖ ≤
        ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ sigma := by
    calc
      ‖LSeries.term f (sigma : ℂ) n‖ ≤
          ‖LSeries.term g (sigma : ℂ) n‖ :=
        LSeries.norm_term_le _ (hcoeff n)
      _ = ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ sigma := by
        rw [LSeries.norm_term_eq]
        by_cases hn : n = 0
        · simp [hn]
        · simp only [hn, ite_false, g, Complex.ofReal_re]
          rw [Complex.norm_of_nonneg
            ArithmeticFunction.vonMangoldt_nonneg]
  have hpositive : Summable fun n : ℕ =>
      ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ sigma := by
    exact hg.norm.congr fun n => by
      symm
      rw [LSeries.norm_term_eq]
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ite_false, g, Complex.ofReal_re]
        rw [Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact hf.norm.tsum_le_tsum hterm hpositive

end DirichletPerronVonMangoldt

theorem dirichletPerronNearMass_twist_vonMangoldt_le
    {q : ℕ} (chi : DirichletCharacter ℂ q)
    {x : ℕ} {U : ℝ} (hx : 4 ≤ x) (hU : 0 < U) :
    dirichletPerronNearMass
        ((fun n : ℕ => chi n) *
          fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) x U ≤
      32 * (x : ℝ) * Real.log x ^ 2 / U := by
  let a : ℕ → ℂ :=
    (fun n : ℕ => chi n) *
      fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  let r : ℕ → ℝ := fun n =>
    if 0 < n ∧ (n : ℝ) < 2 * x ∧ n ≠ x then
      |(x : ℝ) - n|⁻¹ else 0
  let K : ℝ := 4 * (x : ℝ) * Real.log x / U
  have hxPos : 0 < x := by omega
  have hxReal : (0 : ℝ) < x := by exact_mod_cast hxPos
  have hlogOne := one_le_log_natCast_of_four_le hx
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hpoint (n : ℕ) :
      ‖a n‖ * dirichletPerronNearError x U n ≤ K * r n := by
    rw [dirichletPerronNearError]
    split_ifs with hn
    · have hnPosReal : (0 : ℝ) < n := by exact_mod_cast hn.1
      have hnUpper : (n : ℝ) ≤ 2 * x := hn.2.2.1.le
      have hlogn : Real.log n ≤ Real.log (2 * (x : ℝ)) :=
        Real.log_le_log hnPosReal hnUpper
      have hlogTwoLe : Real.log 2 ≤ Real.log (x : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ x by omega))
      have hlogTwoX : Real.log (2 * (x : ℝ)) ≤
          2 * Real.log x := by
        rw [Real.log_mul (by norm_num) hxReal.ne']
        linarith
      have hcoeff : ‖a n‖ ≤ 2 * Real.log x := by
        calc
          ‖a n‖ = ‖chi n‖ * ArithmeticFunction.vonMangoldt n := by
            simp only [a, Pi.mul_apply, norm_mul]
            rw [Complex.norm_of_nonneg
              ArithmeticFunction.vonMangoldt_nonneg]
          _ ≤ ArithmeticFunction.vonMangoldt n := by
            simpa using mul_le_mul_of_nonneg_right
              (chi.norm_le_one (n : ZMod q))
              ArithmeticFunction.vonMangoldt_nonneg
          _ ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
          _ ≤ Real.log (2 * (x : ℝ)) := hlogn
          _ ≤ 2 * Real.log x := hlogTwoX
      have hcastNe : (x : ℝ) ≠ (n : ℝ) := by
        exact_mod_cast hn.2.2.2.symm
      have habs : 0 < |(x : ℝ) - n| :=
        abs_pos.mpr (sub_ne_zero.mpr hcastNe)
      have hnearNonneg :
          0 ≤ min 1 (2 * (x : ℝ) /
            (U * |(x : ℝ) - n|)) := by
        exact le_min (by norm_num)
          (div_nonneg (by positivity) (mul_nonneg hU.le habs.le))
      have hnear :
          min 1 (2 * (x : ℝ) /
              (U * |(x : ℝ) - n|)) ≤
            2 * (x : ℝ) / (U * |(x : ℝ) - n|) :=
        min_le_right _ _
      have hr : r n = |(x : ℝ) - n|⁻¹ := by
        dsimp [r]
        rw [ite_eq_left ⟨hn.1, hn.2.2.1, hn.2.2.2⟩]
      rw [hr]
      calc
        ‖a n‖ * min 1 (2 * (x : ℝ) /
            (U * |(x : ℝ) - n|)) ≤
            (2 * Real.log x) * min 1 (2 * (x : ℝ) /
              (U * |(x : ℝ) - n|)) :=
          mul_le_mul_of_nonneg_right hcoeff hnearNonneg
        _ ≤ (2 * Real.log x) *
            (2 * (x : ℝ) / (U * |(x : ℝ) - n|)) :=
          mul_le_mul_of_nonneg_left hnear (by positivity)
        _ = K * |(x : ℝ) - n|⁻¹ := by
          dsimp [K]
          field_simp [hU.ne', habs.ne']
          ring
    · simp only [mul_zero]
      exact mul_nonneg hK (by
        dsimp [r]
        split_ifs
        · positivity
        · rfl)
  have hleft := summable_dirichletPerronNearMass a x U
  have hright : Summable fun n : ℕ => K * r n :=
    (summable_inv_abs_sub_ne x).mul_left K
  have hrBound : (∑' n : ℕ, r n) ≤ 2 * (harmonic x : ℝ) := by
    simpa [r] using tsum_inv_abs_sub_ne_le x
  have hHarmonic : (harmonic x : ℝ) ≤ 2 * Real.log x := by
    have hraw : (harmonic x : ℝ) ≤ 1 + Real.log x :=
      harmonic_le_one_add_log x
    linarith
  change (∑' n : ℕ, ‖a n‖ * dirichletPerronNearError x U n) ≤ _
  calc
    (∑' n : ℕ, ‖a n‖ * dirichletPerronNearError x U n) ≤
        ∑' n : ℕ, K * r n :=
      hleft.tsum_le_tsum hpoint hright
    _ = K * ∑' n : ℕ, r n := tsum_mul_left
    _ ≤ K * (2 * (harmonic x : ℝ)) :=
      mul_le_mul_of_nonneg_left hrBound hK
    _ ≤ K * (4 * Real.log x) := by
      apply mul_le_mul_of_nonneg_left _ hK
      linarith
    _ = 16 * (x : ℝ) * Real.log x ^ 2 / U := by
      dsimp [K]
      ring
    _ ≤ 32 * (x : ℝ) * Real.log x ^ 2 / U := by
      have hbase : 0 ≤ (x : ℝ) * Real.log x ^ 2 / U := by positivity
      calc
        16 * (x : ℝ) * Real.log x ^ 2 / U =
            16 * ((x : ℝ) * Real.log x ^ 2 / U) := by ring
        _ ≤ 32 * ((x : ℝ) * Real.log x ^ 2 / U) :=
          mul_le_mul_of_nonneg_right (by norm_num) hbase
        _ = 32 * (x : ℝ) * Real.log x ^ 2 / U := by ring

theorem
    exists_nat_dirichletPerronCoefficientMass_twist_vonMangoldt_le :
    ∃ B : ℕ, 1 ≤ B ∧
      ∀ {q : ℕ} (chi : DirichletCharacter ℂ q)
        {x : ℕ}, 4 ≤ x →
          dirichletPerronCoefficientMass
              ((fun n : ℕ => chi n) *
                fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
              (1 + 1 / Real.log x) ≤
            B * Real.log x := by
  rcases exists_pos_vonMangoldt_tsum_lt_inv_sub_one_add with
    ⟨C, hC, hsource⟩
  let B : ℕ := ⌈C⌉₊ + 2
  refine ⟨B, by simp [B], ?_⟩
  intro q chi x hx
  have hxPos : 0 < x := by omega
  have hxReal : (0 : ℝ) < x := by exact_mod_cast hxPos
  have hlogTwo : (1 / 2 : ℝ) < Real.log 2 :=
    (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans
      Real.log_two_gt_d9
  have hlogStrict : (1 : ℝ) < Real.log x := by
    calc
      (1 : ℝ) < 2 * Real.log 2 := by linarith
      _ = Real.log 4 := Real.log_four_eq.symm
      _ ≤ Real.log (x : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hx)
  let sigma : ℝ := 1 + 1 / Real.log x
  have hsigmaOne : 1 < sigma := by
    dsimp [sigma]
    have : 0 < 1 / Real.log x := by positivity
    linarith
  have hsigmaTwo : sigma < 2 := by
    have hinv : 1 / Real.log x < 1 :=
      (div_lt_one (by linarith : 0 < Real.log x)).2 hlogStrict
    dsimp [sigma]
    linarith
  have hmass :=
    dirichletPerronCoefficientMass_twist_vonMangoldt_le chi hsigmaOne
  have hraw := hsource sigma hsigmaOne hsigmaTwo
  have hinverse : (sigma - 1)⁻¹ = Real.log x := by
    dsimp [sigma]
    field_simp [ne_of_gt (show 0 < Real.log x by linarith)]
    ring
  rw [hinverse] at hraw
  have hceil : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
  have hlogOne : (1 : ℝ) ≤ Real.log x := hlogStrict.le
  have hprod :
      0 ≤ ((⌈C⌉₊ : ℝ) + 1) * (Real.log x - 1) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hlogOne)
  change dirichletPerronCoefficientMass
      ((fun n : ℕ => chi n) *
        fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) sigma ≤ _
  calc
    dirichletPerronCoefficientMass
        ((fun n : ℕ => chi n) *
          fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) sigma ≤
        ∑' n : ℕ,
          ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ sigma := hmass
    _ ≤ Real.log x + C := hraw.le
    _ ≤ (B : ℝ) * Real.log x := by
      dsimp [B]
      push_cast
      nlinarith

end

section
open Complex Set
open scoped Interval

section DirichletModifiedPerron

noncomputable def twistVonMangoldt
    {q : ℕ} (chi : DirichletCharacter ℂ q) : ℕ → ℂ :=
  (fun n : ℕ => chi n) *
    fun n => (ArithmeticFunction.vonMangoldt n : ℂ)

theorem one_lt_perronAbscissa {x : ℝ} (hx : 1 < x) :
    1 < 1 + 1 / Real.log x := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  have : 0 < 1 / Real.log x := by positivity
  linarith

theorem dirichletPerronStarredSum_twistVonMangoldt_eq
    {q x : ℕ} (chi : DirichletCharacter ℂ q) (hx : 0 < x) :
    twistedChebyshevSum x q chi =
      dirichletPerronStarredSum (twistVonMangoldt chi) x +
        (1 / 2 : ℂ) * twistVonMangoldt chi x := by
  rw [twistedChebyshevSum, dirichletPerronStarredSum]
  rw [← Finset.Ico_add_one_right_eq_Icc]
  rw [Finset.sum_Ico_succ_top (Nat.one_le_iff_ne_zero.mpr hx.ne')]
  simp only [twistVonMangoldt, Pi.mul_apply]
  ring

@[simp]
theorem dirichletPerronStarredSum_twistVonMangoldt_one
    {q : ℕ} (chi : DirichletCharacter ℂ q) :
    dirichletPerronStarredSum (twistVonMangoldt chi) 1 = 0 := by
  simp [dirichletPerronStarredSum, twistVonMangoldt,
    ArithmeticFunction.vonMangoldt_apply_one]

@[simp]
theorem dirichletPerronNearMass_twistVonMangoldt_one
    {q : ℕ} (chi : DirichletCharacter ℂ q) (U : ℝ) :
    dirichletPerronNearMass (twistVonMangoldt chi) 1 U = 0 := by
  calc
    _ = ∑' _ : ℕ, (0 : ℝ) := tsum_congr fun n => by
      rw [dirichletPerronNearError]
      split_ifs with h
      · norm_num at h
        have hn : n ≤ 1 := by exact_mod_cast h.2.2.1
        omega
      · simp
    _ = 0 := tsum_zero

theorem rpow_perronAbscissa_le_three_mul
    {x : ℝ} (hx : 1 < x) :
    x ^ (1 + 1 / Real.log x) ≤ 3 * x := by
  have hxPos : 0 < x := zero_lt_one.trans hx
  have hxNe : x ≠ 1 := hx.ne'
  rw [Real.rpow_add hxPos, Real.rpow_one, one_div,
    Real.rpow_inv_log hxPos hxNe]
  nlinarith [Real.exp_one_lt_three]

theorem norm_half_twistVonMangoldt_le_log
    {q x : ℕ} (chi : DirichletCharacter ℂ q) :
    ‖(1 / 2 : ℂ) * twistVonMangoldt chi x‖ ≤ Real.log x := by
  have hcoeff : ‖twistVonMangoldt chi x‖ ≤
      ArithmeticFunction.vonMangoldt x := by
    simp only [twistVonMangoldt, Pi.mul_apply, norm_mul]
    rw [Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    simpa using mul_le_mul_of_nonneg_right
      (chi.norm_le_one (x : ZMod q))
      ArithmeticFunction.vonMangoldt_nonneg
  calc
    ‖(1 / 2 : ℂ) * twistVonMangoldt chi x‖ =
        (1 / 2 : ℝ) * ‖twistVonMangoldt chi x‖ := by
      rw [norm_mul, norm_div, norm_one]
      norm_num
    _ ≤ ArithmeticFunction.vonMangoldt x := by
      have hv : 0 ≤ ArithmeticFunction.vonMangoldt x :=
        ArithmeticFunction.vonMangoldt_nonneg
      calc
        (1 / 2 : ℝ) * ‖twistVonMangoldt chi x‖ ≤
            (1 / 2 : ℝ) * ArithmeticFunction.vonMangoldt x :=
          mul_le_mul_of_nonneg_left hcoeff (by norm_num)
        _ ≤ ArithmeticFunction.vonMangoldt x := by nlinarith
    _ ≤ Real.log x := ArithmeticFunction.vonMangoldt_le_log

end DirichletModifiedPerron

theorem
    dirichletExplicitFormulaNormalizedRightEdge_eq_rawPerron_sub_baseOne
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    {x U : ℝ} (hx : 1 < x) :
    dirichletExplicitFormulaNormalizedRightEdge chi x U =
      dirichletPerronIntegral
          ((fun n : ℕ => chi n) *
            fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
          x (1 + 1 / Real.log x) U -
        dirichletPerronIntegral
          ((fun n : ℕ => chi n) *
            fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
          1 (1 + 1 / Real.log x) U := by
  let alpha : ℝ := 1 + 1 / Real.log x
  let a : ℕ → ℂ := twistVonMangoldt chi
  have hxPos : 0 < x := zero_lt_one.trans hx
  have halphaOne : 1 < alpha := one_lt_perronAbscissa hx
  have halpha : 0 < alpha := zero_lt_one.trans halphaOne
  have hsum : LSeriesSummable a (alpha : ℂ) := by
    simpa [a, twistVonMangoldt] using
      DirichletCharacter.LSeriesSummable_twist_vonMangoldt chi halphaOne
  have hpoint (t : ℝ) :
      dirichletExplicitFormulaIntegrand chi x
          ((alpha : ℂ) + t * I) =
        LSeries a ((alpha : ℂ) + t * I) *
            (x : ℂ) ^ ((alpha : ℂ) + t * I) /
              ((alpha : ℂ) + t * I) -
          LSeries a ((alpha : ℂ) + t * I) *
            (1 : ℂ) ^ ((alpha : ℂ) + t * I) /
              ((alpha : ℂ) + t * I) := by
    let s : ℂ := (alpha : ℂ) + t * I
    have hsRe : s.re = alpha := by simp [s]
    have hs : 1 < s.re := by simpa [hsRe] using halphaOne
    have hsNe : s ≠ 0 := by
      intro hsZero
      have hre := congrArg Complex.re hsZero
      simp [s] at hre
      linarith
    have hlogDeriv :
        -logDeriv (DirichletCharacter.LFunction chi) s = LSeries a s := by
      rw [neg_logDeriv_LFunction_eq_LSeries chi hs,
        logDeriv_apply, ← neg_div,
        ← DirichletCharacter.LSeries_twist_vonMangoldt_eq chi hs]
      rfl
    rw [dirichletExplicitFormulaIntegrand, hlogDeriv,
      dirichletExplicitFormulaKernel_eq_cpow_sub_one_div hxPos hsNe]
    dsimp [a, s]
    simp only [one_cpow]
    ring
  have hxInt := intervalIntegrable_dirichletPerronLSeriesIntegrand
    (U := U) hsum hxPos halpha
  have hOneInt := intervalIntegrable_dirichletPerronLSeriesIntegrand
    (U := U) hsum (by norm_num : (0 : ℝ) < 1) halpha
  have hOneInt' : IntervalIntegrable
      (fun t : ℝ =>
        LSeries a ((alpha : ℂ) + t * I) *
          (1 : ℂ) ^ ((alpha : ℂ) + t * I) /
            ((alpha : ℂ) + t * I)) volume (-U) U := by
    simpa using hOneInt
  have hintegral :
      (∫ t in -U..U,
        dirichletExplicitFormulaIntegrand chi x
          ((alpha : ℂ) + t * I)) =
        (∫ t in -U..U,
          LSeries a ((alpha : ℂ) + t * I) *
            (x : ℂ) ^ ((alpha : ℂ) + t * I) /
              ((alpha : ℂ) + t * I)) -
        ∫ t in -U..U,
          LSeries a ((alpha : ℂ) + t * I) *
            (1 : ℂ) ^ ((alpha : ℂ) + t * I) /
              ((alpha : ℂ) + t * I) := by
    rw [← intervalIntegral.integral_sub hxInt hOneInt']
    exact intervalIntegral.integral_congr fun t _ => hpoint t
  rw [dirichletExplicitFormulaNormalizedRightEdge,
    dirichletPerronIntegral, dirichletPerronIntegral]
  change (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
        (∫ t in -U..U,
          dirichletExplicitFormulaIntegrand chi x
            ((alpha : ℂ) + t * I)) =
      (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
          (∫ t in -U..U,
            LSeries a ((alpha : ℂ) + t * I) *
              (x : ℂ) ^ ((alpha : ℂ) + t * I) /
                ((alpha : ℂ) + t * I)) -
        (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
          (∫ t in -U..U,
            LSeries a ((alpha : ℂ) + t * I) *
              (1 : ℂ) ^ ((alpha : ℂ) + t * I) /
                ((alpha : ℂ) + t * I))
  rw [hintegral]
  ring

theorem
    exists_nat_norm_twistedChebyshevSum_sub_dirichletExplicitFormulaNormalizedRightEdge_le_raw :
    ∃ P : ℕ, 1 ≤ P ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q)
        (x : ℕ) (U : ℝ),
          4 ≤ x → 2 ≤ U →
            ‖twistedChebyshevSum x q chi -
              dirichletExplicitFormulaNormalizedRightEdge chi x U‖ ≤
              P * ((x : ℝ) * Real.log x ^ 2 / U + Real.log x) := by
  rcases exists_nat_dirichletPerronCoefficientMass_twist_vonMangoldt_le with
    ⟨B, hB, hmass⟩
  let P : ℕ := 128 * (B + 1)
  refine ⟨P, by dsimp [P]; omega, ?_⟩
  intro q _ chi x U hx hU
  let a : ℕ → ℂ := twistVonMangoldt chi
  let alpha : ℝ := 1 + 1 / Real.log x
  let A : ℝ := (x : ℝ) * Real.log x ^ 2 / U
  let L : ℝ := Real.log x
  have hxPos : 0 < x := by omega
  have hxReal : (0 : ℝ) < x := by exact_mod_cast hxPos
  have hxOne : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hlogOne : (1 : ℝ) ≤ L := by
    dsimp [L]
    have hlogTwo : (1 / 2 : ℝ) < Real.log 2 :=
      (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans
        Real.log_two_gt_d9
    calc
      (1 : ℝ) ≤ 2 * Real.log 2 := by linarith
      _ = Real.log 4 := Real.log_four_eq.symm
      _ ≤ Real.log (x : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hx)
  have hlogPos : 0 < L := zero_lt_one.trans_le hlogOne
  have halphaOne : 1 < alpha := by
    dsimp [alpha, L] at *
    have : 0 < 1 / Real.log x := by positivity
    linarith
  have halpha : 0 < alpha := zero_lt_one.trans halphaOne
  have halphaTwo : alpha ≤ 2 := by
    dsimp [alpha, L] at *
    have hinv : 1 / Real.log x ≤ 1 :=
      (div_le_one hlogPos).2 hlogOne
    linarith
  have hUPos : 0 < U := zero_lt_two.trans_le hU
  have hsum : LSeriesSummable a (alpha : ℂ) := by
    simpa [a, twistVonMangoldt] using
      DirichletCharacter.LSeriesSummable_twist_vonMangoldt chi halphaOne
  have hmassBound : dirichletPerronCoefficientMass a alpha ≤ B * L := by
    simpa [a, alpha, L, twistVonMangoldt] using hmass chi hx
  have hmassNonneg : 0 ≤ dirichletPerronCoefficientMass a alpha :=
    tsum_nonneg fun _ => norm_nonneg _
  have hnearBound : dirichletPerronNearMass a x U ≤ 32 * A := by
    have hnear :=
      dirichletPerronNearMass_twist_vonMangoldt_le chi hx hUPos
    change dirichletPerronNearMass a x U ≤ 32 * A
    calc
      dirichletPerronNearMass a x U ≤
          32 * (x : ℝ) * Real.log x ^ 2 / U := by
        simpa [a, twistVonMangoldt] using hnear
      _ = 32 * A := by dsimp [A]; ring
  have hxPerron := norm_dirichletPerronStarredSum_sub_integral_le
    hsum hxPos halpha halphaTwo hUPos
  have hxPow : (x : ℝ) ^ alpha ≤ 3 * x := by
    simpa [alpha] using rpow_perronAbscissa_le_three_mul hxOne
  have hfactor : 32 * (x : ℝ) ^ alpha / U ≤ 96 * x / U := by
    exact div_le_div_of_nonneg_right
      (by nlinarith [hxPow]) hUPos.le
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hmassTerm :
      (32 * (x : ℝ) ^ alpha / U) *
          dirichletPerronCoefficientMass a alpha ≤
        96 * B * A := by
    calc
      (32 * (x : ℝ) ^ alpha / U) *
          dirichletPerronCoefficientMass a alpha ≤
          (96 * (x : ℝ) / U) * (B * L) :=
        mul_le_mul hfactor hmassBound hmassNonneg (by positivity)
      _ = 96 * B * ((x : ℝ) * L / U) := by ring
      _ ≤ 96 * B * ((x : ℝ) * L ^ 2 / U) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLsq hxReal.le) hUPos.le
      _ = 96 * B * A := by rfl
  have hxError :
      ‖dirichletPerronStarredSum a x -
          dirichletPerronIntegral a x alpha U‖ ≤
        (32 + 96 * B) * A := by
    exact hxPerron.trans <| calc
      dirichletPerronNearMass a x U +
          (32 * (x : ℝ) ^ alpha / U) *
            dirichletPerronCoefficientMass a alpha ≤
          32 * A + 96 * B * A := add_le_add hnearBound hmassTerm
      _ = (32 + 96 * B) * A := by ring
  have hbasePerron := norm_dirichletPerronStarredSum_sub_integral_le
    (x := 1) hsum one_pos halpha halphaTwo hUPos
  have hbaseError :
      ‖dirichletPerronIntegral a 1 alpha U‖ ≤ 16 * B * L := by
    have hfactorOne : (32 : ℝ) / U ≤ 16 := by
      rw [div_le_iff₀ hUPos]
      nlinarith
    have hraw :
        ‖dirichletPerronIntegral a 1 alpha U‖ ≤
          (32 / U) * dirichletPerronCoefficientMass a alpha := by
      simpa [a, Real.one_rpow] using hbasePerron
    exact hraw.trans <| calc
      (32 / U) * dirichletPerronCoefficientMass a alpha ≤
          16 * (B * L) :=
        mul_le_mul hfactorOne hmassBound hmassNonneg (by norm_num)
      _ = 16 * B * L := by ring
  have hstar := dirichletPerronStarredSum_twistVonMangoldt_eq chi hxPos
  have hright :=
    dirichletExplicitFormulaNormalizedRightEdge_eq_rawPerron_sub_baseOne
      (U := U) chi hxOne
  have hendpoint := norm_half_twistVonMangoldt_le_log (x := x) chi
  have hdecomp :
      twistedChebyshevSum x q chi -
          dirichletExplicitFormulaNormalizedRightEdge chi x U =
        (1 / 2 : ℂ) * a x +
          (dirichletPerronStarredSum a x -
            dirichletPerronIntegral a x alpha U) +
          dirichletPerronIntegral a 1 alpha U := by
    rw [hright, hstar]
    dsimp [a, alpha, twistVonMangoldt]
    ring
  have hA : 0 ≤ A := by dsimp [A, L]; positivity
  have hcoeffA : (32 : ℝ) + 96 * B ≤ P := by
    dsimp [P]
    push_cast
    nlinarith [show (1 : ℝ) ≤ B by exact_mod_cast hB]
  have hcoeffL : (1 : ℝ) + 16 * B ≤ P := by
    dsimp [P]
    push_cast
    nlinarith [show (1 : ℝ) ≤ B by exact_mod_cast hB]
  rw [hdecomp]
  calc
    ‖(1 / 2 : ℂ) * a x +
        (dirichletPerronStarredSum a x -
          dirichletPerronIntegral a x alpha U) +
        dirichletPerronIntegral a 1 alpha U‖ ≤
      ‖(1 / 2 : ℂ) * a x‖ +
        ‖dirichletPerronStarredSum a x -
          dirichletPerronIntegral a x alpha U‖ +
        ‖dirichletPerronIntegral a 1 alpha U‖ :=
      (norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) (le_refl _))
    _ ≤ L + (32 + 96 * B) * A + 16 * B * L :=
      (add_le_add) (add_le_add (by simpa [a, L] using hendpoint) hxError)
        hbaseError
    _ = (32 + 96 * B) * A + (1 + 16 * B) * L := by ring
    _ ≤ P * A + P * L :=
      (add_le_add) (mul_le_mul_of_nonneg_right hcoeffA hA)
        (mul_le_mul_of_nonneg_right hcoeffL hlogPos.le)
    _ = (P : ℝ) *
        ((x : ℝ) * Real.log x ^ 2 / U + Real.log x) := by
      dsimp [A, L]
      ring

theorem
    exists_nat_norm_twistedChebyshevSum_sub_dirichletExplicitFormulaNormalizedRightEdge_le :
    ∃ P : ℕ, 1 ≤ P ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q)
        (x : ℕ) (T U : ℝ),
          4 ≤ x → 2 ≤ T → T ≤ x → U ∈ Set.Icc T (T + 1) →
            ‖twistedChebyshevSum x q chi -
              dirichletExplicitFormulaNormalizedRightEdge chi x U‖ ≤
              P * dirichletExplicitFormulaErrorScale x q T := by
  rcases
      exists_nat_norm_twistedChebyshevSum_sub_dirichletExplicitFormulaNormalizedRightEdge_le_raw
    with ⟨P, hP, hraw⟩
  refine ⟨2 * P, by omega, ?_⟩
  intro q _ chi x T U hx hT hTx hU
  have hUtwo : 2 ≤ U := hT.trans hU.1
  have hrawBound := hraw q chi x U hx hUtwo
  have hxPos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hTPos : 0 < T := zero_lt_two.trans_le hT
  have hUPos : 0 < U := hTPos.trans_le hU.1
  have hqOne : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hxProduct : (x : ℝ) ≤ (x : ℝ) * q := by
    simpa using mul_le_mul_of_nonneg_left hqOne hxPos.le
  have hlog : Real.log x ≤ Real.log ((x : ℝ) * q) :=
    Real.log_le_log hxPos hxProduct
  have hlogOne : (1 : ℝ) ≤ Real.log x := by
    have hlogTwo : (1 / 2 : ℝ) < Real.log 2 :=
      (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans
        Real.log_two_gt_d9
    calc
      (1 : ℝ) ≤ 2 * Real.log 2 := by linarith
      _ = Real.log 4 := Real.log_four_eq.symm
      _ ≤ Real.log (x : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hx)
  have hlogProductOne :
      (1 : ℝ) ≤ Real.log ((x : ℝ) * q) := hlogOne.trans hlog
  have hlogSq : Real.log x ^ 2 ≤
      Real.log ((x : ℝ) * q) ^ 2 := by
    nlinarith
  let E : ℝ := dirichletExplicitFormulaErrorScale x q T
  have hE : 0 ≤ E := by
    dsimp [E, dirichletExplicitFormulaErrorScale]
    positivity
  have hreciprocal :
      (x : ℝ) * Real.log x ^ 2 / U ≤ E := by
    calc
      (x : ℝ) * Real.log x ^ 2 / U ≤
          (x : ℝ) * Real.log x ^ 2 / T :=
        div_le_div_of_nonneg_left (by positivity) hTPos hU.1
      _ ≤ (x : ℝ) * Real.log ((x : ℝ) * q) ^ 2 / T :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlogSq hxPos.le) hTPos.le
      _ = E := by rfl
  have hstandalone : Real.log x ≤ E := by
    have hxT : (1 : ℝ) ≤ (x : ℝ) / T :=
      (le_div_iff₀ hTPos).2 (by simpa using hTx)
    have hlogLeSquare : Real.log x ≤
        Real.log ((x : ℝ) * q) ^ 2 := by
      nlinarith
    calc
      Real.log x ≤ Real.log ((x : ℝ) * q) ^ 2 := hlogLeSquare
      _ = 1 * Real.log ((x : ℝ) * q) ^ 2 := by ring
      _ ≤ ((x : ℝ) / T) *
          Real.log ((x : ℝ) * q) ^ 2 :=
        mul_le_mul_of_nonneg_right hxT (sq_nonneg _)
      _ = E := by
        dsimp [E, dirichletExplicitFormulaErrorScale]
        ring
  exact hrawBound.trans <| calc
    (P : ℝ) *
        ((x : ℝ) * Real.log x ^ 2 / U + Real.log x) ≤
        (P : ℝ) * (E + E) :=
      mul_le_mul_of_nonneg_left (add_le_add hreciprocal hstandalone)
        (by positivity)
    _ = ((2 * P : ℕ) : ℝ) * E := by
      push_cast
      ring

end

section
open Complex Set

theorem
  exists_nat_norm_twistedChebyshevSum_sub_dirichletExplicitFormulaMainZeroTerms_le_of_isPrimitive :
    ∃ K : ℕ, 1 ≤ K ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ T : ℝ, 2 ≤ T →
            ∀ x : ℕ, 4 ≤ x → T ≤ (x : ℝ) →
              ‖twistedChebyshevSum x q chi -
                  dirichletExplicitFormulaMainZeroTerms chi (x : ℝ) T‖ ≤
                (K : ℝ) *
                  dirichletExplicitFormulaErrorScale (x : ℝ) q T := by
  obtain ⟨A, hA, C, hC, hcontour⟩ :=
    exists_nat_norm_dirichletExplicitFormulaNormalizedRightEdge_sub_mainZeroTerms_le
  obtain ⟨P, hP, hperron⟩ :=
    exists_nat_norm_twistedChebyshevSum_sub_dirichletExplicitFormulaNormalizedRightEdge_le
  let K : ℕ := P + 1700 * A * C
  refine ⟨K, by dsimp [K]; omega, ?_⟩
  intro q _ chi hchi T hT
  obtain ⟨U, hU, _, hcontourU⟩ := hcontour q chi hchi T hT
  intro x hx hTx
  have hperronU := hperron q chi x T U hx hT hTx hU
  have hcontourX := hcontourU (x : ℝ) hTx
  let E : ℝ := dirichletExplicitFormulaErrorScale (x : ℝ) q T
  calc
    ‖twistedChebyshevSum x q chi -
          dirichletExplicitFormulaMainZeroTerms chi (x : ℝ) T‖ =
        ‖(twistedChebyshevSum x q chi -
            dirichletExplicitFormulaNormalizedRightEdge chi (x : ℝ) U) +
          (dirichletExplicitFormulaNormalizedRightEdge chi (x : ℝ) U -
            dirichletExplicitFormulaMainZeroTerms chi (x : ℝ) T)‖ := by
      congr 1
      ring
    _ ≤ ‖twistedChebyshevSum x q chi -
            dirichletExplicitFormulaNormalizedRightEdge chi (x : ℝ) U‖ +
          ‖dirichletExplicitFormulaNormalizedRightEdge chi (x : ℝ) U -
            dirichletExplicitFormulaMainZeroTerms chi (x : ℝ) T‖ :=
      norm_add_le _ _
    _ ≤ (P : ℝ) * E + 1700 * (A : ℝ) * C * E :=
      (add_le_add) hperronU hcontourX
    _ = (K : ℝ) *
        dirichletExplicitFormulaErrorScale (x : ℝ) q T := by
      dsimp [K, E]
      push_cast
      ring

theorem norm_dirichletExplicitFormulaKernel_le_rpow_mul_log
    {x : ℝ} (hx : 1 ≤ x) {rho : ℂ} (hrho : 0 ≤ rho.re) :
    ‖dirichletExplicitFormulaKernel x rho‖ ≤
      x ^ rho.re * Real.log x := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  by_cases hrhozero : rho = 0
  · subst rho
    simp [dirichletExplicitFormulaKernel_zero, abs_of_nonneg hlog]
  let L : ℂ := (Real.log x : ℂ)
  let f : ℂ → ℂ := fun z => NormedSpace.exp (z • L)
  let C : ℝ := x ^ rho.re * Real.log x
  have hderiv : ∀ z ∈ segment ℝ (0 : ℂ) rho,
      HasDerivWithinAt f (NormedSpace.exp (z • L) * L)
        (segment ℝ (0 : ℂ) rho) z := by
    intro z hz
    exact (hasDerivAt_exp_smul_const L z).hasDerivWithinAt
  have hbound : ∀ z ∈ segment ℝ (0 : ℂ) rho,
      ‖NormedSpace.exp (z • L) * L‖ ≤ C := by
    intro z hz
    rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
    have hbOne : b ≤ 1 := by linarith
    have hre : (a • (0 : ℂ) + b • rho).re ≤ rho.re := by
      simp only [smul_zero, zero_add, Complex.smul_re, smul_eq_mul]
      nlinarith
    have hre' : (0 + (b : ℂ) * rho).re ≤ rho.re := by
      simpa [smul_eq_mul] using hre
    have hexp :
        ‖NormedSpace.exp ((a • (0 : ℂ) + b • rho) • L)‖ ≤
          x ^ rho.re := by
      rw [← Complex.exp_eq_exp_ℂ, Complex.norm_exp]
      rw [Real.rpow_def_of_pos hxpos]
      apply Real.exp_le_exp.mpr
      dsimp [L]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      calc
        (0 + (b : ℂ) * rho).re * Real.log x ≤
            rho.re * Real.log x :=
          mul_le_mul_of_nonneg_right hre' hlog
        _ = Real.log x * rho.re := mul_comm _ _
    rw [norm_mul]
    have hnormL : ‖L‖ = Real.log x := by
      simp [L, abs_of_nonneg hlog]
    rw [hnormL]
    exact mul_le_mul_of_nonneg_right hexp hlog
  have hmv :=
    (convex_segment (0 : ℂ) rho).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hbound
      (left_mem_segment ℝ (0 : ℂ) rho)
      (right_mem_segment ℝ (0 : ℂ) rho)
  have hmul := mul_dirichletExplicitFormulaKernel x rho
  have hnormrho : 0 < ‖rho‖ := norm_pos_iff.mpr hrhozero
  have hnum :
      ‖Complex.exp (rho * (Real.log x : ℂ)) - 1‖ ≤ C * ‖rho‖ := by
    simpa [f, L, C, Complex.exp_eq_exp_ℂ, smul_eq_mul] using hmv
  calc
    ‖dirichletExplicitFormulaKernel x rho‖ =
        ‖Complex.exp (rho * (Real.log x : ℂ)) - 1‖ / ‖rho‖ := by
      rw [← hmul, norm_mul, mul_div_cancel_left₀ _ hnormrho.ne']
    _ ≤ (C * ‖rho‖) / ‖rho‖ :=
      div_le_div_of_nonneg_right hnum hnormrho.le
    _ = x ^ rho.re * Real.log x := by
      rw [mul_div_cancel_right₀ C hnormrho.ne']

end

section
open Complex

section DirichletExplicitFormula
local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi

end DirichletExplicitFormula
end

section
open Complex

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
theorem dirichletExplicitFormulaMainZeroTerms_eq_inducingPrimitive
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (x T : ℝ) :
    dirichletExplicitFormulaMainZeroTerms chi x T =
      dirichletExplicitFormulaMainZeroTerms
        chi.primitiveCharacter x T := by
  classical
  have hprincipal : chi = 1 ↔ chi.primitiveCharacter = 1 := by
    constructor
    · intro hchi
      subst chi
      exact DirichletCharacter.primitiveCharacter_one
    · intro hprimitive
      rw [← chi.changeLevel_primitiveCharacter]
      exact (DirichletCharacter.changeLevel_eq_one_iff
        chi.conductor_dvd_level).2 hprimitive
  rw [dirichletExplicitFormulaMainZeroTerms,
    dirichletExplicitFormulaMainZeroTerms,
    dirichletNontrivialZeroKernelSum_eq_inducingPrimitive chi x T]
  congr 1
  by_cases hchi : chi = 1
  · rw [ite_eq_left hchi, ite_eq_left (hprincipal.mp hchi)]
  · rw [ite_eq_right hchi, ite_eq_right (mt hprincipal.mpr hchi)]

theorem
    exists_nat_norm_twistedChebyshevSum_sub_dirichletExplicitFormulaMainZeroTerms_le :
    ∃ K : ℕ, 1 ≤ K ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q),
          ∀ T : ℝ, 2 ≤ T →
            ∀ x : ℕ, 4 ≤ x → T ≤ (x : ℝ) →
              ‖twistedChebyshevSum x q chi -
                  dirichletExplicitFormulaMainZeroTerms chi (x : ℝ) T‖ ≤
                (K : ℝ) *
                  dirichletExplicitFormulaErrorScale (x : ℝ) q T := by
  obtain ⟨P, hP, hprimitive⟩ :=
    exists_nat_norm_twistedChebyshevSum_sub_dirichletExplicitFormulaMainZeroTerms_le_of_isPrimitive
  let K : ℕ := P + 1
  refine ⟨K, by dsimp [K]; omega, ?_⟩
  intro q _ chi T hT x hx hTx
  have hTpos : 0 < T := zero_lt_two.trans_le hT
  have hxposNat : 0 < x := by omega
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hxposNat
  have hxone : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hqoneNat : 1 ≤ q := NeZero.pos q
  have hqone : (1 : ℝ) ≤ q := by exact_mod_cast hqoneNat
  have hdposNat : 0 < chi.conductor :=
    Nat.pos_of_ne_zero chi.conductor_ne_zero
  have hdone : (1 : ℝ) ≤ chi.conductor := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr chi.conductor_ne_zero)
  have hdqNat : chi.conductor ≤ q :=
    Nat.le_of_dvd (NeZero.pos q) chi.conductor_dvd_level
  have hdq : (chi.conductor : ℝ) ≤ q := by exact_mod_cast hdqNat
  have hproduct :
      (x : ℝ) * chi.conductor ≤ (x : ℝ) * q :=
    mul_le_mul_of_nonneg_left hdq hxpos.le
  have hlogProduct :
      Real.log ((x : ℝ) * chi.conductor) ≤
        Real.log ((x : ℝ) * q) :=
    Real.log_le_log
      (mul_pos hxpos (by exact_mod_cast hdposNat)) hproduct
  have hlogConductor :
      0 ≤ Real.log ((x : ℝ) * chi.conductor) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hxone hdone)
  have hlogLevel : 0 ≤ Real.log ((x : ℝ) * q) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hxone hqone)
  have hlogSquare :
      Real.log ((x : ℝ) * chi.conductor) ^ 2 ≤
        Real.log ((x : ℝ) * q) ^ 2 :=
    (sq_le_sq₀ hlogConductor hlogLevel).2 hlogProduct
  have hscale :
      dirichletExplicitFormulaErrorScale (x : ℝ) chi.conductor T ≤
        dirichletExplicitFormulaErrorScale (x : ℝ) q T := by
    rw [dirichletExplicitFormulaErrorScale,
      dirichletExplicitFormulaErrorScale]
    apply (div_le_div_iff_of_pos_right hTpos).2
    exact mul_le_mul_of_nonneg_left hlogSquare hxpos.le
  have hxdiv : (1 : ℝ) ≤ (x : ℝ) / T :=
    (le_div_iff₀ hTpos).2 (by simpa using hTx)
  have hcorrectionScale :
      Real.log ((q * x : ℕ) : ℝ) ^ 2 ≤
        dirichletExplicitFormulaErrorScale (x : ℝ) q T := by
    calc
      Real.log ((q * x : ℕ) : ℝ) ^ 2 =
          Real.log ((x : ℝ) * q) ^ 2 := by
        rw [Nat.cast_mul, mul_comm]
      _ ≤ Real.log ((x : ℝ) * q) ^ 2 * ((x : ℝ) / T) := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hxdiv
            (sq_nonneg (Real.log ((x : ℝ) * q)))
      _ = dirichletExplicitFormulaErrorScale (x : ℝ) q T := by
        rw [dirichletExplicitFormulaErrorScale]
        ring
  have hcorrection :
      ‖twistedChebyshevSum x q chi -
          twistedChebyshevSum x chi.conductor chi.primitiveCharacter‖ ≤
        Real.log ((q * x : ℕ) : ℝ) ^ 2 := by
    simpa only [norm_sub_rev] using
      norm_primitiveTwistedChebyshevSum_sub_le_log_mul_sq
        (x := x) chi (by omega) hqoneNat
  have hprimitiveBound :=
    hprimitive chi.conductor chi.primitiveCharacter
      chi.primitiveCharacter_isPrimitive T hT x hx hTx
  have hmain :=
    dirichletExplicitFormulaMainZeroTerms_eq_inducingPrimitive
      chi (x : ℝ) T
  calc
    ‖twistedChebyshevSum x q chi -
          dirichletExplicitFormulaMainZeroTerms chi (x : ℝ) T‖ =
        ‖(twistedChebyshevSum x q chi -
            twistedChebyshevSum x chi.conductor chi.primitiveCharacter) +
          (twistedChebyshevSum x chi.conductor chi.primitiveCharacter -
            dirichletExplicitFormulaMainZeroTerms
              chi.primitiveCharacter (x : ℝ) T)‖ := by
      rw [hmain]
      congr 1
      ring
    _ ≤ ‖twistedChebyshevSum x q chi -
            twistedChebyshevSum x chi.conductor chi.primitiveCharacter‖ +
          ‖twistedChebyshevSum x chi.conductor chi.primitiveCharacter -
            dirichletExplicitFormulaMainZeroTerms
              chi.primitiveCharacter (x : ℝ) T‖ :=
      norm_add_le _ _
    _ ≤ Real.log ((q * x : ℕ) : ℝ) ^ 2 +
          (P : ℝ) *
            dirichletExplicitFormulaErrorScale
              (x : ℝ) chi.conductor T :=
      (add_le_add) hcorrection hprimitiveBound
    _ ≤ dirichletExplicitFormulaErrorScale (x : ℝ) q T +
          (P : ℝ) * dirichletExplicitFormulaErrorScale (x : ℝ) q T :=
      (add_le_add) hcorrectionScale
        (mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg P))
    _ = (K : ℝ) *
        dirichletExplicitFormulaErrorScale (x : ℝ) q T := by
      dsimp [K]
      push_cast
      ring

end

section
open Complex

end

section
open Complex

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
theorem exists_nat_nonprincipalNontrivialLFunctionZero_re_lt_of_sq_ne_one :
    ∃ M : ℕ, 2 ≤ M ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q) (rho : ℂ),
          chi ^ 2 ≠ 1 →
            (chi ≠ 1 ∧
              DirichletCharacter.completedLFunction chi.primitiveCharacter rho = 0) →
              rho.re <
                1 - 1 / ((M : ℝ) ^ 2 *
                  Real.log ((q : ℝ) * (|rho.im| + 2))) := by
  obtain ⟨A, hA, hselected⟩ :=
    exists_nat_selectedNonprincipalNontrivialZeros_sum_sub_le_re_logDeriv_LFunction
  obtain ⟨C, hC, hzeta⟩ :=
    exists_pos_neg_logDeriv_riemannZeta_re_lt_inv_sub_one_add
  let K : ℝ := (16 * (A : ℝ) + 3) / 3
  have hKpos : 0 < K := by
    dsimp [K]
    positivity
  have hlogTwo : 0 < Real.log 2 := Real.log_pos one_lt_two
  let B : ℝ := max 2
    (max (1 / Real.log 2) (4 + 6 * K + 3 * C / Real.log 2))
  obtain ⟨M, hM⟩ := exists_nat_gt B
  let m : ℝ := M
  have hMtwoReal : (2 : ℝ) < m := by
    dsimp [m]
    exact (le_max_left 2
      (max (1 / Real.log 2)
        (4 + 6 * K + 3 * C / Real.log 2))).trans_lt (by simpa [B] using hM)
  have hMtwo : 2 ≤ M := by
    have hcast : (2 : ℝ) ≤ (M : ℝ) := by
      simpa [m] using hMtwoReal.le
    exact_mod_cast hcast
  have hMinvLog : 1 / Real.log 2 < m := by
    dsimp [m]
    have hle :
        1 / Real.log 2 ≤ B :=
      (le_max_left (1 / Real.log 2)
        (4 + 6 * K + 3 * C / Real.log 2)).trans
          (le_max_right 2 _)
    exact hle.trans_lt hM
  have hMthreshold :
      4 + 6 * K + 3 * C / Real.log 2 < m := by
    dsimp [m]
    have hle :
        4 + 6 * K + 3 * C / Real.log 2 ≤ B :=
      (le_max_right (1 / Real.log 2)
        (4 + 6 * K + 3 * C / Real.log 2)).trans
          (le_max_right 2 _)
    exact hle.trans_lt hM
  have hmLogTwo : 1 < m * Real.log 2 := by
    calc
      1 = (1 / Real.log 2) * Real.log 2 := by
        field_simp
      _ < m * Real.log 2 :=
        mul_lt_mul_of_pos_right hMinvLog hlogTwo
  have hcoefficient :
      3 * C / Real.log 2 < m - 4 - 6 * K := by
    linarith
  refine ⟨M, hMtwo, ?_⟩
  intro q _ chi rho hsquare hrho
  let Q : ℝ := (q : ℝ) * (|rho.im| + 2)
  let L : ℝ := Real.log Q
  let sigma : ℝ := 1 + 1 / (m * L)
  have hQtwo : (2 : ℝ) ≤ Q := by
    simpa [Q] using two_le_level_height (q := q) rho.im
  have hlogLower : Real.log 2 ≤ L := by
    dsimp [L]
    exact Real.log_le_log zero_lt_two hQtwo
  have hLpos : 0 < L := hlogTwo.trans_le hlogLower
  have hmpos : 0 < m := by linarith
  have hmLpos : 0 < m * L := mul_pos hmpos hLpos
  have hmLone : 1 < m * L :=
    hmLogTwo.trans_le (mul_le_mul_of_nonneg_left hlogLower hmpos.le)
  have hsigma_one : 1 < sigma := by
    dsimp [sigma]
    have : 0 < 1 / (m * L) := one_div_pos.mpr hmLpos
    linarith
  have hsigma_two : sigma < 2 := by
    dsimp [sigma]
    have hinv : (m * L)⁻¹ < 1 := (inv_lt_one₀ hmLpos).2 hmLone
    rw [one_div]
    linarith
  obtain ⟨hchi, hzero, hrho_pos, hrho_one⟩ :=
    (isNonprincipalNontrivialLFunctionZero_iff chi rho).1 hrho
  by_contra hcontra
  have hbeta : 1 - 1 / (m ^ 2 * L) ≤ rho.re := by
    simpa [m, L, Q] using le_of_not_gt hcontra
  have hreciprocal :
      (m - 1) * L ≤ (sigma - rho.re)⁻¹ := by
    simpa [sigma] using mul_sub_one_le_inv_one_add_inv_sub
      (m := m) (L := L) (beta := rho.re) hMtwoReal.le hLpos hbeta hrho_one
  let Z : ℂ →₀ ℕ := Finsupp.single rho 1
  have hZsupport :
      ∀ z ∈ Z.support,
        (chi ≠ 1 ∧
          DirichletCharacter.completedLFunction chi.primitiveCharacter z = 0) ∧
          |z.im - rho.im| ≤ 1 := by
    intro z hz
    rw [Finsupp.support_single rho one_ne_zero] at hz
    simp only [Finset.mem_singleton] at hz
    subst z
    exact ⟨hrho, by simp⟩
  have horder :
      1 ≤ analyticOrderNatAt (DirichletCharacter.LFunction chi) rho := by
    have hdiv := one_le_divisor_LFunction_of_zero
      (U := Set.univ) (s := rho) hchi (Set.mem_univ rho) hzero
    rw [divisor_LFunction_apply_eq_analyticOrderNatAt
      hchi (Set.mem_univ rho)] at hdiv
    exact_mod_cast hdiv
  have hZmult :
      ∀ z : ℂ,
        Z z ≤ analyticOrderNatAt (DirichletCharacter.LFunction chi) z := by
    intro z
    by_cases hz : z = rho
    · subst z
      simpa [Z] using horder
    · simp [Z, hz]
  have hchiRaw := hselected q chi hchi rho.im sigma Z
    hsigma_one.le hsigma_two.le hZsupport hZmult
  have hZsum :
      Z.sum (fun z n =>
          (n : ℝ) *
            (((((sigma : ℂ) + rho.im * I) - z)⁻¹).re)) =
        (sigma - rho.re)⁻¹ := by
    calc
      Z.sum (fun z n =>
          (n : ℝ) * (((((sigma : ℂ) + rho.im * I) - z)⁻¹).re)) =
          ((1 : ℕ) : ℝ) *
            (((((sigma : ℂ) + rho.im * I) - rho)⁻¹).re) := by
        dsimp [Z]
        exact Finsupp.sum_single_index (a := rho) (b := 1)
          (h := fun (z : ℂ) (n : ℕ) =>
            (n : ℝ) * (((((sigma : ℂ) + rho.im * I) - z)⁻¹).re))
          (by norm_num)
      _ = (sigma - rho.re)⁻¹ := by
        rw [Nat.cast_one, one_mul, re_inv_same_height]
  change Z.sum (fun z n =>
      (n : ℝ) * (((((sigma : ℂ) + rho.im * I) - z)⁻¹).re)) -
      (16 * (A : ℝ) + 3) * L / 3 ≤
    (logDeriv (DirichletCharacter.LFunction chi)
      ((sigma : ℂ) + rho.im * I)).re at hchiRaw
  have hresidual : (16 * (A : ℝ) + 3) * L / 3 = K * L := by
    dsimp [K]
    ring
  rw [hZsum, hresidual] at hchiRaw
  have hchiLower :
      (m - 1) * L - K * L ≤
        (logDeriv (DirichletCharacter.LFunction chi)
          ((sigma : ℂ) + rho.im * I)).re := by
    linarith
  have hsquareRaw := hselected q (chi ^ 2) hsquare (2 * rho.im) sigma 0
    hsigma_one.le hsigma_two.le (by simp) (by simp)
  rw [Finsupp.sum_zero_index] at hsquareRaw
  change 0 - (16 * (A : ℝ) + 3) *
      Real.log ((q : ℝ) * (|2 * rho.im| + 2)) / 3 ≤
    (logDeriv (DirichletCharacter.LFunction (chi ^ 2))
      ((sigma : ℂ) + ((2 * rho.im : ℝ) : ℂ) * I)).re at hsquareRaw
  have hsquareResidual :
      (16 * (A : ℝ) + 3) *
          Real.log ((q : ℝ) * (|2 * rho.im| + 2)) / 3 =
        K * Real.log ((q : ℝ) * (|2 * rho.im| + 2)) := by
    dsimp [K]
    ring
  rw [hsquareResidual, zero_sub] at hsquareRaw
  have hdoubleLog :
      Real.log ((q : ℝ) * (|2 * rho.im| + 2)) ≤ 2 * L := by
    simpa [L, Q] using log_doubled_height_le_two_mul_log (q := q) rho.im
  have hsquareLower :
      -2 * K * L ≤
        (logDeriv (DirichletCharacter.LFunction (chi ^ 2))
          ((sigma : ℂ) + ((2 * rho.im : ℝ) : ℂ) * I)).re := by
    have hmul := mul_le_mul_of_nonneg_left hdoubleLog hKpos.le
    nlinarith
  have hphase :=
    three_four_one_zeta_neg_logDeriv_LFunction_nonneg
      chi hsigma_one rho.im
  have hevalOne :
      (sigma : ℂ) + I * rho.im = (sigma : ℂ) + rho.im * I := by ring
  have hevalTwo :
      (sigma : ℂ) + I * (2 * rho.im : ℝ) =
        (sigma : ℂ) + ((2 * rho.im : ℝ) : ℂ) * I := by ring
  rw [hevalOne, hevalTwo] at hphase
  simp only [Complex.neg_re] at hphase
  have hpole : (sigma - 1)⁻¹ = m * L := by
    have heq : sigma - 1 = (m * L)⁻¹ := by
      dsimp [sigma]
      rw [one_div]
      ring
    rw [heq, inv_inv]
  have hzetaBound := hzeta sigma hsigma_one hsigma_two
  rw [hpole] at hzetaBound
  have hzetaBound' :
      -(logDeriv riemannZeta (sigma : ℂ)).re < m * L + C := by
    simpa only [Complex.neg_re] using hzetaBound
  have hphaseUpper :
      4 * (logDeriv (DirichletCharacter.LFunction chi)
          ((sigma : ℂ) + rho.im * I)).re +
        (logDeriv (DirichletCharacter.LFunction (chi ^ 2))
          ((sigma : ℂ) + ((2 * rho.im : ℝ) : ℂ) * I)).re ≤
        3 * (-(logDeriv riemannZeta (sigma : ℂ)).re) := by
    linarith only [hphase]
  have hupper :
      4 * (logDeriv (DirichletCharacter.LFunction chi)
          ((sigma : ℂ) + rho.im * I)).re +
        (logDeriv (DirichletCharacter.LFunction (chi ^ 2))
          ((sigma : ℂ) + ((2 * rho.im : ℝ) : ℂ) * I)).re <
        3 * m * L + 3 * C := by
    calc
      _ ≤ 3 * (-(logDeriv riemannZeta (sigma : ℂ)).re) := hphaseUpper
      _ < 3 * (m * L + C) :=
        mul_lt_mul_of_pos_left hzetaBound' (by norm_num)
      _ = 3 * m * L + 3 * C := by ring
  have hlower :
      (4 * m - 4 - 6 * K) * L ≤
        4 * (logDeriv (DirichletCharacter.LFunction chi)
            ((sigma : ℂ) + rho.im * I)).re +
          (logDeriv (DirichletCharacter.LFunction (chi ^ 2))
            ((sigma : ℂ) + ((2 * rho.im : ℝ) : ℂ) * I)).re := by
    nlinarith
  have hcoefficient_pos : 0 < m - 4 - 6 * K :=
    (div_pos (mul_pos (by norm_num) hC) hlogTwo).trans hcoefficient
  have hcoefficientLog :
      3 * C < (m - 4 - 6 * K) * Real.log 2 := by
    calc
      3 * C = (3 * C / Real.log 2) * Real.log 2 := by
        field_simp
      _ < (m - 4 - 6 * K) * Real.log 2 :=
        mul_lt_mul_of_pos_right hcoefficient hlogTwo
  have hscaleCoefficient :
      (m - 4 - 6 * K) * Real.log 2 ≤
        (m - 4 - 6 * K) * L :=
    mul_le_mul_of_nonneg_left hlogLower hcoefficient_pos.le
  have hcontradiction :
      3 * m * L + 3 * C < (4 * m - 4 - 6 * K) * L := by
    calc
      3 * m * L + 3 * C <
          3 * m * L + (m - 4 - 6 * K) * L :=
        (add_lt_add_right) (hcoefficientLog.trans_le hscaleCoefficient) _
      _ = (4 * m - 4 - 6 * K) * L := by ring
  exact (not_lt_of_ge (hlower.trans hupper.le)) hcontradiction

end

section
open Complex
open scoped ComplexConjugate

section DirichletLFunctionConjugation
theorem conj_LSeries_conj_eq_inv
    {q : ℕ} (chi : DirichletCharacter ℂ q) (s : ℂ) :
    conj (LSeries (chi ·) (conj s)) = LSeries (chi⁻¹ ·) s := by
  rw [LSeries, conj_tsum, LSeries]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n
    simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn,
      map_div₀]
    have hcoeff : (starRingEnd ℂ) (chi n) = chi⁻¹ n := by
      change star (chi n) = chi⁻¹ n
      exact MulChar.star_apply' chi n
    rw [hcoeff]
    congr 1
    rw [← Complex.conj_cpow (n : ℂ) s (by
      rw [Complex.natCast_arg]
      exact ne_of_eq_of_ne rfl Real.pi_ne_zero.symm),
      Complex.conj_natCast]

end DirichletLFunctionConjugation

theorem LFunction_inv_conj
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (hchi : chi ≠ 1) (s : ℂ) :
    DirichletCharacter.LFunction chi⁻¹ (conj s) =
      conj (DirichletCharacter.LFunction chi s) := by
  have hinvAnalytic : AnalyticOnNhd ℂ
      (DirichletCharacter.LFunction chi⁻¹) Set.univ :=
    DifferentiableOn.analyticOnNhd
      (DirichletCharacter.differentiable_LFunction
        (inv_ne_one.mpr hchi)).differentiableOn isOpen_univ
  have hconjAnalytic : AnalyticOnNhd ℂ
      (fun z : ℂ =>
        conj (DirichletCharacter.LFunction chi (conj z))) Set.univ :=
    DifferentiableOn.analyticOnNhd (fun z _ =>
      (differentiableAt_conj_conj_iff.mpr
        (DirichletCharacter.differentiable_LFunction hchi (conj z))).differentiableWithinAt)
      isOpen_univ
  have heq (z : ℂ) (hz : 1 < z.re) :
      DirichletCharacter.LFunction chi⁻¹ z =
        conj (DirichletCharacter.LFunction chi (conj z)) := by
    rw [DirichletCharacter.LFunction_eq_LSeries chi⁻¹ hz,
      DirichletCharacter.LFunction_eq_LSeries chi (by simpa using hz)]
    exact (conj_LSeries_conj_eq_inv chi z).symm
  have hfun : DirichletCharacter.LFunction chi⁻¹ =
      fun z : ℂ => conj (DirichletCharacter.LFunction chi (conj z)) :=
    hinvAnalytic.eq_of_eventuallyEq hconjAnalytic <|
      eventuallyEq_of_mem
        ((isOpen_lt (continuous_const (y := (1 : ℝ))) continuous_re).mem_nhds
          (by norm_num : (2 : ℂ) ∈ {b : ℂ | (1 : ℝ) < b.re})) heq
  simpa using congrFun hfun (conj s)

theorem LFunction_conj_of_sq_eq_one
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (hchi : chi ≠ 1) (hsquare : chi ^ 2 = 1) (s : ℂ) :
    DirichletCharacter.LFunction chi (conj s) =
      conj (DirichletCharacter.LFunction chi s) := by
  have hinv : chi⁻¹ = chi :=
    inv_eq_of_mul_eq_one_right (by simpa [pow_two] using hsquare)
  simpa [hinv] using LFunction_inv_conj chi hchi s

end

section
open Complex
open scoped ComplexConjugate

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
theorem IsNonprincipalNontrivialLFunctionZero.conj_of_sq_eq_one
    {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q} {rho : ℂ}
    (hrho : (chi ≠ 1 ∧
              DirichletCharacter.completedLFunction chi.primitiveCharacter rho = 0))
    (hsquare : chi ^ 2 = 1) :
    (chi ≠ 1 ∧
      DirichletCharacter.completedLFunction chi.primitiveCharacter (conj rho) = 0) := by
  rw [isNonprincipalNontrivialLFunctionZero_iff chi rho] at hrho
  rw [isNonprincipalNontrivialLFunctionZero_iff chi (conj rho)]
  rcases hrho with ⟨hchi, hzero, hrePos, hreLt⟩
  refine ⟨hchi, ?_, ?_, ?_⟩
  · rw [LFunction_conj_of_sq_eq_one chi hchi hsquare rho, hzero,
      map_zero]
  · simpa using hrePos
  · simpa using hreLt

end

section
open Complex

section PrincipalLFunctionHeightPole

noncomputable def principalEulerProduct (q : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))

theorem norm_natCast_cpow_neg_le_half
    (p : ℕ) (hp : p.Prime) (s : ℂ) (hs : 1 ≤ s.re) :
    ‖(p : ℂ) ^ (-s)‖ ≤ (1 / 2 : ℝ) := by
  have hone : (1 : DirichletCharacter ℂ 1) (p : ZMod 1) = 1 :=
    MulChar.one_apply (isUnit_of_subsingleton _)
  simpa only [hone, one_mul] using
    norm_character_mul_cpow_neg_le_half
      (1 : DirichletCharacter ℂ 1) p hp s hs

theorem principalEulerFactor_ne_zero
    (p : ℕ) (hp : p.Prime) (s : ℂ) (hs : 1 ≤ s.re) :
    (1 : ℂ) - (p : ℂ) ^ (-s) ≠ 0 := by
  intro hzero
  have hpow : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hzero).symm
  have hnorm := norm_natCast_cpow_neg_le_half p hp s hs
  rw [hpow, norm_one] at hnorm
  linarith

theorem differentiableAt_principalEulerFactor
    (p : ℕ) (hp : p.Prime) (s : ℂ) :
    DifferentiableAt ℂ (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) s :=
  ((hasDerivAt_const s (1 : ℂ)).sub
    ((hasDerivAt_neg' s).const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr hp.ne_zero)))).differentiableAt

theorem principalEulerProduct_ne_zero
    (q : ℕ) (s : ℂ) (hs : 1 ≤ s.re) :
    principalEulerProduct q s ≠ 0 := by
  rw [principalEulerProduct, Finset.prod_ne_zero_iff]
  intro p hp
  exact principalEulerFactor_ne_zero p
    (Nat.prime_of_mem_primeFactors hp) s hs

theorem differentiableAt_principalEulerProduct
    (q : ℕ) (s : ℂ) :
    DifferentiableAt ℂ (principalEulerProduct q) s := by
  unfold principalEulerProduct
  exact .fun_finsetProd fun p hp =>
    differentiableAt_principalEulerFactor p
      (Nat.prime_of_mem_primeFactors hp) s

theorem norm_logDeriv_principalEulerProduct_le_log
    (q : ℕ) [NeZero q] (s : ℂ) (hs : 1 ≤ s.re) :
    ‖logDeriv (principalEulerProduct q) s‖ ≤ Real.log q := by
  have hone (p : ℕ) : (1 : DirichletCharacter ℂ q).primitiveCharacter p = 1 := by
    have : Subsingleton (ZMod (1 : DirichletCharacter ℂ q).conductor) := by
      rw [DirichletCharacter.conductor_one]
      infer_instance
    rw [DirichletCharacter.primitiveCharacter_one]
    exact MulChar.one_apply (isUnit_of_subsingleton _)
  have hprod : principalEulerProduct q = inducingEulerProduct (1 : DirichletCharacter ℂ q) := by
    funext z
    simp only [principalEulerProduct, inducingEulerProduct, hone, one_mul]
  rw [hprod]
  exact norm_logDeriv_inducingEulerProduct_le_log
    (1 : DirichletCharacter ℂ q) s hs

end PrincipalLFunctionHeightPole

theorem norm_logDeriv_principal_LFunction_sub_riemannZeta_le_log
    {q : ℕ} [NeZero q] {s : ℂ}
    (hs : 1 ≤ s.re) (hs1 : s ≠ 1) :
    ‖logDeriv (DirichletCharacter.LFunction
          (1 : DirichletCharacter ℂ q)) s -
        logDeriv riemannZeta s‖ ≤ Real.log (q : ℝ) := by
  let P : ℂ → ℂ := principalEulerProduct q
  have heq : DirichletCharacter.LFunction
      (1 : DirichletCharacter ℂ q) =ᶠ[𝓝 s]
        fun z => P z * riemannZeta z := by
    filter_upwards [eventually_ne_nhds hs1] with z hz
    change DirichletCharacter.LFunctionTrivChar q z = _
    simpa [P, principalEulerProduct] using
      DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta
        (N := q) hz
  have hP : P s ≠ 0 := principalEulerProduct_ne_zero q s hs
  have hzeta : riemannZeta s ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re hs
  have hlog :
      logDeriv (DirichletCharacter.LFunction
          (1 : DirichletCharacter ℂ q)) s =
        logDeriv P s + logDeriv riemannZeta s := by
    calc
      logDeriv (DirichletCharacter.LFunction
          (1 : DirichletCharacter ℂ q)) s =
          logDeriv (fun z => P z * riemannZeta z) s := by
        rw [logDeriv_apply, logDeriv_apply, heq.deriv_eq,
          heq.self_of_nhds]
      _ = logDeriv P s + logDeriv riemannZeta s :=
        logDeriv_mul s hP hzeta
          (differentiableAt_principalEulerProduct q s)
          (differentiableAt_riemannZeta hs1)
  rw [hlog, add_sub_cancel_right]
  exact norm_logDeriv_principalEulerProduct_le_log q s hs

theorem exists_nat_neg_logDeriv_principal_LFunction_re_le_pole_add_log :
    ∃ A : ℕ, 1 ≤ A ∧
      ∀ (q : ℕ) [NeZero q] (s : ℂ),
        1 ≤ s.re → s.re ≤ 2 → s ≠ 1 →
          (-logDeriv (DirichletCharacter.LFunction
            (1 : DirichletCharacter ℂ q)) s).re ≤
            ((s - 1)⁻¹).re +
              (16 * (A : ℝ) + 1) *
                Real.log ((q : ℝ) * (|s.im| + 2)) := by
  obtain ⟨A, hA, hzetaBound⟩ :=
    exists_nat_neg_logDeriv_riemannZeta_re_le_pole_add_log
  refine ⟨A, hA, ?_⟩
  intro q _ s hs1 hs2 hsne
  let T : ℝ := |s.im| + 2
  let Q : ℝ := (q : ℝ) * T
  let D : ℂ :=
    logDeriv (DirichletCharacter.LFunction
      (1 : DirichletCharacter ℂ q)) s - logDeriv riemannZeta s
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqpos : (0 : ℝ) < q := zero_lt_one.trans_le hq1
  have hT2 : (2 : ℝ) ≤ T := by dsimp [T]; linarith [abs_nonneg s.im]
  have hTpos : 0 < T := zero_lt_two.trans_le hT2
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (one_le_two.trans hT2)
  have hcorrection : ‖D‖ ≤ Real.log (q : ℝ) := by
    simpa [D] using
      norm_logDeriv_principal_LFunction_sub_riemannZeta_le_log hs1 hsne
  have hcorrectionRe : -D.re ≤ Real.log (q : ℝ) := by
    calc
      -D.re ≤ |D.re| := neg_le_abs _
      _ ≤ ‖D‖ := Complex.abs_re_le_norm _
      _ ≤ Real.log (q : ℝ) := hcorrection
  have hidentity :
      (-logDeriv (DirichletCharacter.LFunction
        (1 : DirichletCharacter ℂ q)) s).re =
        (-logDeriv riemannZeta s).re - D.re := by
    simp only [Complex.neg_re, D, Complex.sub_re]
    ring_nf
  have hzeta :
      (-logDeriv riemannZeta s).re ≤
        ((s - 1)⁻¹).re + 16 * (A : ℝ) * Real.log T := by
    simpa [T] using hzetaBound s hs1 hs2 hsne
  have hraw :
      (-logDeriv (DirichletCharacter.LFunction
        (1 : DirichletCharacter ℂ q)) s).re ≤
        ((s - 1)⁻¹).re +
          16 * (A : ℝ) * Real.log T + Real.log (q : ℝ) := by
    rw [hidentity]
    linarith
  have hlogQ : Real.log Q = Real.log (q : ℝ) + Real.log T := by
    dsimp [Q]
    exact Real.log_mul hqpos.ne' hTpos.ne'
  have hscale :
      16 * (A : ℝ) * Real.log T + Real.log (q : ℝ) ≤
        (16 * (A : ℝ) + 1) * Real.log Q := by
    rw [hlogQ]
    have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    have hAq : 0 ≤ 16 * (A : ℝ) * Real.log (q : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) hA0) hlogq
    nlinarith
  calc
    (-logDeriv (DirichletCharacter.LFunction
        (1 : DirichletCharacter ℂ q)) s).re ≤
        ((s - 1)⁻¹).re +
          (16 * (A : ℝ) * Real.log T + Real.log (q : ℝ)) := by
      linarith
    _ ≤ ((s - 1)⁻¹).re + (16 * (A : ℝ) + 1) * Real.log Q :=
      by linarith
    _ = ((s - 1)⁻¹).re +
        (16 * (A : ℝ) + 1) *
          Real.log ((q : ℝ) * (|s.im| + 2)) := by rfl

end

section
open Complex
open scoped ComplexConjugate

section SquarePrincipalNonreal

theorem re_inv_add_two_mul_I (x t : ℝ) :
    ((((x : ℂ) + (2 * t : ℝ) * I)⁻¹).re) =
      x / (x ^ 2 + 4 * t ^ 2) := by
  rw [Complex.inv_re, Complex.normSq_apply]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, zero_mul,
    I_im, mul_one, sub_zero, add_im, mul_im, add_zero]
  ring

theorem re_inv_conjugate_height (sigma : ℝ) (rho : ℂ) :
    (((((sigma : ℂ) + rho.im * I) - conj rho)⁻¹).re) =
      (sigma - rho.re) /
        ((sigma - rho.re) ^ 2 + 4 * rho.im ^ 2) := by
  have heq :
      ((sigma : ℂ) + rho.im * I) - conj rho =
        ((sigma - rho.re : ℝ) : ℂ) + (2 * rho.im : ℝ) * I := by
    apply Complex.ext
    · simp
    · simp
      ring
  rw [heq, re_inv_add_two_mul_I]

theorem principal_pole_le_half_inv
    {a t : ℝ} (ha : 0 < a) (hlarge : a ≤ 2 * |t|) :
    a / (a ^ 2 + 4 * t ^ 2) ≤ 1 / (2 * a) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := (sq_le_sq₀ ha.le (by positivity : 0 ≤ 2 * |t|)).2 hlarge
  nlinarith [sq_abs t]

theorem principal_pole_le_four_mul_conjugate
    {a x t : ℝ} (ha : 0 < a) (hax : a ≤ x)
    (hxa : x ≤ 3 * a / 2) :
    a / (a ^ 2 + 4 * t ^ 2) ≤
      4 * (x / (x ^ 2 + 4 * t ^ 2)) := by
  have hx : 0 < x := ha.trans_le hax
  have hdenA : 0 < a ^ 2 + 4 * t ^ 2 := by positivity
  have hdenX : 0 < x ^ 2 + 4 * t ^ 2 := by positivity
  rw [show 4 * (x / (x ^ 2 + 4 * t ^ 2)) =
      (4 * x) / (x ^ 2 + 4 * t ^ 2) by ring,
    div_le_div_iff₀ hdenA hdenX]
  have hxaFour : x ≤ 4 * a := hxa.trans (by linarith)
  have hfirst : a * x ^ 2 ≤ 4 * x * a ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg ha.le hx.le) (sub_nonneg.mpr hxaFour)]
  have hsecond : 4 * a * t ^ 2 ≤ 16 * x * t ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hax) (sq_nonneg t)]
  nlinarith

end SquarePrincipalNonreal
end

section
open Complex
open scoped ComplexConjugate

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi

section SquarePrincipalNonreal
theorem one_le_LFunction_order_of_nonprincipal_zero
    {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q} {rho : ℂ}
    (hrho : (chi ≠ 1 ∧
              DirichletCharacter.completedLFunction chi.primitiveCharacter rho = 0)) :
    1 ≤ analyticOrderNatAt (DirichletCharacter.LFunction chi) rho := by
  obtain ⟨hchi, hzero, _, _⟩ :=
    (isNonprincipalNontrivialLFunctionZero_iff chi rho).1 hrho
  have hdiv := one_le_divisor_LFunction_of_zero
    (U := Set.univ) (s := rho) hchi (Set.mem_univ rho) hzero
  rw [divisor_LFunction_apply_eq_analyticOrderNatAt
    hchi (Set.mem_univ rho)] at hdiv
  exact_mod_cast hdiv

end SquarePrincipalNonreal
end

section
open Complex
open scoped ComplexConjugate

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
theorem exists_nat_nonprincipalNontrivialLFunctionZero_im_eq_zero_of_sq_eq_one :
    ∃ M : ℕ, 2 ≤ M ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q) (rho : ℂ),
          chi ^ 2 = 1 →
            (chi ≠ 1 ∧
              DirichletCharacter.completedLFunction chi.primitiveCharacter rho = 0) →
              1 - 1 / ((M : ℝ) ^ 2 *
                Real.log ((q : ℝ) * (|rho.im| + 2))) ≤ rho.re →
                rho.im = 0 := by
  obtain ⟨A, hA, hselected⟩ :=
    exists_nat_selectedNonprincipalNontrivialZeros_sum_sub_le_re_logDeriv_LFunction
  obtain ⟨B, hB, hprincipal⟩ :=
    exists_nat_neg_logDeriv_principal_LFunction_re_le_pole_add_log
  obtain ⟨C, hC, hzeta⟩ :=
    exists_pos_neg_logDeriv_riemannZeta_re_lt_inv_sub_one_add
  let K : ℝ := (16 * (A : ℝ) + 3) / 3
  let J : ℝ := 16 * (B : ℝ) + 1
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hJpos : 0 < J := by dsimp [J]; positivity
  have hlogTwo : 0 < Real.log 2 := Real.log_pos one_lt_two
  let R : ℝ := 2 * (4 + 4 * K + 2 * J + 3 * C / Real.log 2)
  let D : ℝ := max 2 (max (1 / Real.log 2) R)
  obtain ⟨M, hM⟩ := exists_nat_gt D
  let m : ℝ := M
  have hmTwo : (2 : ℝ) < m := by
    dsimp [m]
    exact (le_max_left 2 (max (1 / Real.log 2) R)).trans_lt
      (by simpa [D] using hM)
  have hMtwo : 2 ≤ M := by
    have hcast : (2 : ℝ) ≤ (M : ℝ) := by simpa [m] using hmTwo.le
    exact_mod_cast hcast
  have hmInvLog : 1 / Real.log 2 < m := by
    dsimp [m]
    exact ((le_max_left (1 / Real.log 2) R).trans
      (le_max_right 2 _)).trans_lt (by simpa [D] using hM)
  have hmThreshold : R < m := by
    dsimp [m]
    exact ((le_max_right (1 / Real.log 2) R).trans
      (le_max_right 2 _)).trans_lt (by simpa [D] using hM)
  have hmLogTwo : 1 < m * Real.log 2 := by
    calc
      1 = (1 / Real.log 2) * Real.log 2 := by field_simp
      _ < m * Real.log 2 := mul_lt_mul_of_pos_right hmInvLog hlogTwo
  have hmargin :
      3 * C / Real.log 2 < m / 2 - 4 - 4 * K - 2 * J := by
    dsimp [R] at hmThreshold
    linarith
  refine ⟨M, hMtwo, ?_⟩
  intro q _ chi rho hsquare hrho hbeta
  by_contra hgamma
  let Q : ℝ := (q : ℝ) * (|rho.im| + 2)
  let L : ℝ := Real.log Q
  let a : ℝ := 1 / (m * L)
  let sigma : ℝ := 1 + a
  let x : ℝ := sigma - rho.re
  have hQtwo : (2 : ℝ) ≤ Q := by
    simpa [Q] using two_le_level_height (q := q) rho.im
  have hlogLower : Real.log 2 ≤ L := by
    dsimp [L]
    exact Real.log_le_log zero_lt_two hQtwo
  have hLpos : 0 < L := hlogTwo.trans_le hlogLower
  have hmpos : 0 < m := by linarith
  have hmLpos : 0 < m * L := mul_pos hmpos hLpos
  have hmLone : 1 < m * L :=
    hmLogTwo.trans_le (mul_le_mul_of_nonneg_left hlogLower hmpos.le)
  have haPos : 0 < a := by dsimp [a]; positivity
  have haLtOne : a < 1 := by
    dsimp [a]
    rw [one_div]
    exact (inv_lt_one₀ hmLpos).2 hmLone
  have hsigmaOne : 1 < sigma := by dsimp [sigma]; linarith
  have hsigmaTwo : sigma < 2 := by dsimp [sigma]; linarith
  obtain ⟨hchi, hzero, hrhoPos, hrhoOne⟩ :=
    (isNonprincipalNontrivialLFunctionZero_iff chi rho).1 hrho
  have hbeta' : 1 - 1 / (m ^ 2 * L) ≤ rho.re := by
    simpa only [m, L, Q] using hbeta
  have hreciprocal : (m - 1) * L ≤ x⁻¹ := by
    simpa [x, sigma, a] using mul_sub_one_le_inv_one_add_inv_sub
      (m := m) (L := L) (beta := rho.re) hmTwo.le hLpos
        hbeta' hrhoOne
  have hax : a < x := by dsimp [x, sigma]; linarith
  have hxa : x ≤ 3 * a / 2 := by
    have hmhalf : 1 / m ≤ (1 / 2 : ℝ) := by
      exact one_div_le_one_div_of_le (by norm_num) hmTwo.le
    have hnear : 1 - rho.re ≤ 1 / (m ^ 2 * L) := by
      linarith only [hbeta']
    have haRelation : 1 / (m ^ 2 * L) = a / m := by
      dsimp [a]
      field_simp [hmpos.ne', hLpos.ne']
    rw [haRelation] at hnear
    have : a / m ≤ a / 2 := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hmhalf haPos.le
    dsimp [x, sigma]
    linarith
  let Zone : ℂ →₀ ℕ := Finsupp.single rho 1
  have hZoneSupport :
      ∀ z ∈ Zone.support,
        (chi ≠ 1 ∧
          DirichletCharacter.completedLFunction chi.primitiveCharacter z = 0) ∧
          |z.im - rho.im| ≤ 1 := by
    intro z hz
    rw [Finsupp.support_single rho one_ne_zero] at hz
    simp only [Finset.mem_singleton] at hz
    subst z
    exact ⟨hrho, by simp⟩
  have horder := one_le_LFunction_order_of_nonprincipal_zero hrho
  have hZoneMult :
      ∀ z : ℂ,
        Zone z ≤ analyticOrderNatAt
          (DirichletCharacter.LFunction chi) z := by
    intro z
    by_cases hz : z = rho
    · subst z
      simpa [Zone] using horder
    · simp [Zone, hz]
  have hchiRaw := hselected q chi hchi rho.im sigma Zone
    hsigmaOne.le hsigmaTwo.le hZoneSupport hZoneMult
  have hZoneSum :
      Zone.sum (fun z n =>
        (n : ℝ) * (((((sigma : ℂ) + rho.im * I) - z)⁻¹).re)) =
          x⁻¹ := by
    calc
      _ = ((1 : ℕ) : ℝ) *
          (((((sigma : ℂ) + rho.im * I) - rho)⁻¹).re) := by
        dsimp [Zone]
        exact Finsupp.sum_single_index (a := rho) (b := 1)
          (h := fun (z : ℂ) (n : ℕ) =>
            (n : ℝ) * (((((sigma : ℂ) + rho.im * I) - z)⁻¹).re))
          (by norm_num)
      _ = x⁻¹ := by rw [Nat.cast_one, one_mul, re_inv_same_height]
  change Zone.sum (fun z n =>
      (n : ℝ) * (((((sigma : ℂ) + rho.im * I) - z)⁻¹).re)) -
      (16 * (A : ℝ) + 3) * L / 3 ≤
    (logDeriv (DirichletCharacter.LFunction chi)
      ((sigma : ℂ) + rho.im * I)).re at hchiRaw
  have hresidual : (16 * (A : ℝ) + 3) * L / 3 = K * L := by
    dsimp [K]
    ring
  rw [hZoneSum, hresidual] at hchiRaw
  have hchiLower :
      (m - 1) * L - K * L ≤
        (logDeriv (DirichletCharacter.LFunction chi)
          ((sigma : ℂ) + rho.im * I)).re := by
    linarith
  let sTwo : ℂ := (sigma : ℂ) + (2 * rho.im : ℝ) * I
  have hsTwoNe : sTwo ≠ 1 := by
    intro heq
    have hre := congrArg Complex.re heq
    simp [sTwo] at hre
    linarith
  have hprincipalRaw := hprincipal q sTwo
    (by simpa [sTwo] using hsigmaOne.le)
    (by simpa [sTwo] using hsigmaTwo.le) hsTwoNe
  have hsTwoSub : sTwo - 1 = (a : ℂ) + (2 * rho.im : ℝ) * I := by
    apply Complex.ext <;> simp [sTwo, sigma]
  have hpoleRe : ((sTwo - 1)⁻¹).re =
      a / (a ^ 2 + 4 * rho.im ^ 2) := by
    rw [hsTwoSub, re_inv_add_two_mul_I]
  have hdoubleLog :
      Real.log ((q : ℝ) * (|2 * rho.im| + 2)) ≤ 2 * L := by
    simpa [L, Q] using log_doubled_height_le_two_mul_log (q := q) rho.im
  have hsTwoIm : sTwo.im = 2 * rho.im := by simp [sTwo]
  have hprincipalLower :
      -a / (a ^ 2 + 4 * rho.im ^ 2) - 2 * J * L ≤
        (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re := by
    have hraw :
        (-logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re ≤
          ((sTwo - 1)⁻¹).re +
            J * Real.log ((q : ℝ) * (|2 * rho.im| + 2)) := by
      simpa [hsquare, J, hsTwoIm] using hprincipalRaw
    rw [hpoleRe] at hraw
    simp only [Complex.neg_re] at hraw
    have hJlog := mul_le_mul_of_nonneg_left hdoubleLog hJpos.le
    calc
      -a / (a ^ 2 + 4 * rho.im ^ 2) - 2 * J * L ≤
          -a / (a ^ 2 + 4 * rho.im ^ 2) -
            J * Real.log ((q : ℝ) * (|2 * rho.im| + 2)) := by
        nlinarith only [hJlog]
      _ ≤ (logDeriv
          (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re := by
        have hneg := neg_le_neg hraw
        simp only [neg_neg] at hneg
        calc
          -a / (a ^ 2 + 4 * rho.im ^ 2) -
              J * Real.log ((q : ℝ) * (|2 * rho.im| + 2)) =
              -(a / (a ^ 2 + 4 * rho.im ^ 2) +
                J * Real.log ((q : ℝ) * (|2 * rho.im| + 2))) := by ring
          _ ≤ (logDeriv
              (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re := hneg
  have hphase := three_four_one_zeta_neg_logDeriv_LFunction_nonneg
    chi hsigmaOne rho.im
  have hevalOne :
      (sigma : ℂ) + I * rho.im = (sigma : ℂ) + rho.im * I := by ring
  have hevalTwo :
      (sigma : ℂ) + I * (2 * rho.im : ℝ) = sTwo := by
    dsimp [sTwo]
    ring
  rw [hevalOne, hevalTwo] at hphase
  simp only [Complex.neg_re] at hphase
  have hpoleSigma : (sigma - 1)⁻¹ = m * L := by
    have heq : sigma - 1 = (m * L)⁻¹ := by
      dsimp [sigma, a]
      rw [one_div]
      ring
    rw [heq, inv_inv]
  have hzetaBound := hzeta sigma hsigmaOne hsigmaTwo
  rw [hpoleSigma] at hzetaBound
  have hzetaBound' :
      -(logDeriv riemannZeta (sigma : ℂ)).re < m * L + C := by
    simpa only [Complex.neg_re] using hzetaBound
  have hupper :
      4 * (logDeriv (DirichletCharacter.LFunction chi)
          ((sigma : ℂ) + rho.im * I)).re +
        (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re <
          3 * m * L + 3 * C := by
    have hphaseUpper :
        4 * (logDeriv (DirichletCharacter.LFunction chi)
            ((sigma : ℂ) + rho.im * I)).re +
          (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re ≤
            3 * (-(logDeriv riemannZeta (sigma : ℂ)).re) := by
      linarith only [hphase]
    calc
      _ ≤ 3 * (-(logDeriv riemannZeta (sigma : ℂ)).re) := hphaseUpper
      _ < 3 * (m * L + C) :=
        mul_lt_mul_of_pos_left hzetaBound' (by norm_num)
      _ = 3 * m * L + 3 * C := by ring
  have hmarginPos : 0 < m / 2 - 4 - 4 * K - 2 * J :=
    (div_pos (mul_pos (by norm_num) hC) hlogTwo).trans hmargin
  have hmarginLog :
      3 * C < (m / 2 - 4 - 4 * K - 2 * J) * L := by
    calc
      3 * C = (3 * C / Real.log 2) * Real.log 2 := by field_simp
      _ < (m / 2 - 4 - 4 * K - 2 * J) * Real.log 2 :=
        mul_lt_mul_of_pos_right hmargin hlogTwo
      _ ≤ (m / 2 - 4 - 4 * K - 2 * J) * L :=
        mul_le_mul_of_nonneg_left hlogLower hmarginPos.le
  by_cases hlarge : a ≤ 2 * |rho.im|
  · have hpoleHalf :
        a / (a ^ 2 + 4 * rho.im ^ 2) ≤ m * L / 2 := by
      calc
        _ ≤ 1 / (2 * a) := principal_pole_le_half_inv haPos hlarge
        _ = m * L / 2 := by
          dsimp [a]
          field_simp [hmpos.ne', hLpos.ne']
    have hlower :
        (7 * m / 2 - 4 - 4 * K - 2 * J) * L ≤
          4 * (logDeriv (DirichletCharacter.LFunction chi)
              ((sigma : ℂ) + rho.im * I)).re +
            (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re := by
      have hchiFour := mul_le_mul_of_nonneg_left hchiLower (by norm_num : (0 : ℝ) ≤ 4)
      have hprincipalHalf :
          -(m * L / 2) - 2 * J * L ≤
            (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re := by
        calc
          -(m * L / 2) - 2 * J * L ≤
              -(a / (a ^ 2 + 4 * rho.im ^ 2)) - 2 * J * L :=
            sub_le_sub_right (neg_le_neg hpoleHalf) _
          _ = -a / (a ^ 2 + 4 * rho.im ^ 2) - 2 * J * L := by ring
          _ ≤ (logDeriv
              (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re :=
            hprincipalLower
      calc
        _ = 4 * ((m - 1) * L - K * L) +
            (-(m * L / 2) - 2 * J * L) := by ring
        _ ≤ 4 * (logDeriv (DirichletCharacter.LFunction chi)
              ((sigma : ℂ) + rho.im * I)).re +
            (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re :=
          (add_le_add) hchiFour hprincipalHalf
    have : 3 * m * L + 3 * C <
        (7 * m / 2 - 4 - 4 * K - 2 * J) * L := by
      calc
        3 * m * L + 3 * C = 3 * C + 3 * m * L := by ring
        _ < (m / 2 - 4 - 4 * K - 2 * J) * L + 3 * m * L :=
          by simpa [add_comm] using
            (add_lt_add_right hmarginLog (3 * m * L))
        _ = (7 * m / 2 - 4 - 4 * K - 2 * J) * L := by ring
    exact (not_lt_of_ge hlower) (hupper.trans this)
  · have hsmall : 2 * |rho.im| < a := lt_of_not_ge hlarge
    have hdist : rho ≠ conj rho := by
      intro heq
      have him := congrArg Complex.im heq
      simp only [conj_im] at him
      exact hgamma (by linarith only [him])
    have hrhoConj := IsNonprincipalNontrivialLFunctionZero.conj_of_sq_eq_one hrho hsquare
    have horderConj := one_le_LFunction_order_of_nonprincipal_zero hrhoConj
    let Zpair : ℂ →₀ ℕ :=
      Finsupp.single rho 1 + Finsupp.single (conj rho) 1
    have hlocalConj : |(conj rho).im - rho.im| ≤ 1 := by
      rw [conj_im]
      have : |-rho.im - rho.im| = 2 * |rho.im| := by
        rw [show -rho.im - rho.im = -(2 * rho.im) by ring,
          abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [this]
      exact (hsmall.trans haLtOne).le
    have hZpairSupport :
        ∀ z ∈ Zpair.support,
          (chi ≠ 1 ∧
            DirichletCharacter.completedLFunction chi.primitiveCharacter z = 0) ∧
            |z.im - rho.im| ≤ 1 := by
      intro z hz
      rw [Finsupp.support_single_add_single hdist one_ne_zero one_ne_zero] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ⟨hrho, by simp⟩
      · exact ⟨hrhoConj, hlocalConj⟩
    have hZpairMult :
        ∀ z : ℂ,
          Zpair z ≤ analyticOrderNatAt
            (DirichletCharacter.LFunction chi) z := by
      intro z
      by_cases hz : z = rho
      · subst z
        simpa [Zpair, hdist, hdist.symm] using horder
      · by_cases hzc : z = conj rho
        · subst z
          simpa [Zpair, hdist, hdist.symm] using horderConj
        · simp [Zpair, hz, hzc]
    have hpairRaw := hselected q chi hchi rho.im sigma Zpair
      hsigmaOne.le hsigmaTwo.le hZpairSupport hZpairMult
    let conjugateReciprocal : ℝ :=
      x / (x ^ 2 + 4 * rho.im ^ 2)
    have hZpairSum :
        Zpair.sum (fun z n =>
          (n : ℝ) * (((((sigma : ℂ) + rho.im * I) - z)⁻¹).re)) =
            x⁻¹ + conjugateReciprocal := by
      dsimp [Zpair]
      rw [Finsupp.sum_single_add_single rho (conj rho) 1 1 _ hdist]
      · simp only [Nat.cast_one, one_mul]
        rw [re_inv_same_height, re_inv_conjugate_height]
      · intro z
        simp
    change Zpair.sum (fun z n =>
        (n : ℝ) * (((((sigma : ℂ) + rho.im * I) - z)⁻¹).re)) -
        (16 * (A : ℝ) + 3) * L / 3 ≤
      (logDeriv (DirichletCharacter.LFunction chi)
        ((sigma : ℂ) + rho.im * I)).re at hpairRaw
    rw [hZpairSum, hresidual] at hpairRaw
    have hpoleCancel :
        a / (a ^ 2 + 4 * rho.im ^ 2) ≤
          4 * conjugateReciprocal := by
      dsimp [conjugateReciprocal]
      exact principal_pole_le_four_mul_conjugate haPos hax.le hxa
    have hlower :
        (4 * m - 4 - 4 * K - 2 * J) * L ≤
          4 * (logDeriv (DirichletCharacter.LFunction chi)
              ((sigma : ℂ) + rho.im * I)).re +
            (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re := by
      have hpairSelected :
          (m - 1) * L + conjugateReciprocal - K * L ≤
            (logDeriv (DirichletCharacter.LFunction chi)
              ((sigma : ℂ) + rho.im * I)).re := by
        linarith only [hpairRaw, hreciprocal]
      have hpairFour :=
        mul_le_mul_of_nonneg_left hpairSelected (by norm_num : (0 : ℝ) ≤ 4)
      have hprincipalPair :
          -4 * conjugateReciprocal - 2 * J * L ≤
            (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re := by
        calc
          -4 * conjugateReciprocal - 2 * J * L =
              -(4 * conjugateReciprocal) - 2 * J * L := by ring
          _ ≤ -(a / (a ^ 2 + 4 * rho.im ^ 2)) - 2 * J * L :=
            sub_le_sub_right (neg_le_neg hpoleCancel) _
          _ = -a / (a ^ 2 + 4 * rho.im ^ 2) - 2 * J * L := by ring
          _ ≤ (logDeriv
              (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re :=
            hprincipalLower
      calc
        _ = 4 * ((m - 1) * L + conjugateReciprocal - K * L) +
            (-4 * conjugateReciprocal - 2 * J * L) := by ring
        _ ≤ 4 * (logDeriv (DirichletCharacter.LFunction chi)
              ((sigma : ℂ) + rho.im * I)).re +
            (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re :=
          (add_le_add) hpairFour hprincipalPair
    have hmLpositive : 0 < m * L := mul_pos hmpos hLpos
    have : 3 * m * L + 3 * C <
        (4 * m - 4 - 4 * K - 2 * J) * L := by
      have hstronger :
          3 * C < (m - 4 - 4 * K - 2 * J) * L := by
        calc
          3 * C < (m / 2 - 4 - 4 * K - 2 * J) * L := hmarginLog
          _ < (m - 4 - 4 * K - 2 * J) * L := by
            nlinarith only [hmLpositive]
      calc
        3 * m * L + 3 * C = 3 * C + 3 * m * L := by ring
        _ < (m - 4 - 4 * K - 2 * J) * L + 3 * m * L :=
          by simpa [add_comm] using
            (add_lt_add_right hstronger (3 * m * L))
        _ = (4 * m - 4 - 4 * K - 2 * J) * L := by ring
    exact (not_lt_of_ge hlower) (hupper.trans this)

end

section
open Complex

end

section
open Complex

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi

end

section
open Complex

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
theorem exists_nat_nonprincipalNontrivialLFunctionZero_order_eq_one_of_sq_eq_one_of_im_eq_zero :
    ∃ M : ℕ, 2 ≤ M ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q) (rho : ℂ),
          chi ^ 2 = 1 →
            (chi ≠ 1 ∧
              DirichletCharacter.completedLFunction chi.primitiveCharacter rho = 0) →
              rho.im = 0 →
                1 - 1 / ((M : ℝ) ^ 2 *
                  Real.log ((q : ℝ) * (|rho.im| + 2))) ≤ rho.re →
                  analyticOrderNatAt
                    (DirichletCharacter.LFunction chi) rho = 1 := by
  obtain ⟨A, hA, hselected⟩ :=
    exists_nat_selectedNonprincipalNontrivialZeros_sum_sub_le_re_logDeriv_LFunction
  obtain ⟨B, hB, hprincipal⟩ :=
    exists_nat_neg_logDeriv_principal_LFunction_re_le_pole_add_log
  obtain ⟨C, hC, hzeta⟩ :=
    exists_pos_neg_logDeriv_riemannZeta_re_lt_inv_sub_one_add
  let K : ℝ := (16 * (A : ℝ) + 3) / 3
  let J : ℝ := 16 * (B : ℝ) + 1
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hJpos : 0 < J := by dsimp [J]; positivity
  have hlogTwo : 0 < Real.log 2 := Real.log_pos one_lt_two
  let R : ℝ := 2 * (4 + 4 * K + 2 * J + 3 * C / Real.log 2)
  let D : ℝ := max 2 (max (1 / Real.log 2) R)
  obtain ⟨M, hM⟩ := exists_nat_gt D
  let m : ℝ := M
  have hmTwo : (2 : ℝ) < m := by
    dsimp [m]
    exact (le_max_left 2 (max (1 / Real.log 2) R)).trans_lt
      (by simpa [D] using hM)
  have hMtwo : 2 ≤ M := by
    have hcast : (2 : ℝ) ≤ (M : ℝ) := by simpa [m] using hmTwo.le
    exact_mod_cast hcast
  have hmInvLog : 1 / Real.log 2 < m := by
    dsimp [m]
    exact ((le_max_left (1 / Real.log 2) R).trans
      (le_max_right 2 _)).trans_lt (by simpa [D] using hM)
  have hmThreshold : R < m := by
    dsimp [m]
    exact ((le_max_right (1 / Real.log 2) R).trans
      (le_max_right 2 _)).trans_lt (by simpa [D] using hM)
  have hmLogTwo : 1 < m * Real.log 2 := by
    calc
      1 = (1 / Real.log 2) * Real.log 2 := by field_simp
      _ < m * Real.log 2 := mul_lt_mul_of_pos_right hmInvLog hlogTwo
  have hmargin :
      3 * C / Real.log 2 < m / 2 - 4 - 4 * K - 2 * J := by
    dsimp [R] at hmThreshold
    linarith
  refine ⟨M, hMtwo, ?_⟩
  intro q _ chi rho hsquare hrho hgamma hbeta
  by_contra horderNe
  let Q : ℝ := (q : ℝ) * (|rho.im| + 2)
  let L : ℝ := Real.log Q
  let a : ℝ := 1 / (m * L)
  let sigma : ℝ := 1 + a
  let x : ℝ := sigma - rho.re
  have hQtwo : (2 : ℝ) ≤ Q := by
    simpa [Q] using two_le_level_height (q := q) rho.im
  have hlogLower : Real.log 2 ≤ L := by
    dsimp [L]
    exact Real.log_le_log zero_lt_two hQtwo
  have hLpos : 0 < L := hlogTwo.trans_le hlogLower
  have hmpos : 0 < m := by linarith
  have hmLpos : 0 < m * L := mul_pos hmpos hLpos
  have hmLone : 1 < m * L :=
    hmLogTwo.trans_le (mul_le_mul_of_nonneg_left hlogLower hmpos.le)
  have haPos : 0 < a := by dsimp [a]; positivity
  have haLtOne : a < 1 := by
    dsimp [a]
    rw [one_div]
    exact (inv_lt_one₀ hmLpos).2 hmLone
  have hsigmaOne : 1 < sigma := by dsimp [sigma]; linarith
  have hsigmaTwo : sigma < 2 := by dsimp [sigma]; linarith
  obtain ⟨hchi, hzero, hrhoPos, hrhoOne⟩ :=
    (isNonprincipalNontrivialLFunctionZero_iff chi rho).1 hrho
  have hbeta' : 1 - 1 / (m ^ 2 * L) ≤ rho.re := by
    simpa only [m, L, Q] using hbeta
  have hreciprocal : (m - 1) * L ≤ x⁻¹ := by
    simpa [x, sigma, a] using mul_sub_one_le_inv_one_add_inv_sub
      (m := m) (L := L) (beta := rho.re) hmTwo.le hLpos
        hbeta' hrhoOne
  have horderOne := one_le_LFunction_order_of_nonprincipal_zero hrho
  have horderTwo :
      2 ≤ analyticOrderNatAt
        (DirichletCharacter.LFunction chi) rho :=
    (Nat.two_le_iff _).2
      ⟨Nat.one_le_iff_ne_zero.mp horderOne, horderNe⟩
  let Ztwo : ℂ →₀ ℕ := Finsupp.single rho 2
  have hZtwoSupport :
      ∀ z ∈ Ztwo.support,
        (chi ≠ 1 ∧
          DirichletCharacter.completedLFunction chi.primitiveCharacter z = 0) ∧
          |z.im - rho.im| ≤ 1 := by
    intro z hz
    rw [Finsupp.support_single rho (by norm_num : (2 : ℕ) ≠ 0)] at hz
    simp only [Finset.mem_singleton] at hz
    subst z
    exact ⟨hrho, by simp⟩
  have hZtwoMult :
      ∀ z : ℂ,
        Ztwo z ≤ analyticOrderNatAt
          (DirichletCharacter.LFunction chi) z := by
    intro z
    by_cases hz : z = rho
    · subst z
      simpa [Ztwo] using horderTwo
    · simp [Ztwo, hz]
  have htwoRaw := hselected q chi hchi rho.im sigma Ztwo
    hsigmaOne.le hsigmaTwo.le hZtwoSupport hZtwoMult
  have hZtwoSum :
      Ztwo.sum (fun z n =>
        (n : ℝ) * (((((sigma : ℂ) + rho.im * I) - z)⁻¹).re)) =
          2 * x⁻¹ := by
    calc
      _ = ((2 : ℕ) : ℝ) *
          (((((sigma : ℂ) + rho.im * I) - rho)⁻¹).re) := by
        dsimp [Ztwo]
        exact Finsupp.sum_single_index (a := rho) (b := 2)
          (h := fun (z : ℂ) (n : ℕ) =>
            (n : ℝ) * (((((sigma : ℂ) + rho.im * I) - z)⁻¹).re))
          (by norm_num)
      _ = 2 * x⁻¹ := by rw [Nat.cast_ofNat, re_inv_same_height]
  change Ztwo.sum (fun z n =>
      (n : ℝ) * (((((sigma : ℂ) + rho.im * I) - z)⁻¹).re)) -
      (16 * (A : ℝ) + 3) * L / 3 ≤
    (logDeriv (DirichletCharacter.LFunction chi)
      ((sigma : ℂ) + rho.im * I)).re at htwoRaw
  have hresidual : (16 * (A : ℝ) + 3) * L / 3 = K * L := by
    dsimp [K]
    ring
  rw [hZtwoSum, hresidual] at htwoRaw
  have hchiLower :
      2 * (m - 1) * L - K * L ≤
        (logDeriv (DirichletCharacter.LFunction chi)
          ((sigma : ℂ) + rho.im * I)).re := by
    linarith
  let sTwo : ℂ := (sigma : ℂ) + (2 * rho.im : ℝ) * I
  have hsTwoNe : sTwo ≠ 1 := by
    intro heq
    have hre := congrArg Complex.re heq
    simp [sTwo] at hre
    linarith
  have hprincipalRaw := hprincipal q sTwo
    (by simpa [sTwo] using hsigmaOne.le)
    (by simpa [sTwo] using hsigmaTwo.le) hsTwoNe
  have hsTwoSub : sTwo - 1 =
      (a : ℂ) + (2 * rho.im : ℝ) * I := by
    apply Complex.ext <;> simp [sTwo, sigma]
  have hpoleRe : ((sTwo - 1)⁻¹).re = m * L := by
    rw [hsTwoSub, re_inv_add_two_mul_I, hgamma]
    norm_num
    dsimp [a]
    field_simp [hmpos.ne', hLpos.ne']
  have hdoubleLog :
      Real.log ((q : ℝ) * (|2 * rho.im| + 2)) ≤ 2 * L := by
    simpa [L, Q] using log_doubled_height_le_two_mul_log (q := q) rho.im
  have hsTwoIm : sTwo.im = 2 * rho.im := by simp [sTwo]
  have hprincipalLower :
      -m * L - 2 * J * L ≤
        (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re := by
    have hraw :
        (-logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re ≤
          ((sTwo - 1)⁻¹).re +
            J * Real.log ((q : ℝ) * (|2 * rho.im| + 2)) := by
      simpa [hsquare, J, hsTwoIm] using hprincipalRaw
    rw [hpoleRe] at hraw
    simp only [Complex.neg_re] at hraw
    have hJlog := mul_le_mul_of_nonneg_left hdoubleLog hJpos.le
    calc
      -m * L - 2 * J * L ≤
          -m * L -
            J * Real.log ((q : ℝ) * (|2 * rho.im| + 2)) := by
        nlinarith only [hJlog]
      _ ≤ (logDeriv
          (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re := by
        linarith only [hraw]
  have hphase := three_four_one_zeta_neg_logDeriv_LFunction_nonneg
    chi hsigmaOne rho.im
  have hevalOne :
      (sigma : ℂ) + I * rho.im = (sigma : ℂ) + rho.im * I := by ring
  have hevalTwo :
      (sigma : ℂ) + I * (2 * rho.im : ℝ) = sTwo := by
    dsimp [sTwo]
    ring
  rw [hevalOne, hevalTwo] at hphase
  simp only [Complex.neg_re] at hphase
  have hpoleSigma : (sigma - 1)⁻¹ = m * L := by
    have heq : sigma - 1 = (m * L)⁻¹ := by
      dsimp [sigma, a]
      rw [one_div]
      ring
    rw [heq, inv_inv]
  have hzetaBound := hzeta sigma hsigmaOne hsigmaTwo
  rw [hpoleSigma] at hzetaBound
  have hzetaBound' :
      -(logDeriv riemannZeta (sigma : ℂ)).re < m * L + C := by
    simpa only [Complex.neg_re] using hzetaBound
  have hupper :
      4 * (logDeriv (DirichletCharacter.LFunction chi)
          ((sigma : ℂ) + rho.im * I)).re +
        (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re <
          3 * m * L + 3 * C := by
    have hphaseUpper :
        4 * (logDeriv (DirichletCharacter.LFunction chi)
            ((sigma : ℂ) + rho.im * I)).re +
          (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re ≤
            3 * (-(logDeriv riemannZeta (sigma : ℂ)).re) := by
      linarith only [hphase]
    calc
      _ ≤ 3 * (-(logDeriv riemannZeta (sigma : ℂ)).re) := hphaseUpper
      _ < 3 * (m * L + C) :=
        mul_lt_mul_of_pos_left hzetaBound' (by norm_num)
      _ = 3 * m * L + 3 * C := by ring
  have hmarginPos : 0 < m / 2 - 4 - 4 * K - 2 * J :=
    (div_pos (mul_pos (by norm_num) hC) hlogTwo).trans hmargin
  have hmarginLog :
      3 * C < (m / 2 - 4 - 4 * K - 2 * J) * L := by
    calc
      3 * C = (3 * C / Real.log 2) * Real.log 2 := by field_simp
      _ < (m / 2 - 4 - 4 * K - 2 * J) * Real.log 2 :=
        mul_lt_mul_of_pos_right hmargin hlogTwo
      _ ≤ (m / 2 - 4 - 4 * K - 2 * J) * L :=
        mul_le_mul_of_nonneg_left hlogLower hmarginPos.le
  have hlower :
      (7 * m - 8 - 4 * K - 2 * J) * L ≤
        4 * (logDeriv (DirichletCharacter.LFunction chi)
            ((sigma : ℂ) + rho.im * I)).re +
          (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re := by
    nlinarith only [hchiLower, hprincipalLower]
  have hstrict :
      3 * m * L + 3 * C <
        (7 * m - 8 - 4 * K - 2 * J) * L := by
    nlinarith only [hmarginLog, hmTwo, hLpos]
  exact (not_lt_of_ge hlower) (hupper.trans hstrict)

end

section SquarePrincipalRealSimple
theorem near_one_of_le
    {m M : ℕ} {L beta : ℝ} (hm : 1 ≤ m) (hmM : m ≤ M)
    (hL : 0 < L)
    (hnear : 1 - 1 / ((M : ℝ) ^ 2 * L) ≤ beta) :
    1 - 1 / ((m : ℝ) ^ 2 * L) ≤ beta := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  refine le_trans ?_ hnear
  gcongr

end SquarePrincipalRealSimple

section

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
theorem exists_nat_nonprincipalNontrivialLFunctionZero_real_simple_of_sq_eq_one :
    ∃ M : ℕ, 2 ≤ M ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q) (rho : ℂ),
          chi ^ 2 = 1 →
            (chi ≠ 1 ∧
              DirichletCharacter.completedLFunction chi.primitiveCharacter rho = 0) →
              1 - 1 / ((M : ℝ) ^ 2 *
                Real.log ((q : ℝ) * (|rho.im| + 2))) ≤ rho.re →
                rho.im = 0 ∧
                  analyticOrderNatAt
                    (DirichletCharacter.LFunction chi) rho = 1 := by
  obtain ⟨Mnonreal, hMnonreal, hnonreal⟩ :=
    exists_nat_nonprincipalNontrivialLFunctionZero_im_eq_zero_of_sq_eq_one
  obtain ⟨Msimple, hMsimple, hsimple⟩ :=
    exists_nat_nonprincipalNontrivialLFunctionZero_order_eq_one_of_sq_eq_one_of_im_eq_zero
  let M := max Mnonreal Msimple
  have hMtwo : 2 ≤ M := hMnonreal.trans (le_max_left _ _)
  refine ⟨M, hMtwo, ?_⟩
  intro q _ chi rho hsquare hrho hnear
  let L : ℝ := Real.log ((q : ℝ) * (|rho.im| + 2))
  have hscale : (2 : ℝ) ≤ (q : ℝ) * (|rho.im| + 2) :=
    two_le_level_height (q := q) rho.im
  have hLpos : 0 < L := by
    dsimp [L]
    exact (Real.log_pos one_lt_two).trans_le
      (Real.log_le_log zero_lt_two hscale)
  have hnearNonreal :
      1 - 1 / ((Mnonreal : ℝ) ^ 2 * L) ≤ rho.re := by
    apply near_one_of_le (one_le_two.trans hMnonreal) (le_max_left _ _) hLpos
    simpa only [M, L] using hnear
  have him := hnonreal q chi rho hsquare hrho
    (by simpa only [L] using hnearNonreal)
  have hnearSimple :
      1 - 1 / ((Msimple : ℝ) ^ 2 * L) ≤ rho.re := by
    apply near_one_of_le (one_le_two.trans hMsimple) (le_max_right _ _) hLpos
    simpa only [M, L] using hnear
  exact ⟨him, hsimple q chi rho hsquare hrho him
    (by simpa only [L] using hnearSimple)⟩

end

section
open Complex

end

section
open Complex

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi

end

section
open Complex

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
theorem exists_nat_nonprincipalNontrivialLFunctionZero_eq_of_sq_eq_one_of_im_eq_zero :
    ∃ M : ℕ, 2 ≤ M ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q) (rho1 rho2 : ℂ),
          chi ^ 2 = 1 →
            (chi ≠ 1 ∧
              DirichletCharacter.completedLFunction chi.primitiveCharacter rho1 = 0) →
              (chi ≠ 1 ∧
                DirichletCharacter.completedLFunction chi.primitiveCharacter rho2 = 0) →
                rho1.im = 0 →
                  rho2.im = 0 →
                    1 - 1 / ((M : ℝ) ^ 2 *
                      Real.log ((q : ℝ) * (|rho1.im| + 2))) ≤ rho1.re →
                      1 - 1 / ((M : ℝ) ^ 2 *
                        Real.log ((q : ℝ) * (|rho2.im| + 2))) ≤ rho2.re →
                        rho1 = rho2 := by
  obtain ⟨A, hA, hselected⟩ :=
    exists_nat_selectedNonprincipalNontrivialZeros_sum_sub_le_re_logDeriv_LFunction
  obtain ⟨B, hB, hprincipal⟩ :=
    exists_nat_neg_logDeriv_principal_LFunction_re_le_pole_add_log
  obtain ⟨C, hC, hzeta⟩ :=
    exists_pos_neg_logDeriv_riemannZeta_re_lt_inv_sub_one_add
  let K : ℝ := (16 * (A : ℝ) + 3) / 3
  let J : ℝ := 16 * (B : ℝ) + 1
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hJpos : 0 < J := by dsimp [J]; positivity
  have hlogTwo : 0 < Real.log 2 := Real.log_pos one_lt_two
  let R : ℝ := 2 * (4 + 4 * K + 2 * J + 3 * C / Real.log 2)
  let D : ℝ := max 2 (max (1 / Real.log 2) R)
  obtain ⟨M, hM⟩ := exists_nat_gt D
  let m : ℝ := M
  have hmTwo : (2 : ℝ) < m := by
    dsimp [m]
    exact (le_max_left 2 (max (1 / Real.log 2) R)).trans_lt
      (by simpa [D] using hM)
  have hMtwo : 2 ≤ M := by
    have hcast : (2 : ℝ) ≤ (M : ℝ) := by simpa [m] using hmTwo.le
    exact_mod_cast hcast
  have hmInvLog : 1 / Real.log 2 < m := by
    dsimp [m]
    exact ((le_max_left (1 / Real.log 2) R).trans
      (le_max_right 2 _)).trans_lt (by simpa [D] using hM)
  have hmThreshold : R < m := by
    dsimp [m]
    exact ((le_max_right (1 / Real.log 2) R).trans
      (le_max_right 2 _)).trans_lt (by simpa [D] using hM)
  have hmLogTwo : 1 < m * Real.log 2 := by
    calc
      1 = (1 / Real.log 2) * Real.log 2 := by field_simp
      _ < m * Real.log 2 := mul_lt_mul_of_pos_right hmInvLog hlogTwo
  have hmargin :
      3 * C / Real.log 2 < m / 2 - 4 - 4 * K - 2 * J := by
    dsimp [R] at hmThreshold
    linarith
  refine ⟨M, hMtwo, ?_⟩
  intro q _ chi rho1 rho2 hsquare hrho1 hrho2 him1 him2 hbeta1 hbeta2
  by_contra hdistinct
  let Q : ℝ := (q : ℝ) * (|rho1.im| + 2)
  let L : ℝ := Real.log Q
  let a : ℝ := 1 / (m * L)
  let sigma : ℝ := 1 + a
  let x1 : ℝ := sigma - rho1.re
  let x2 : ℝ := sigma - rho2.re
  have hQtwo : (2 : ℝ) ≤ Q := by
    simpa [Q] using two_le_level_height (q := q) rho1.im
  have hlogLower : Real.log 2 ≤ L := by
    dsimp [L]
    exact Real.log_le_log zero_lt_two hQtwo
  have hLpos : 0 < L := hlogTwo.trans_le hlogLower
  have hmpos : 0 < m := by linarith
  have hmLpos : 0 < m * L := mul_pos hmpos hLpos
  have hmLone : 1 < m * L :=
    hmLogTwo.trans_le (mul_le_mul_of_nonneg_left hlogLower hmpos.le)
  have haPos : 0 < a := by dsimp [a]; positivity
  have haLtOne : a < 1 := by
    dsimp [a]
    rw [one_div]
    exact (inv_lt_one₀ hmLpos).2 hmLone
  have hsigmaOne : 1 < sigma := by dsimp [sigma]; linarith
  have hsigmaTwo : sigma < 2 := by dsimp [sigma]; linarith
  obtain ⟨hchi, _, _, hrho1One⟩ :=
    (isNonprincipalNontrivialLFunctionZero_iff chi rho1).1 hrho1
  obtain ⟨_, _, _, hrho2One⟩ :=
    (isNonprincipalNontrivialLFunctionZero_iff chi rho2).1 hrho2
  have hbeta1' : 1 - 1 / (m ^ 2 * L) ≤ rho1.re := by
    simpa only [m, L, Q] using hbeta1
  have hbeta2' : 1 - 1 / (m ^ 2 * L) ≤ rho2.re := by
    simpa only [m, L, Q, him1, him2, abs_zero] using hbeta2
  have hreciprocal1 : (m - 1) * L ≤ x1⁻¹ := by
    simpa [x1, sigma, a] using mul_sub_one_le_inv_one_add_inv_sub
      (m := m) (L := L) (beta := rho1.re) hmTwo.le hLpos
        hbeta1' hrho1One
  have hreciprocal2 : (m - 1) * L ≤ x2⁻¹ := by
    simpa [x2, sigma, a] using mul_sub_one_le_inv_one_add_inv_sub
      (m := m) (L := L) (beta := rho2.re) hmTwo.le hLpos
        hbeta2' hrho2One
  let Zpair : ℂ →₀ ℕ :=
    Finsupp.single rho1 1 + Finsupp.single rho2 1
  have hlocal : |rho2.im - rho1.im| ≤ 1 := by simp [him1, him2]
  have hZpairSupport :
      ∀ z ∈ Zpair.support,
        (chi ≠ 1 ∧
          DirichletCharacter.completedLFunction chi.primitiveCharacter z = 0) ∧
          |z.im - rho1.im| ≤ 1 := by
    intro z hz
    rw [Finsupp.support_single_add_single hdistinct one_ne_zero one_ne_zero] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ⟨hrho1, by simp⟩
    · exact ⟨hrho2, hlocal⟩
  have horder1 := one_le_LFunction_order_of_nonprincipal_zero hrho1
  have horder2 := one_le_LFunction_order_of_nonprincipal_zero hrho2
  have hZpairMult :
      ∀ z : ℂ,
        Zpair z ≤ analyticOrderNatAt
          (DirichletCharacter.LFunction chi) z := by
    intro z
    by_cases hz1 : z = rho1
    · subst z
      simpa [Zpair, hdistinct, Ne.symm hdistinct] using horder1
    · by_cases hz2 : z = rho2
      · subst z
        simpa [Zpair, hdistinct, Ne.symm hdistinct] using horder2
      · simp [Zpair, hz1, hz2]
  have hpairRaw := hselected q chi hchi rho1.im sigma Zpair
    hsigmaOne.le hsigmaTwo.le hZpairSupport hZpairMult
  have hsameHeight : rho1.im = rho2.im := him1.trans him2.symm
  have hZpairSum :
      Zpair.sum (fun z n =>
        (n : ℝ) * (((((sigma : ℂ) + rho1.im * I) - z)⁻¹).re)) =
          x1⁻¹ + x2⁻¹ := by
    dsimp [Zpair]
    rw [Finsupp.sum_single_add_single rho1 rho2 1 1 _ hdistinct]
    · simp only [Nat.cast_one, one_mul]
      rw [re_inv_same_height, hsameHeight, re_inv_same_height]
    · intro z
      simp
  change Zpair.sum (fun z n =>
      (n : ℝ) * (((((sigma : ℂ) + rho1.im * I) - z)⁻¹).re)) -
      (16 * (A : ℝ) + 3) * L / 3 ≤
    (logDeriv (DirichletCharacter.LFunction chi)
      ((sigma : ℂ) + rho1.im * I)).re at hpairRaw
  have hresidual : (16 * (A : ℝ) + 3) * L / 3 = K * L := by
    dsimp [K]
    ring
  rw [hZpairSum, hresidual] at hpairRaw
  have hchiLower :
      2 * (m - 1) * L - K * L ≤
        (logDeriv (DirichletCharacter.LFunction chi)
          ((sigma : ℂ) + rho1.im * I)).re := by
    linarith only [hpairRaw, hreciprocal1, hreciprocal2]
  let sTwo : ℂ := (sigma : ℂ) + (2 * rho1.im : ℝ) * I
  have hsTwoNe : sTwo ≠ 1 := by
    intro heq
    have hre := congrArg Complex.re heq
    simp [sTwo] at hre
    linarith
  have hprincipalRaw := hprincipal q sTwo
    (by simpa [sTwo] using hsigmaOne.le)
    (by simpa [sTwo] using hsigmaTwo.le) hsTwoNe
  have hsTwoSub : sTwo - 1 =
      (a : ℂ) + (2 * rho1.im : ℝ) * I := by
    apply Complex.ext <;> simp [sTwo, sigma]
  have hpoleRe : ((sTwo - 1)⁻¹).re = m * L := by
    rw [hsTwoSub, re_inv_add_two_mul_I, him1]
    norm_num
    dsimp [a]
    field_simp [hmpos.ne', hLpos.ne']
  have hdoubleLog :
      Real.log ((q : ℝ) * (|2 * rho1.im| + 2)) ≤ 2 * L := by
    simpa [L, Q] using log_doubled_height_le_two_mul_log (q := q) rho1.im
  have hsTwoIm : sTwo.im = 2 * rho1.im := by simp [sTwo]
  have hprincipalLower :
      -m * L - 2 * J * L ≤
        (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re := by
    have hraw :
        (-logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re ≤
          ((sTwo - 1)⁻¹).re +
            J * Real.log ((q : ℝ) * (|2 * rho1.im| + 2)) := by
      simpa [hsquare, J, hsTwoIm] using hprincipalRaw
    rw [hpoleRe] at hraw
    simp only [Complex.neg_re] at hraw
    have hJlog := mul_le_mul_of_nonneg_left hdoubleLog hJpos.le
    calc
      -m * L - 2 * J * L ≤
          -m * L - J * Real.log ((q : ℝ) * (|2 * rho1.im| + 2)) := by
        nlinarith only [hJlog]
      _ ≤ (logDeriv
          (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re := by
        linarith only [hraw]
  have hphase := three_four_one_zeta_neg_logDeriv_LFunction_nonneg
    chi hsigmaOne rho1.im
  have hevalOne :
      (sigma : ℂ) + I * rho1.im = (sigma : ℂ) + rho1.im * I := by ring
  have hevalTwo :
      (sigma : ℂ) + I * (2 * rho1.im : ℝ) = sTwo := by
    dsimp [sTwo]
    ring
  rw [hevalOne, hevalTwo] at hphase
  simp only [Complex.neg_re] at hphase
  have hpoleSigma : (sigma - 1)⁻¹ = m * L := by
    have heq : sigma - 1 = (m * L)⁻¹ := by
      dsimp [sigma, a]
      rw [one_div]
      ring
    rw [heq, inv_inv]
  have hzetaBound := hzeta sigma hsigmaOne hsigmaTwo
  rw [hpoleSigma] at hzetaBound
  have hzetaBound' :
      -(logDeriv riemannZeta (sigma : ℂ)).re < m * L + C := by
    simpa only [Complex.neg_re] using hzetaBound
  have hupper :
      4 * (logDeriv (DirichletCharacter.LFunction chi)
          ((sigma : ℂ) + rho1.im * I)).re +
        (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re <
          3 * m * L + 3 * C := by
    have hphaseUpper :
        4 * (logDeriv (DirichletCharacter.LFunction chi)
            ((sigma : ℂ) + rho1.im * I)).re +
          (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re ≤
            3 * (-(logDeriv riemannZeta (sigma : ℂ)).re) := by
      linarith only [hphase]
    calc
      _ ≤ 3 * (-(logDeriv riemannZeta (sigma : ℂ)).re) := hphaseUpper
      _ < 3 * (m * L + C) :=
        mul_lt_mul_of_pos_left hzetaBound' (by norm_num)
      _ = 3 * m * L + 3 * C := by ring
  have hmarginPos : 0 < m / 2 - 4 - 4 * K - 2 * J :=
    (div_pos (mul_pos (by norm_num) hC) hlogTwo).trans hmargin
  have hmarginLog :
      3 * C < (m / 2 - 4 - 4 * K - 2 * J) * L := by
    calc
      3 * C = (3 * C / Real.log 2) * Real.log 2 := by field_simp
      _ < (m / 2 - 4 - 4 * K - 2 * J) * Real.log 2 :=
        mul_lt_mul_of_pos_right hmargin hlogTwo
      _ ≤ (m / 2 - 4 - 4 * K - 2 * J) * L :=
        mul_le_mul_of_nonneg_left hlogLower hmarginPos.le
  have hlower :
      (7 * m - 8 - 4 * K - 2 * J) * L ≤
        4 * (logDeriv (DirichletCharacter.LFunction chi)
            ((sigma : ℂ) + rho1.im * I)).re +
          (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re := by
    nlinarith only [hchiLower, hprincipalLower]
  have hstrict :
      3 * m * L + 3 * C <
        (7 * m - 8 - 4 * K - 2 * J) * L := by
    nlinarith only [hmarginLog, hmTwo, hLpos]
  exact (not_lt_of_ge hlower) (hupper.trans hstrict)

end

section

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
theorem exists_nat_nonprincipalNontrivialLFunctionZero_eq_of_sq_eq_one :
    ∃ M : ℕ, 2 ≤ M ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q) (rho1 rho2 : ℂ),
          chi ^ 2 = 1 →
            (chi ≠ 1 ∧
              DirichletCharacter.completedLFunction chi.primitiveCharacter rho1 = 0) →
              (chi ≠ 1 ∧
                DirichletCharacter.completedLFunction chi.primitiveCharacter rho2 = 0) →
                1 - 1 / ((M : ℝ) ^ 2 *
                  Real.log ((q : ℝ) * (|rho1.im| + 2))) ≤ rho1.re →
                  1 - 1 / ((M : ℝ) ^ 2 *
                    Real.log ((q : ℝ) * (|rho2.im| + 2))) ≤ rho2.re →
                    rho1 = rho2 := by
  obtain ⟨Mreal, hMreal, hreal⟩ :=
    exists_nat_nonprincipalNontrivialLFunctionZero_real_simple_of_sq_eq_one
  obtain ⟨Mpair, hMpair, hpair⟩ :=
    exists_nat_nonprincipalNontrivialLFunctionZero_eq_of_sq_eq_one_of_im_eq_zero
  let M := max Mreal Mpair
  have hMtwo : 2 ≤ M := hMreal.trans (le_max_left _ _)
  refine ⟨M, hMtwo, ?_⟩
  intro q _ chi rho1 rho2 hsquare hrho1 hrho2 hnear1 hnear2
  let L1 : ℝ := Real.log ((q : ℝ) * (|rho1.im| + 2))
  let L2 : ℝ := Real.log ((q : ℝ) * (|rho2.im| + 2))
  have hL1pos : 0 < L1 := by
    dsimp [L1]
    exact (Real.log_pos one_lt_two).trans_le
      (Real.log_le_log zero_lt_two (two_le_level_height (q := q) rho1.im))
  have hL2pos : 0 < L2 := by
    dsimp [L2]
    exact (Real.log_pos one_lt_two).trans_le
      (Real.log_le_log zero_lt_two (two_le_level_height (q := q) rho2.im))
  have hnearReal1 : 1 - 1 / ((Mreal : ℝ) ^ 2 * L1) ≤ rho1.re := by
    apply near_one_of_le (one_le_two.trans hMreal) (le_max_left _ _) hL1pos
    simpa only [M, L1] using hnear1
  have hnearReal2 : 1 - 1 / ((Mreal : ℝ) ^ 2 * L2) ≤ rho2.re := by
    apply near_one_of_le (one_le_two.trans hMreal) (le_max_left _ _) hL2pos
    simpa only [M, L2] using hnear2
  have him1 := (hreal q chi rho1 hsquare hrho1
    (by simpa only [L1] using hnearReal1)).1
  have him2 := (hreal q chi rho2 hsquare hrho2
    (by simpa only [L2] using hnearReal2)).1
  have hnearPair1 : 1 - 1 / ((Mpair : ℝ) ^ 2 * L1) ≤ rho1.re := by
    apply near_one_of_le (one_le_two.trans hMpair) (le_max_right _ _) hL1pos
    simpa only [M, L1] using hnear1
  have hnearPair2 : 1 - 1 / ((Mpair : ℝ) ^ 2 * L2) ≤ rho2.re := by
    apply near_one_of_le (one_le_two.trans hMpair) (le_max_right _ _) hL2pos
    simpa only [M, L2] using hnear2
  exact hpair q chi rho1 rho2 hsquare hrho1 hrho2 him1 him2
    (by simpa only [L1] using hnearPair1)
    (by simpa only [L2] using hnearPair2)

end

section
open ArithmeticFunction Complex

section CrossCharacterPositivity
theorem four_factor_character_phase_nonneg
    {N n : ℕ} (chi1 chi2 : DirichletCharacter ℂ N)
    (hsquare1 : chi1 ^ 2 = 1) (hsquare2 : chi2 ^ 2 = 1) :
    0 ≤ ((1 : DirichletCharacter ℂ N) n).re + (chi1 n).re +
      (chi2 n).re + ((chi1 * chi2) n).re := by
  by_cases hunit : IsUnit (n : ZMod N)
  · have hsq1 : chi1 n ^ 2 = 1 := by
      rw [← chi1.pow_apply' two_ne_zero, hsquare1,
        MulChar.one_apply hunit]
    have hsq2 : chi2 n ^ 2 = 1 := by
      rw [← chi2.pow_apply' two_ne_zero, hsquare2,
        MulChar.one_apply hunit]
    rcases sq_eq_one_iff.mp hsq1 with h1 | h1 <;>
      rcases sq_eq_one_iff.mp hsq2 with h2 | h2 <;>
      rw [MulChar.one_apply hunit, MulChar.mul_apply, h1, h2] <;>
      norm_num
  · simp [MulChar.map_nonunit, hunit]

theorem four_factor_neg_logDeriv_LSeries_nonneg
    {N : ℕ} (chi1 chi2 : DirichletCharacter ℂ N)
    (hsquare1 : chi1 ^ 2 = 1) (hsquare2 : chi2 ^ 2 = 1)
    {sigma : ℝ} (hsigma : 1 < sigma) :
    0 ≤ (-logDeriv (LSeries (fun n : ℕ =>
        (1 : DirichletCharacter ℂ N) n)) (sigma : ℂ)).re +
      (-logDeriv (LSeries (fun n : ℕ => chi1 n)) (sigma : ℂ)).re +
      (-logDeriv (LSeries (fun n : ℕ => chi2 n)) (sigma : ℂ)).re +
      (-logDeriv (LSeries (fun n : ℕ => (chi1 * chi2) n))
        (sigma : ℂ)).re := by
  have hseries (chi : DirichletCharacter ℂ N) :
      (-logDeriv (LSeries (fun n : ℕ => chi n)) (sigma : ℂ)).re =
        ∑' n : ℕ, vonMangoldt n * (n : ℝ) ^ (-sigma) *
          (chi n).re := by
    simpa using re_neg_logDeriv_LSeries_eq_phase_tsum chi hsigma 0
  rw [hseries (1 : DirichletCharacter ℂ N), hseries chi1,
    hseries chi2, hseries (chi1 * chi2)]
  have hsum (chi : DirichletCharacter ℂ N) :
      Summable fun n : ℕ =>
        vonMangoldt n * (n : ℝ) ^ (-sigma) * (chi n).re := by
    simpa using
      summable_vonMangoldt_rpow_mul_character_phase chi hsigma 0
  rw [← (hsum (1 : DirichletCharacter ℂ N)).tsum_add (hsum chi1),
    ← ((hsum (1 : DirichletCharacter ℂ N)).add (hsum chi1)).tsum_add
      (hsum chi2),
    ← (((hsum (1 : DirichletCharacter ℂ N)).add (hsum chi1)).add
      (hsum chi2)).tsum_add (hsum (chi1 * chi2))]
  refine tsum_nonneg fun n => ?_
  have hweight : 0 ≤ vonMangoldt n * (n : ℝ) ^ (-sigma) :=
    mul_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hphase :=
    four_factor_character_phase_nonneg chi1 chi2 hsquare1 hsquare2 (n := n)
  calc
    0 ≤ (vonMangoldt n * (n : ℝ) ^ (-sigma)) *
        (((1 : DirichletCharacter ℂ N) n).re + (chi1 n).re +
          (chi2 n).re + ((chi1 * chi2) n).re) :=
      mul_nonneg hweight hphase
    _ = vonMangoldt n * (n : ℝ) ^ (-sigma) *
          ((1 : DirichletCharacter ℂ N) n).re +
        vonMangoldt n * (n : ℝ) ^ (-sigma) * (chi1 n).re +
        vonMangoldt n * (n : ℝ) ^ (-sigma) * (chi2 n).re +
        vonMangoldt n * (n : ℝ) ^ (-sigma) *
          ((chi1 * chi2) n).re := by ring

theorem four_factor_zeta_neg_logDeriv_LSeries_nonneg
    {N : ℕ} (chi1 chi2 : DirichletCharacter ℂ N)
    (hsquare1 : chi1 ^ 2 = 1) (hsquare2 : chi2 ^ 2 = 1)
    {sigma : ℝ} (hsigma : 1 < sigma) :
    0 ≤ (-logDeriv riemannZeta (sigma : ℂ)).re +
      (-logDeriv (LSeries (fun n : ℕ => chi1 n)) (sigma : ℂ)).re +
      (-logDeriv (LSeries (fun n : ℕ => chi2 n)) (sigma : ℂ)).re +
      (-logDeriv (LSeries (fun n : ℕ => (chi1 * chi2) n))
        (sigma : ℂ)).re := by
  have hpos := four_factor_neg_logDeriv_LSeries_nonneg
    chi1 chi2 hsquare1 hsquare2 hsigma
  have hle := neg_logDeriv_principal_LSeries_re_le_riemannZeta
    (N := N) hsigma
  linarith

theorem four_factor_zeta_neg_logDeriv_LFunction_nonneg
    {N : ℕ} [NeZero N]
    (chi1 chi2 : DirichletCharacter ℂ N)
    (hsquare1 : chi1 ^ 2 = 1) (hsquare2 : chi2 ^ 2 = 1)
    {sigma : ℝ} (hsigma : 1 < sigma) :
    0 ≤ (-logDeriv riemannZeta (sigma : ℂ)).re +
      (-logDeriv (DirichletCharacter.LFunction chi1) (sigma : ℂ)).re +
      (-logDeriv (DirichletCharacter.LFunction chi2) (sigma : ℂ)).re +
      (-logDeriv (DirichletCharacter.LFunction (chi1 * chi2))
        (sigma : ℂ)).re := by
  rw [neg_logDeriv_LFunction_eq_LSeries chi1 (by simpa using hsigma),
    neg_logDeriv_LFunction_eq_LSeries chi2 (by simpa using hsigma),
    neg_logDeriv_LFunction_eq_LSeries (chi1 * chi2)
      (by simpa using hsigma)]
  exact four_factor_zeta_neg_logDeriv_LSeries_nonneg
    chi1 chi2 hsquare1 hsquare2 hsigma

end CrossCharacterPositivity

theorem four_factor_logDeriv_le_neg_logDeriv_riemannZeta
    {q : ℕ} [NeZero q]
    (chi1 chi2 : DirichletCharacter ℂ q)
    (hsquare1 : chi1 ^ 2 = 1) (hsquare2 : chi2 ^ 2 = 1)
    {sigma : ℝ} (hsigma : 1 < sigma) :
    (logDeriv (DirichletCharacter.LFunction chi1) (sigma : ℂ)).re +
        (logDeriv (DirichletCharacter.LFunction chi2) (sigma : ℂ)).re +
          (logDeriv (DirichletCharacter.LFunction (chi1 * chi2))
            (sigma : ℂ)).re ≤
      (-logDeriv riemannZeta (sigma : ℂ)).re := by
  have hpos := four_factor_zeta_neg_logDeriv_LFunction_nonneg
    chi1 chi2 hsquare1 hsquare2 hsigma
  simp only [Complex.neg_re] at hpos ⊢
  linarith

end

section
open Complex

section SquarePrincipalCharacterUniqueness

theorem mul_ne_one_of_sq_eq_one_of_ne
    {q : ℕ} {chi1 chi2 : DirichletCharacter ℂ q}
    (hsquare1 : chi1 ^ 2 = 1) (hne : chi1 ≠ chi2) :
    chi1 * chi2 ≠ 1 := by
  intro hproduct
  have hself : chi1⁻¹ = chi1 :=
    inv_eq_of_mul_eq_one_right (by simpa [pow_two] using hsquare1)
  have hother : chi1⁻¹ = chi2 := inv_eq_of_mul_eq_one_right hproduct
  exact hne (hself.symm.trans hother)

end SquarePrincipalCharacterUniqueness
end

section
open Complex

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi

end

section
open Complex

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
theorem exists_nat_nonprincipalNontrivialLFunctionZero_character_eq_of_sq_eq_one_of_im_eq_zero :
    ∃ M : ℕ, 2 ≤ M ∧
      ∀ (q : ℕ) [NeZero q]
        (chi1 chi2 : DirichletCharacter ℂ q) (rho1 rho2 : ℂ),
          chi1 ^ 2 = 1 →
            chi2 ^ 2 = 1 →
              (chi1 ≠ 1 ∧
                DirichletCharacter.completedLFunction chi1.primitiveCharacter rho1 = 0) →
                (chi2 ≠ 1 ∧
                  DirichletCharacter.completedLFunction chi2.primitiveCharacter rho2 = 0) →
                  rho1.im = 0 →
                    rho2.im = 0 →
                      1 - 1 / ((M : ℝ) ^ 2 *
                        Real.log ((q : ℝ) * (|rho1.im| + 2))) ≤ rho1.re →
                        1 - 1 / ((M : ℝ) ^ 2 *
                          Real.log ((q : ℝ) * (|rho2.im| + 2))) ≤ rho2.re →
                          chi1 = chi2 := by
  obtain ⟨A, _, hselected⟩ :=
    exists_nat_selectedNonprincipalNontrivialZeros_sum_sub_le_re_logDeriv_LFunction
  obtain ⟨C, hC, hzeta⟩ :=
    exists_pos_neg_logDeriv_riemannZeta_re_lt_inv_sub_one_add
  let K : ℝ := (16 * (A : ℝ) + 3) / 3
  have hlogTwo : 0 < Real.log 2 := Real.log_pos one_lt_two
  let R : ℝ := 2 + 3 * K + C / Real.log 2
  let D : ℝ := max 2 (max (1 / Real.log 2) R)
  obtain ⟨M, hM⟩ := exists_nat_gt D
  let m : ℝ := M
  have hmTwo : (2 : ℝ) < m := by
    dsimp [m]
    exact (le_max_left 2 (max (1 / Real.log 2) R)).trans_lt
      (by simpa [D] using hM)
  have hMtwo : 2 ≤ M := by
    have hcast : (2 : ℝ) ≤ (M : ℝ) := by simpa [m] using hmTwo.le
    exact_mod_cast hcast
  have hmInvLog : 1 / Real.log 2 < m := by
    dsimp [m]
    exact ((le_max_left (1 / Real.log 2) R).trans
      (le_max_right 2 _)).trans_lt (by simpa [D] using hM)
  have hmThreshold : R < m := by
    dsimp [m]
    exact ((le_max_right (1 / Real.log 2) R).trans
      (le_max_right 2 _)).trans_lt (by simpa [D] using hM)
  have hmLogTwo : 1 < m * Real.log 2 := by
    calc
      1 = (1 / Real.log 2) * Real.log 2 := by field_simp
      _ < m * Real.log 2 := mul_lt_mul_of_pos_right hmInvLog hlogTwo
  have hmargin : C / Real.log 2 < m - 2 - 3 * K := by
    dsimp [R] at hmThreshold
    linarith
  refine ⟨M, hMtwo, ?_⟩
  intro q _ chi1 chi2 rho1 rho2 hsquare1 hsquare2 hrho1 hrho2
    him1 him2 hbeta1 hbeta2
  by_contra hne
  have hproduct : chi1 * chi2 ≠ 1 :=
    mul_ne_one_of_sq_eq_one_of_ne hsquare1 hne
  let L : ℝ := Real.log ((q : ℝ) * 2)
  let a : ℝ := 1 / (m * L)
  let sigma : ℝ := 1 + a
  have hscale : (2 : ℝ) ≤ (q : ℝ) * 2 := by
    simpa using two_le_level_height (q := q) 0
  have hlogLower : Real.log 2 ≤ L := by
    dsimp [L]
    exact Real.log_le_log zero_lt_two hscale
  have hLpos : 0 < L := hlogTwo.trans_le hlogLower
  have hmpos : 0 < m := by linarith
  have hmLpos : 0 < m * L := mul_pos hmpos hLpos
  have hmLone : 1 < m * L :=
    hmLogTwo.trans_le (mul_le_mul_of_nonneg_left hlogLower hmpos.le)
  have haPos : 0 < a := by dsimp [a]; positivity
  have haLtOne : a < 1 := by
    dsimp [a]
    rw [one_div]
    exact (inv_lt_one₀ hmLpos).2 hmLone
  have hsigmaOne : 1 < sigma := by dsimp [sigma]; linarith
  have hsigmaTwo : sigma < 2 := by dsimp [sigma]; linarith
  obtain ⟨hchi1, _, _, hrho1One⟩ :=
    (isNonprincipalNontrivialLFunctionZero_iff chi1 rho1).1 hrho1
  obtain ⟨hchi2, _, _, hrho2One⟩ :=
    (isNonprincipalNontrivialLFunctionZero_iff chi2 rho2).1 hrho2
  have hbeta1' : 1 - 1 / (m ^ 2 * L) ≤ rho1.re := by
    simpa [m, L, him1] using hbeta1
  have hbeta2' : 1 - 1 / (m ^ 2 * L) ≤ rho2.re := by
    simpa [m, L, him2] using hbeta2
  have hreciprocal1 :
      (m - 1) * L ≤ (sigma - rho1.re)⁻¹ := by
    simpa [sigma, a] using mul_sub_one_le_inv_one_add_inv_sub
      (m := m) (L := L) (beta := rho1.re) hmTwo.le hLpos
        hbeta1' hrho1One
  have hreciprocal2 :
      (m - 1) * L ≤ (sigma - rho2.re)⁻¹ := by
    simpa [sigma, a] using mul_sub_one_le_inv_one_add_inv_sub
      (m := m) (L := L) (beta := rho2.re) hmTwo.le hLpos
        hbeta2' hrho2One
  have hresidual : (16 * (A : ℝ) + 3) * L / 3 = K * L := by
    dsimp [K]
    ring
  have hcharLower (chi : DirichletCharacter ℂ q) (rho : ℂ)
      (hchi : chi ≠ 1)
      (hrho : (chi ≠ 1 ∧
                DirichletCharacter.completedLFunction chi.primitiveCharacter rho = 0))
      (him : rho.im = 0)
      (hreciprocal : (m - 1) * L ≤ (sigma - rho.re)⁻¹) :
      (m - 1 - K) * L ≤
        (logDeriv (DirichletCharacter.LFunction chi) (sigma : ℂ)).re := by
    let Zone : ℂ →₀ ℕ := Finsupp.single rho 1
    have hZoneSupport :
        ∀ z ∈ Zone.support,
          (chi ≠ 1 ∧
            DirichletCharacter.completedLFunction chi.primitiveCharacter z = 0) ∧
            |z.im - 0| ≤ 1 := by
      intro z hz
      rw [Finsupp.support_single rho one_ne_zero] at hz
      simp only [Finset.mem_singleton] at hz
      subst z
      exact ⟨hrho, by simp [him]⟩
    have horder := one_le_LFunction_order_of_nonprincipal_zero hrho
    have hZoneMult :
        ∀ z : ℂ,
          Zone z ≤ analyticOrderNatAt
            (DirichletCharacter.LFunction chi) z := by
      intro z
      by_cases hz : z = rho
      · subst z
        simpa [Zone] using horder
      · simp [Zone, hz]
    have hraw := hselected q chi hchi 0 sigma Zone
      hsigmaOne.le hsigmaTwo.le hZoneSupport hZoneMult
    simp only [abs_zero, zero_add] at hraw
    change Zone.sum (fun z n =>
        (n : ℝ) * (((((sigma : ℂ) + (0 : ℝ) * I - z)⁻¹).re))) -
        (16 * (A : ℝ) + 3) * L / 3 ≤
      (logDeriv (DirichletCharacter.LFunction chi)
        ((sigma : ℂ) + (0 : ℝ) * I)).re at hraw
    have hZoneSum :
        Zone.sum (fun z n =>
          (n : ℝ) *
            (((((sigma : ℂ) + (0 : ℝ) * I - z)⁻¹).re))) =
            (sigma - rho.re)⁻¹ := by
      calc
        _ = ((1 : ℕ) : ℝ) *
            ((((sigma : ℂ) + (0 : ℝ) * I - rho)⁻¹).re) := by
          dsimp [Zone]
          exact Finsupp.sum_single_index (a := rho) (b := 1)
            (h := fun (z : ℂ) (n : ℕ) =>
              (n : ℝ) *
                (((((sigma : ℂ) + (0 : ℝ) * I - z)⁻¹).re)))
            (by norm_num)
        _ = (sigma - rho.re)⁻¹ := by
          rw [Nat.cast_one, one_mul]
          simpa [him] using re_inv_same_height sigma rho
    rw [hZoneSum, hresidual] at hraw
    have hraw' :
        (sigma - rho.re)⁻¹ - K * L ≤
          (logDeriv (DirichletCharacter.LFunction chi) (sigma : ℂ)).re := by
      simpa using hraw
    nlinarith only [hreciprocal, hraw']
  have hchi1Lower :=
    hcharLower chi1 rho1 hchi1 hrho1 him1 hreciprocal1
  have hchi2Lower :=
    hcharLower chi2 rho2 hchi2 hrho2 him2 hreciprocal2
  let Zempty : ℂ →₀ ℕ := 0
  have hEmptySupport :
      ∀ z ∈ Zempty.support,
        ((chi1 * chi2) ≠ 1 ∧
          DirichletCharacter.completedLFunction (chi1 * chi2).primitiveCharacter z = 0) ∧
          |z.im - 0| ≤ 1 := by
    intro z hz
    simp [Zempty] at hz
  have hEmptyMult :
      ∀ z : ℂ,
        Zempty z ≤ analyticOrderNatAt
          (DirichletCharacter.LFunction (chi1 * chi2)) z := by
    intro z
    simp [Zempty]
  have hproductRaw := hselected q (chi1 * chi2) hproduct 0 sigma Zempty
    hsigmaOne.le hsigmaTwo.le hEmptySupport hEmptyMult
  simp only [abs_zero, zero_add] at hproductRaw
  change Zempty.sum (fun z n =>
      (n : ℝ) *
        (((((sigma : ℂ) + (0 : ℝ) * I - z)⁻¹).re))) -
      (16 * (A : ℝ) + 3) * L / 3 ≤
    (logDeriv (DirichletCharacter.LFunction (chi1 * chi2))
      ((sigma : ℂ) + (0 : ℝ) * I)).re at hproductRaw
  have hproductLower :
      -K * L ≤
        (logDeriv (DirichletCharacter.LFunction (chi1 * chi2))
          (sigma : ℂ)).re := by
    rw [show Zempty.sum (fun z n =>
        (n : ℝ) *
          (((((sigma : ℂ) + (0 : ℝ) * I - z)⁻¹).re))) = 0 by
          simp [Zempty],
      hresidual] at hproductRaw
    simpa using hproductRaw
  have hfour := four_factor_logDeriv_le_neg_logDeriv_riemannZeta
    chi1 chi2 hsquare1 hsquare2 hsigmaOne
  have hpoleSigma : (sigma - 1)⁻¹ = m * L := by
    have heq : sigma - 1 = (m * L)⁻¹ := by
      dsimp [sigma, a]
      rw [one_div]
      ring
    rw [heq, inv_inv]
  have hzetaBound := hzeta sigma hsigmaOne hsigmaTwo
  rw [hpoleSigma] at hzetaBound
  have hzetaUpper :
      (-logDeriv riemannZeta (sigma : ℂ)).re < m * L + C :=
    hzetaBound
  have hlower :
      (2 * m - 2 - 3 * K) * L ≤
        (logDeriv (DirichletCharacter.LFunction chi1) (sigma : ℂ)).re +
          (logDeriv (DirichletCharacter.LFunction chi2) (sigma : ℂ)).re +
            (logDeriv (DirichletCharacter.LFunction (chi1 * chi2))
              (sigma : ℂ)).re := by
    nlinarith only [hchi1Lower, hchi2Lower, hproductLower]
  have hsumUpper :
      (logDeriv (DirichletCharacter.LFunction chi1) (sigma : ℂ)).re +
          (logDeriv (DirichletCharacter.LFunction chi2) (sigma : ℂ)).re +
            (logDeriv (DirichletCharacter.LFunction (chi1 * chi2))
              (sigma : ℂ)).re < m * L + C :=
    hfour.trans_lt hzetaUpper
  have hmarginPos : 0 < m - 2 - 3 * K :=
    (div_pos hC hlogTwo).trans hmargin
  have hmarginLog : C < (m - 2 - 3 * K) * L := by
    calc
      C = (C / Real.log 2) * Real.log 2 := by field_simp
      _ < (m - 2 - 3 * K) * Real.log 2 :=
        mul_lt_mul_of_pos_right hmargin hlogTwo
      _ ≤ (m - 2 - 3 * K) * L :=
        mul_le_mul_of_nonneg_left hlogLower hmarginPos.le
  have hstrict :
      m * L + C < (2 * m - 2 - 3 * K) * L := by
    nlinarith only [hmarginLog, hmpos, hLpos]
  exact (not_lt_of_ge hlower) (hsumUpper.trans hstrict)

theorem exists_nat_nonprincipalNontrivialLFunctionZero_character_eq_of_sq_eq_one :
    ∃ M : ℕ, 2 ≤ M ∧
      ∀ (q : ℕ) [NeZero q]
        (chi1 chi2 : DirichletCharacter ℂ q) (rho1 rho2 : ℂ),
          chi1 ^ 2 = 1 →
            chi2 ^ 2 = 1 →
              (chi1 ≠ 1 ∧
                DirichletCharacter.completedLFunction chi1.primitiveCharacter rho1 = 0) →
                (chi2 ≠ 1 ∧
                  DirichletCharacter.completedLFunction chi2.primitiveCharacter rho2 = 0) →
                  1 - 1 / ((M : ℝ) ^ 2 *
                    Real.log ((q : ℝ) * (|rho1.im| + 2))) ≤ rho1.re →
                    1 - 1 / ((M : ℝ) ^ 2 *
                      Real.log ((q : ℝ) * (|rho2.im| + 2))) ≤ rho2.re →
                      chi1 = chi2 := by
  obtain ⟨Mreal, hMreal, hreal⟩ :=
    exists_nat_nonprincipalNontrivialLFunctionZero_real_simple_of_sq_eq_one
  obtain ⟨Mchar, hMchar, hchar⟩ :=
    exists_nat_nonprincipalNontrivialLFunctionZero_character_eq_of_sq_eq_one_of_im_eq_zero
  let M := max Mreal Mchar
  have hMtwo : 2 ≤ M := hMreal.trans (le_max_left _ _)
  refine ⟨M, hMtwo, ?_⟩
  intro q _ chi1 chi2 rho1 rho2 hsquare1 hsquare2 hrho1 hrho2
    hnear1 hnear2
  let L1 : ℝ := Real.log ((q : ℝ) * (|rho1.im| + 2))
  let L2 : ℝ := Real.log ((q : ℝ) * (|rho2.im| + 2))
  have hscale1 : (2 : ℝ) ≤ (q : ℝ) * (|rho1.im| + 2) :=
    two_le_level_height (q := q) rho1.im
  have hscale2 : (2 : ℝ) ≤ (q : ℝ) * (|rho2.im| + 2) :=
    two_le_level_height (q := q) rho2.im
  have hL1pos : 0 < L1 := by
    dsimp [L1]
    exact (Real.log_pos one_lt_two).trans_le
      (Real.log_le_log zero_lt_two hscale1)
  have hL2pos : 0 < L2 := by
    dsimp [L2]
    exact (Real.log_pos one_lt_two).trans_le
      (Real.log_le_log zero_lt_two hscale2)
  have hnearReal1 :
      1 - 1 / ((Mreal : ℝ) ^ 2 * L1) ≤ rho1.re := by
    apply near_one_of_le (one_le_two.trans hMreal)
      (le_max_left _ _) hL1pos
    simpa only [M, L1] using hnear1
  have hnearReal2 :
      1 - 1 / ((Mreal : ℝ) ^ 2 * L2) ≤ rho2.re := by
    apply near_one_of_le (one_le_two.trans hMreal)
      (le_max_left _ _) hL2pos
    simpa only [M, L2] using hnear2
  have him1 := (hreal q chi1 rho1 hsquare1 hrho1
    (by simpa only [L1] using hnearReal1)).1
  have him2 := (hreal q chi2 rho2 hsquare2 hrho2
    (by simpa only [L2] using hnearReal2)).1
  have hnearChar1 :
      1 - 1 / ((Mchar : ℝ) ^ 2 * L1) ≤ rho1.re := by
    apply near_one_of_le (one_le_two.trans hMchar)
      (le_max_right _ _) hL1pos
    simpa only [M, L1] using hnear1
  have hnearChar2 :
      1 - 1 / ((Mchar : ℝ) ^ 2 * L2) ≤ rho2.re := by
    apply near_one_of_le (one_le_two.trans hMchar)
      (le_max_right _ _) hL2pos
    simpa only [M, L2] using hnear2
  exact hchar q chi1 chi2 rho1 rho2 hsquare1 hsquare2 hrho1 hrho2
    him1 him2 (by simpa only [L1] using hnearChar1)
      (by simpa only [L2] using hnearChar2)

end

section

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
theorem exists_nat_nonprincipalNontrivialLFunctionZero_sq_eq_one_real_simple :
    ∃ M : ℕ, 2 ≤ M ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q) (rho : ℂ),
          (chi ≠ 1 ∧
            DirichletCharacter.completedLFunction chi.primitiveCharacter rho = 0) →
            1 - 1 / ((M : ℝ) ^ 2 *
              Real.log ((q : ℝ) * (|rho.im| + 2))) ≤ rho.re →
              chi ^ 2 = 1 ∧
                rho.im = 0 ∧
                  analyticOrderNatAt
                    (DirichletCharacter.LFunction chi) rho = 1 := by
  obtain ⟨Mnonquad, hMnonquad, hnonquad⟩ :=
    exists_nat_nonprincipalNontrivialLFunctionZero_re_lt_of_sq_ne_one
  obtain ⟨Mreal, hMreal, hreal⟩ :=
    exists_nat_nonprincipalNontrivialLFunctionZero_real_simple_of_sq_eq_one
  let M := max Mnonquad Mreal
  have hMtwo : 2 ≤ M := hMnonquad.trans (le_max_left _ _)
  refine ⟨M, hMtwo, ?_⟩
  intro q _ chi rho hrho hnear
  let L : ℝ := Real.log ((q : ℝ) * (|rho.im| + 2))
  have hLpos : 0 < L := by
    dsimp [L]
    exact (Real.log_pos one_lt_two).trans_le
      (Real.log_le_log zero_lt_two (two_le_level_height (q := q) rho.im))
  have hnearNonquad :
      1 - 1 / ((Mnonquad : ℝ) ^ 2 * L) ≤ rho.re := by
    apply near_one_of_le (one_le_two.trans hMnonquad)
      (le_max_left _ _) hLpos
    simpa only [M, L] using hnear
  have hsquare : chi ^ 2 = 1 := by
    by_contra hsquare
    have hleft := hnonquad q chi rho hsquare hrho
    exact (not_lt_of_ge (by simpa only [L] using hnearNonquad)) hleft
  have hnearReal :
      1 - 1 / ((Mreal : ℝ) ^ 2 * L) ≤ rho.re := by
    apply near_one_of_le (one_le_two.trans hMreal)
      (le_max_right _ _) hLpos
    simpa only [M, L] using hnear
  have hrealSimple := hreal q chi rho hsquare hrho
    (by simpa only [L] using hnearReal)
  exact ⟨hsquare, hrealSimple.1, hrealSimple.2⟩

theorem exists_nat_nonprincipalNontrivialLFunctionZero_character_eq_and_zero_eq :
    ∃ M : ℕ, 2 ≤ M ∧
      ∀ (q : ℕ) [NeZero q]
        (chi1 chi2 : DirichletCharacter ℂ q) (rho1 rho2 : ℂ),
          (chi1 ≠ 1 ∧
            DirichletCharacter.completedLFunction chi1.primitiveCharacter rho1 = 0) →
            (chi2 ≠ 1 ∧
              DirichletCharacter.completedLFunction chi2.primitiveCharacter rho2 = 0) →
              1 - 1 / ((M : ℝ) ^ 2 *
                Real.log ((q : ℝ) * (|rho1.im| + 2))) ≤ rho1.re →
                1 - 1 / ((M : ℝ) ^ 2 *
                  Real.log ((q : ℝ) * (|rho2.im| + 2))) ≤ rho2.re →
                  chi1 = chi2 ∧ rho1 = rho2 := by
  obtain ⟨Mshape, hMshape, hshape⟩ :=
    exists_nat_nonprincipalNontrivialLFunctionZero_sq_eq_one_real_simple
  obtain ⟨Mchar, hMchar, hchar⟩ :=
    exists_nat_nonprincipalNontrivialLFunctionZero_character_eq_of_sq_eq_one
  obtain ⟨Mzero, hMzero, hzero⟩ :=
    exists_nat_nonprincipalNontrivialLFunctionZero_eq_of_sq_eq_one
  let M := max Mshape (max Mchar Mzero)
  have hMtwo : 2 ≤ M := hMshape.trans (le_max_left _ _)
  refine ⟨M, hMtwo, ?_⟩
  intro q _ chi1 chi2 rho1 rho2 hrho1 hrho2 hnear1 hnear2
  let L1 : ℝ := Real.log ((q : ℝ) * (|rho1.im| + 2))
  let L2 : ℝ := Real.log ((q : ℝ) * (|rho2.im| + 2))
  have hL1pos : 0 < L1 := by
    dsimp [L1]
    exact (Real.log_pos one_lt_two).trans_le
      (Real.log_le_log zero_lt_two (two_le_level_height (q := q) rho1.im))
  have hL2pos : 0 < L2 := by
    dsimp [L2]
    exact (Real.log_pos one_lt_two).trans_le
      (Real.log_le_log zero_lt_two (two_le_level_height (q := q) rho2.im))
  have hnearShape1 :
      1 - 1 / ((Mshape : ℝ) ^ 2 * L1) ≤ rho1.re := by
    apply near_one_of_le (one_le_two.trans hMshape)
      (le_max_left _ _) hL1pos
    simpa only [M, L1] using hnear1
  have hnearShape2 :
      1 - 1 / ((Mshape : ℝ) ^ 2 * L2) ≤ rho2.re := by
    apply near_one_of_le (one_le_two.trans hMshape)
      (le_max_left _ _) hL2pos
    simpa only [M, L2] using hnear2
  have hshape1 := hshape q chi1 rho1 hrho1
    (by simpa only [L1] using hnearShape1)
  have hshape2 := hshape q chi2 rho2 hrho2
    (by simpa only [L2] using hnearShape2)
  have hMcharM : Mchar ≤ M :=
    (le_max_left Mchar Mzero).trans (le_max_right Mshape _)
  have hMzeroM : Mzero ≤ M :=
    (le_max_right Mchar Mzero).trans (le_max_right Mshape _)
  have hnearChar1 :
      1 - 1 / ((Mchar : ℝ) ^ 2 * L1) ≤ rho1.re := by
    apply near_one_of_le (one_le_two.trans hMchar) hMcharM hL1pos
    simpa only [M, L1] using hnear1
  have hnearChar2 :
      1 - 1 / ((Mchar : ℝ) ^ 2 * L2) ≤ rho2.re := by
    apply near_one_of_le (one_le_two.trans hMchar) hMcharM hL2pos
    simpa only [M, L2] using hnear2
  have hcharEq := hchar q chi1 chi2 rho1 rho2 hshape1.1 hshape2.1
    hrho1 hrho2 (by simpa only [L1] using hnearChar1)
      (by simpa only [L2] using hnearChar2)
  have hnearZero1 :
      1 - 1 / ((Mzero : ℝ) ^ 2 * L1) ≤ rho1.re := by
    apply near_one_of_le (one_le_two.trans hMzero) hMzeroM hL1pos
    simpa only [M, L1] using hnear1
  have hnearZero2 :
      1 - 1 / ((Mzero : ℝ) ^ 2 * L2) ≤ rho2.re := by
    apply near_one_of_le (one_le_two.trans hMzero) hMzeroM hL2pos
    simpa only [M, L2] using hnear2
  refine ⟨hcharEq, ?_⟩
  subst chi2
  exact hzero q chi1 rho1 rho2 hshape1.1 hrho1 hrho2
    (by simpa only [L1] using hnearZero1)
    (by simpa only [L2] using hnearZero2)

end

noncomputable def dirichletLFunctionProduct
    (q : ℕ) [NeZero q] (s : ℂ) : ℂ :=
  ∏ chi : DirichletCharacter ℂ q,
    DirichletCharacter.LFunction chi s

noncomputable def regularizedDirichletLFunctionProduct
    (q : ℕ) [NeZero q] (s : ℂ) : ℂ :=
  open Classical in
  DirichletCharacter.LFunctionTrivChar₁ q s *
    ∏ chi ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
      DirichletCharacter.LFunction chi s

theorem regularizedDirichletLFunctionProduct_eq_sub_one_mul_of_ne_one
    (q : ℕ) [NeZero q] {s : ℂ} (hs : s ≠ 1) :
    regularizedDirichletLFunctionProduct q s =
      (s - 1) * dirichletLFunctionProduct q s := by
  classical
  rw [regularizedDirichletLFunctionProduct,
    DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs,
    dirichletLFunctionProduct]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun chi : DirichletCharacter ℂ q =>
      DirichletCharacter.LFunction chi s)
    (Finset.mem_univ (1 : DirichletCharacter ℂ q))]
  ring

theorem regularizedDirichletLFunctionProduct_apply_one_ne_zero
    (q : ℕ) [NeZero q] :
    regularizedDirichletLFunctionProduct q 1 ≠ 0 := by
  classical
  rw [regularizedDirichletLFunctionProduct, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff]
  refine ⟨DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q, ?_⟩
  intro chi hchi
  exact DirichletCharacter.LFunction_apply_one_ne_zero
    (Finset.ne_of_mem_erase hchi)

theorem regularizedDirichletLFunctionProduct_eq_zero_iff
    (q : ℕ) [NeZero q] (rho : ℂ) :
    regularizedDirichletLFunctionProduct q rho = 0 ↔
      rho ≠ 1 ∧
        ∃ chi : DirichletCharacter ℂ q,
          DirichletCharacter.LFunction chi rho = 0 := by
  classical
  constructor
  · intro hzero
    have hrho : rho ≠ 1 := by
      intro h
      subst rho
      exact regularizedDirichletLFunctionProduct_apply_one_ne_zero q hzero
    have hproduct : dirichletLFunctionProduct q rho = 0 := by
      rw [regularizedDirichletLFunctionProduct_eq_sub_one_mul_of_ne_one q hrho,
        mul_eq_zero] at hzero
      exact hzero.resolve_left (sub_ne_zero.mpr hrho)
    unfold dirichletLFunctionProduct at hproduct
    rw [Finset.prod_eq_zero_iff] at hproduct
    obtain ⟨chi, _, hchi⟩ := hproduct
    exact ⟨hrho, chi, hchi⟩
  · rintro ⟨hrho, chi, hchi⟩
    rw [regularizedDirichletLFunctionProduct_eq_sub_one_mul_of_ne_one q hrho]
    have hproduct : dirichletLFunctionProduct q rho = 0 := by
      unfold dirichletLFunctionProduct
      exact Finset.prod_eq_zero (Finset.mem_univ chi) hchi
    rw [hproduct, mul_zero]

section RegularizedProductExceptionalZero
theorem near_one_of_le_of_scale_le
    {m M : ℕ} {l L beta : ℝ}
    (hm : 1 ≤ m) (hmM : m ≤ M) (hl : 0 < l) (hlL : l ≤ L)
    (hnear : 1 - 1 / ((M : ℝ) ^ 2 * L) ≤ beta) :
    1 - 1 / ((m : ℝ) ^ 2 * l) ≤ beta := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine le_trans ?_ hnear
  gcongr

theorem re_pos_of_near_one
    {M q : ℕ} [NeZero q] {rho : ℂ} (hM : 2 ≤ M)
    (hnear : 1 - 1 / ((M : ℝ) ^ 2 *
      Real.log ((q : ℝ) * (|rho.im| + 2))) ≤ rho.re) :
    0 < rho.re := by
  let L : ℝ := Real.log ((q : ℝ) * (|rho.im| + 2))
  have hlog : (1 / 2 : ℝ) < L := by
    have hhalf : (1 / 2 : ℝ) < Real.log 2 :=
      (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans
        Real.log_two_gt_d9
    exact hhalf.trans_le
      (Real.log_le_log zero_lt_two
        (by simpa [L] using two_le_level_height (q := q) rho.im))
  have hMcast : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < M := zero_lt_two.trans_le hMcast
  have hMsquare : (4 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have hden : (1 : ℝ) < (M : ℝ) ^ 2 * L := by
    calc
      (1 : ℝ) < 4 * (1 / 2 : ℝ) := by norm_num
      _ ≤ (M : ℝ) ^ 2 * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hMsquare (by norm_num)
      _ < (M : ℝ) ^ 2 * L :=
        mul_lt_mul_of_pos_left hlog (sq_pos_of_pos hMpos)
  have hinv : 1 / ((M : ℝ) ^ 2 * L) < 1 :=
    (div_lt_one (zero_lt_one.trans hden)).2 hden
  dsimp [L] at hinv
  linarith

theorem re_lt_one_of_constituent_zero
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) {rho : ℂ}
    (hrho : rho ≠ 1) (hzero : DirichletCharacter.LFunction chi rho = 0) :
    rho.re < 1 := by
  apply lt_of_not_ge
  intro hre
  exact (DirichletCharacter.LFunction_ne_zero_of_one_le_re chi
    (.inr hrho) hre) hzero

end RegularizedProductExceptionalZero

section

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
theorem exists_nat_regularizedDirichletLFunctionProduct_zero_structure :
    ∃ M : ℕ, 2 ≤ M ∧
      ∀ (q : ℕ) [NeZero q] (rho : ℂ),
        1 - 1 / ((M : ℝ) ^ 2 *
          Real.log ((q : ℝ) * (|rho.im| + 2))) ≤ rho.re →
          regularizedDirichletLFunctionProduct q rho = 0 →
            analyticOrderNatAt
                (regularizedDirichletLFunctionProduct q) rho = 1 ∧
              ∃ chi : DirichletCharacter ℂ q,
                (chi ≠ 1 ∧
                  DirichletCharacter.completedLFunction chi.primitiveCharacter rho = 0) ∧
                  chi ^ 2 = 1 ∧
                    rho.im = 0 ∧
                      analyticOrderNatAt
                          (DirichletCharacter.LFunction chi) rho = 1 ∧
                        ∀ psi : DirichletCharacter ℂ q,
                          (psi ≠ 1 ∧
                            DirichletCharacter.completedLFunction psi.primitiveCharacter rho = 0) →
                            psi = chi := by
  classical
  obtain ⟨Mprincipal, hMprincipal, hprincipal⟩ :=
    exists_nat_principal_LFunction_openStrip_zero_re_lt
  obtain ⟨Mshape, hMshape, hshape⟩ :=
    exists_nat_nonprincipalNontrivialLFunctionZero_sq_eq_one_real_simple
  obtain ⟨Munique, hMunique, hunique⟩ :=
    exists_nat_nonprincipalNontrivialLFunctionZero_character_eq_and_zero_eq
  let M := max Mprincipal (max Mshape Munique)
  have hMtwo : 2 ≤ M := hMprincipal.trans (le_max_left _ _)
  refine ⟨M, hMtwo, ?_⟩
  intro q _ rho hnear hproductZero
  obtain ⟨hrhoOne, chi, hchiZero⟩ :=
    (regularizedDirichletLFunctionProduct_eq_zero_iff q rho).mp hproductZero
  have hrhoPos : 0 < rho.re := re_pos_of_near_one hMtwo hnear
  have hrhoLt : rho.re < 1 :=
    re_lt_one_of_constituent_zero chi hrhoOne hchiZero
  let Lq : ℝ := Real.log ((q : ℝ) * (|rho.im| + 2))
  let L0 : ℝ := Real.log (|rho.im| + 2)
  have hLqPos : 0 < Lq := by
    exact (Real.log_pos one_lt_two).trans_le
      (Real.log_le_log zero_lt_two
        (by simpa [Lq] using two_le_level_height (q := q) rho.im))
  have hL0Pos : 0 < L0 := by
    apply Real.log_pos
    linarith [abs_nonneg rho.im]
  have hL0Lq : L0 ≤ Lq := by
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have ht : (0 : ℝ) < |rho.im| + 2 := by
      linarith [abs_nonneg rho.im]
    apply Real.log_le_log ht
    nlinarith
  have hnearPrincipal :
      1 - 1 / ((Mprincipal : ℝ) ^ 2 * L0) ≤ rho.re := by
    apply near_one_of_le_of_scale_le (one_le_two.trans hMprincipal)
      (le_max_left _ _) hL0Pos hL0Lq
    simpa only [M, Lq] using hnear
  have hprincipalNe :
      DirichletCharacter.LFunction
          (1 : DirichletCharacter ℂ q) rho ≠ 0 := by
    intro hzero
    have hlt := hprincipal q rho hrhoPos hrhoLt hzero
    exact (not_lt_of_ge (by simpa only [L0] using hnearPrincipal)) hlt
  have hchiNe : chi ≠ 1 := by
    intro hchi
    subst chi
    exact hprincipalNe hchiZero
  have hchi : (chi ≠ 1 ∧
                DirichletCharacter.completedLFunction chi.primitiveCharacter rho = 0) :=
    (isNonprincipalNontrivialLFunctionZero_iff chi rho).2
      ⟨hchiNe, hchiZero, hrhoPos, hrhoLt⟩
  have hnearShape :
      1 - 1 / ((Mshape : ℝ) ^ 2 * Lq) ≤ rho.re := by
    apply near_one_of_le_of_scale_le (one_le_two.trans hMshape)
      ((le_max_left Mshape Munique).trans (le_max_right Mprincipal _))
      hLqPos le_rfl
    simpa only [M, Lq] using hnear
  have hnearUnique :
      1 - 1 / ((Munique : ℝ) ^ 2 * Lq) ≤ rho.re := by
    apply near_one_of_le_of_scale_le (one_le_two.trans hMunique)
      ((le_max_right Mshape Munique).trans (le_max_right Mprincipal _))
      hLqPos le_rfl
    simpa only [M, Lq] using hnear
  have hshapeResult := hshape q chi rho hchi
    (by simpa only [Lq] using hnearShape)
  have hlabel : ∀ psi : DirichletCharacter ℂ q,
      (psi ≠ 1 ∧
        DirichletCharacter.completedLFunction psi.primitiveCharacter rho = 0) → psi = chi := by
    intro psi hpsi
    exact (hunique q chi psi rho rho hchi hpsi
      (by simpa only [Lq] using hnearUnique)
      (by simpa only [Lq] using hnearUnique)).1.symm
  have hprincipalRegularizedNe :
      DirichletCharacter.LFunctionTrivChar₁ q rho ≠ 0 := by
    rw [DirichletCharacter.LFunctionTrivChar₁,
      Function.update_of_ne hrhoOne]
    exact mul_ne_zero (sub_ne_zero.mpr hrhoOne) hprincipalNe
  have hchiMem : chi ∈
      Finset.univ.erase (1 : DirichletCharacter ℂ q) :=
    Finset.mem_erase.mpr ⟨hchiNe, Finset.mem_univ chi⟩
  have hotherNe : ∀ psi ∈
      (Finset.univ.erase (1 : DirichletCharacter ℂ q)).erase chi,
        DirichletCharacter.LFunction psi rho ≠ 0 := by
    intro psi hpsi
    have hpsiNeChi := Finset.ne_of_mem_erase hpsi
    have hpsiMem := Finset.mem_of_mem_erase hpsi
    have hpsiNeOne := Finset.ne_of_mem_erase hpsiMem
    intro hpsiZero
    have hpsiPred : (psi ≠ 1 ∧
                      DirichletCharacter.completedLFunction psi.primitiveCharacter rho = 0) :=
      (isNonprincipalNontrivialLFunctionZero_iff psi rho).2
        ⟨hpsiNeOne, hpsiZero, hrhoPos, hrhoLt⟩
    exact hpsiNeChi (hlabel psi hpsiPred)
  let G : ℂ → ℂ := fun z =>
    DirichletCharacter.LFunctionTrivChar₁ q z *
      ∏ psi ∈
        (Finset.univ.erase (1 : DirichletCharacter ℂ q)).erase chi,
          DirichletCharacter.LFunction psi z
  have hGAnalytic : AnalyticAt ℂ G rho := by
    apply ((DirichletCharacter.differentiable_LFunctionTrivChar₁ q).mul ?_).analyticAt
    apply Differentiable.fun_finsetProd
    intro psi hpsi
    exact DirichletCharacter.differentiable_LFunction
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hpsi))
  have hGNe : G rho ≠ 0 := by
    apply mul_ne_zero hprincipalRegularizedNe
    rw [Finset.prod_ne_zero_iff]
    exact hotherNe
  have hfactor : regularizedDirichletLFunctionProduct q =
      DirichletCharacter.LFunction chi * G := by
    funext z
    simp only [Pi.mul_apply]
    dsimp only [G, regularizedDirichletLFunctionProduct]
    rw [← Finset.mul_prod_erase
      (Finset.univ.erase (1 : DirichletCharacter ℂ q))
      (fun psi : DirichletCharacter ℂ q =>
        DirichletCharacter.LFunction psi z) hchiMem]
    ring
  have hchiAnalytic : AnalyticAt ℂ
      (DirichletCharacter.LFunction chi) rho :=
    (DirichletCharacter.differentiable_LFunction hchiNe).analyticAt rho
  have hchiFinite :
      analyticOrderAt (DirichletCharacter.LFunction chi) rho ≠ ⊤ := by
    intro htop
    have horder := hshapeResult.2.2
    simp [analyticOrderNatAt, htop] at horder
  have hGOrderZero : analyticOrderAt G rho = 0 :=
    hGAnalytic.analyticOrderAt_eq_zero.mpr hGNe
  have hGFinite : analyticOrderAt G rho ≠ ⊤ := by
    rw [hGOrderZero]
    simp
  have hGNatOrderZero : analyticOrderNatAt G rho = 0 := by
    simp [analyticOrderNatAt, hGOrderZero]
  have hproductOrder : analyticOrderNatAt
      (regularizedDirichletLFunctionProduct q) rho = 1 := by
    rw [hfactor, analyticOrderNatAt_mul hchiAnalytic hGAnalytic
      hchiFinite hGFinite, hshapeResult.2.2, hGNatOrderZero, add_zero]
  exact ⟨hproductOrder, chi, hchi, hshapeResult.1,
    hshapeResult.2.1, hshapeResult.2.2, hlabel⟩

end

theorem exists_nat_regularizedDirichletLFunctionProduct_zero_eq :
    ∃ M : ℕ, 2 ≤ M ∧
      ∀ (q : ℕ) [NeZero q] (rho1 rho2 : ℂ),
        1 - 1 / ((M : ℝ) ^ 2 *
          Real.log ((q : ℝ) * (|rho1.im| + 2))) ≤ rho1.re →
          1 - 1 / ((M : ℝ) ^ 2 *
            Real.log ((q : ℝ) * (|rho2.im| + 2))) ≤ rho2.re →
            regularizedDirichletLFunctionProduct q rho1 = 0 →
              regularizedDirichletLFunctionProduct q rho2 = 0 →
                rho1 = rho2 := by
  obtain ⟨Mstructure, hMstructure, hstructure⟩ :=
    exists_nat_regularizedDirichletLFunctionProduct_zero_structure
  obtain ⟨Mpair, hMpair, hpair⟩ :=
    exists_nat_nonprincipalNontrivialLFunctionZero_character_eq_and_zero_eq
  let M := max Mstructure Mpair
  have hMtwo : 2 ≤ M := hMstructure.trans (le_max_left _ _)
  refine ⟨M, hMtwo, ?_⟩
  intro q _ rho1 rho2 hnear1 hnear2 hzero1 hzero2
  let L1 : ℝ := Real.log ((q : ℝ) * (|rho1.im| + 2))
  let L2 : ℝ := Real.log ((q : ℝ) * (|rho2.im| + 2))
  have hL1Pos : 0 < L1 := by
    exact (Real.log_pos one_lt_two).trans_le
      (Real.log_le_log zero_lt_two
        (by simpa [L1] using two_le_level_height (q := q) rho1.im))
  have hL2Pos : 0 < L2 := by
    exact (Real.log_pos one_lt_two).trans_le
      (Real.log_le_log zero_lt_two
        (by simpa [L2] using two_le_level_height (q := q) rho2.im))
  have hnearStructure1 :
      1 - 1 / ((Mstructure : ℝ) ^ 2 * L1) ≤ rho1.re := by
    apply near_one_of_le_of_scale_le (one_le_two.trans hMstructure)
      (le_max_left _ _) hL1Pos le_rfl
    simpa only [M, L1] using hnear1
  have hnearStructure2 :
      1 - 1 / ((Mstructure : ℝ) ^ 2 * L2) ≤ rho2.re := by
    apply near_one_of_le_of_scale_le (one_le_two.trans hMstructure)
      (le_max_left _ _) hL2Pos le_rfl
    simpa only [M, L2] using hnear2
  obtain ⟨_, chi1, hchi1, _⟩ := hstructure q rho1
    (by simpa only [L1] using hnearStructure1) hzero1
  obtain ⟨_, chi2, hchi2, _⟩ := hstructure q rho2
    (by simpa only [L2] using hnearStructure2) hzero2
  have hnearPair1 :
      1 - 1 / ((Mpair : ℝ) ^ 2 * L1) ≤ rho1.re := by
    apply near_one_of_le_of_scale_le (one_le_two.trans hMpair)
      (le_max_right _ _) hL1Pos le_rfl
    simpa only [M, L1] using hnear1
  have hnearPair2 :
      1 - 1 / ((Mpair : ℝ) ^ 2 * L2) ≤ rho2.re := by
    apply near_one_of_le_of_scale_le (one_le_two.trans hMpair)
      (le_max_right _ _) hL2Pos le_rfl
    simpa only [M, L2] using hnear2
  exact (hpair q chi1 chi2 rho1 rho2 hchi1 hchi2
    (by simpa only [L1] using hnearPair1)
    (by simpa only [L2] using hnearPair2)).2

section
open Complex Set

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi

section DirichletNonexceptionalZeroKernel
theorem norm_kernel_le_far
    {M q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q}
    {x T : ℝ} {rho : ℂ}
    (hM : 2 ≤ M) (hx : 4 ≤ x) (hT : 2 ≤ T)
    (hzero : DirichletCharacter.LFunction chi rho = 0 ∧
      0 < rho.re ∧ rho.re < 1)
    (hfar : rho.re < 1 - 1 / ((M : ℝ) ^ 2 *
      Real.log ((q : ℝ) * (T + 2)))) :
    ‖dirichletExplicitFormulaKernel x rho‖ ≤
      12 * x ^ (1 - 1 / ((M : ℝ) ^ 2 *
        Real.log ((q : ℝ) * (T + 2)))) / (1 + |rho.im|) := by
  let L : ℝ := Real.log ((q : ℝ) * (T + 2))
  let alpha : ℝ := 1 - 1 / ((M : ℝ) ^ 2 * L)
  let g : ℝ := |rho.im|
  have hxone : (1 : ℝ) ≤ x := by linarith
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  have hbeta0 : 0 ≤ rho.re := hzero.2.1.le
  have hLone : (1 : ℝ) ≤ L := by
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have hscale : (4 : ℝ) ≤ (q : ℝ) * (T + 2) := by
      nlinarith [mul_le_mul hq (show (4 : ℝ) ≤ T + 2 by linarith)
        (by norm_num : (0 : ℝ) ≤ 4) (by positivity : (0 : ℝ) ≤ q)]
    have hlogFour : (1 : ℝ) < Real.log 4 := by
      rw [Real.log_four_eq]
      nlinarith [Real.log_two_gt_d9]
    exact hlogFour.le.trans (Real.log_le_log (by norm_num) hscale)
  have hLpos : 0 < L := zero_lt_one.trans_le hLone
  have hMreal : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hMsq : (4 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have hden : (4 : ℝ) ≤ (M : ℝ) ^ 2 * L := by
    nlinarith [mul_le_mul_of_nonneg_left hLone (sq_nonneg (M : ℝ))]
  have hinv : 1 / ((M : ℝ) ^ 2 * L) ≤ (1 / 4 : ℝ) := by
    exact one_div_le_one_div_of_le (by norm_num) hden
  have halpha : (1 / 2 : ℝ) ≤ alpha := by
    dsimp [alpha]
    linarith
  have hbetaAlpha : rho.re ≤ alpha := by
    simpa only [alpha, L] using hfar.le
  have hpow : x ^ rho.re ≤ x ^ alpha :=
    Real.rpow_le_rpow_of_exponent_le hxone hbetaAlpha
  have hpowOne : (1 : ℝ) ≤ x ^ rho.re := by
    calc
      (1 : ℝ) = x ^ (0 : ℝ) := (Real.rpow_zero x).symm
      _ ≤ x ^ rho.re := Real.rpow_le_rpow_of_exponent_le hxone hbeta0
  have halphaPow : 0 ≤ x ^ alpha := Real.rpow_nonneg hxpos.le alpha
  have hrhoNe : rho ≠ 0 := by
    intro hrho
    subst rho
    have := hzero.2.1
    norm_num at this
  have hnormrho : 0 < ‖rho‖ := norm_pos_iff.mpr hrhoNe
  have hquot :
      ‖dirichletExplicitFormulaKernel x rho‖ ≤
        (x ^ rho.re + 1) / ‖rho‖ := by
    rw [dirichletExplicitFormulaKernel_eq_cpow_sub_one_div hxpos hrhoNe,
      norm_div]
    apply div_le_div_of_nonneg_right _ hnormrho.le
    calc
      ‖(x : ℂ) ^ rho - 1‖ ≤ ‖(x : ℂ) ^ rho‖ + ‖(1 : ℂ)‖ :=
        norm_sub_le _ _
      _ = x ^ rho.re + 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos, norm_one]
  have hg0 : 0 ≤ g := abs_nonneg rho.im
  have hgden : 0 < 1 + g := by linarith
  apply (le_div_iff₀ hgden).2
  by_cases hbeta : rho.re ≤ 1 / 3
  · by_cases hgamma : g ≤ 1
    · have hkernel :=
        norm_dirichletExplicitFormulaKernel_le_rpow_mul_log hxone hbeta0
      have hlog6 : Real.log x ≤ 6 * x ^ (1 / 6 : ℝ) := by
        have h := Real.log_le_rpow_div hxpos.le
          (show (0 : ℝ) < 1 / 6 by norm_num)
        convert h using 1
        ring
      have hsum : rho.re + 1 / 6 ≤ alpha := by linarith
      have hpowsum : x ^ (rho.re + 1 / 6) ≤ x ^ alpha :=
        Real.rpow_le_rpow_of_exponent_le hxone hsum
      calc
        ‖dirichletExplicitFormulaKernel x rho‖ * (1 + g) ≤
            (x ^ rho.re * Real.log x) * (1 + g) :=
          mul_le_mul_of_nonneg_right hkernel (by linarith)
        _ ≤ (x ^ rho.re * (6 * x ^ (1 / 6 : ℝ))) * 2 := by
          gcongr
          linarith
        _ = 12 * x ^ (rho.re + 1 / 6) := by
          rw [show x ^ rho.re * (6 * x ^ (1 / 6 : ℝ)) * 2 =
            12 * (x ^ rho.re * x ^ (1 / 6 : ℝ)) by ring,
            ← Real.rpow_add hxpos]
        _ ≤ 12 * x ^ alpha :=
          mul_le_mul_of_nonneg_left hpowsum (by norm_num)
    · have hgOne : 1 < g := lt_of_not_ge hgamma
      have hgNorm : g ≤ ‖rho‖ := by
        simpa [g] using Complex.abs_im_le_norm rho
      have hdenLe : 1 + g ≤ 2 * ‖rho‖ := by nlinarith
      calc
        ‖dirichletExplicitFormulaKernel x rho‖ * (1 + g) ≤
            ((x ^ rho.re + 1) / ‖rho‖) * (1 + g) :=
          mul_le_mul_of_nonneg_right hquot (by linarith)
        _ ≤ ((x ^ rho.re + 1) / ‖rho‖) * (2 * ‖rho‖) := by gcongr
        _ = 2 * (x ^ rho.re + 1) := by field_simp [hnormrho.ne']
        _ ≤ 4 * x ^ rho.re := by nlinarith
        _ ≤ 12 * x ^ alpha := by nlinarith
  · have hbetaThird : 1 / 3 < rho.re := lt_of_not_ge hbeta
    have hreNorm : rho.re ≤ ‖rho‖ := by
      have hbetaPos : 0 < rho.re := by linarith
      simpa [abs_of_pos hbetaPos] using Complex.abs_re_le_norm rho
    have himNorm : g ≤ ‖rho‖ := by
      simpa [g] using Complex.abs_im_le_norm rho
    have hdenLe : 1 + g ≤ 4 * ‖rho‖ := by nlinarith
    calc
      ‖dirichletExplicitFormulaKernel x rho‖ * (1 + g) ≤
          ((x ^ rho.re + 1) / ‖rho‖) * (1 + g) :=
        mul_le_mul_of_nonneg_right hquot (by linarith)
      _ ≤ ((x ^ rho.re + 1) / ‖rho‖) * (4 * ‖rho‖) := by gcongr
      _ = 4 * (x ^ rho.re + 1) := by field_simp [hnormrho.ne']
      _ ≤ 8 * x ^ rho.re := by nlinarith
      _ ≤ 12 * x ^ alpha := by nlinarith

end DirichletNonexceptionalZeroKernel
end

section
open Complex Set

end

section
open Complex Set

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
theorem
    exists_nat_norm_dirichletExplicitFormulaKernel_le_or_exceptional :
    ∃ M : ℕ, 2 ≤ M ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q) (rho : ℂ),
          (DirichletCharacter.LFunction chi rho = 0 ∧
            0 < rho.re ∧ rho.re < 1) →
            ∀ x T : ℝ, 4 ≤ x → 2 ≤ T → T ≤ x → |rho.im| ≤ T →
              ‖dirichletExplicitFormulaKernel x rho‖ ≤
                    12 * x ^ (1 - 1 / ((M : ℝ) ^ 2 *
                      Real.log ((q : ℝ) * (T + 2)))) /
                        (1 + |rho.im|) ∨
                1 - 1 / ((M : ℝ) ^ 2 *
                    Real.log ((q : ℝ) * (|rho.im| + 2))) ≤ rho.re ∧
                  regularizedDirichletLFunctionProduct q rho = 0 ∧
                    analyticOrderNatAt
                        (regularizedDirichletLFunctionProduct q) rho = 1 ∧
                      (∀ zeta : ℂ,
                        1 - 1 / ((M : ℝ) ^ 2 *
                            Real.log ((q : ℝ) * (|zeta.im| + 2))) ≤ zeta.re →
                          regularizedDirichletLFunctionProduct q zeta = 0 →
                            zeta = rho) ∧
                        ∃ psi : DirichletCharacter ℂ q,
                          (psi ≠ 1 ∧
                            DirichletCharacter.completedLFunction psi.primitiveCharacter rho = 0) ∧
                            chi = psi ∧ psi ^ 2 = 1 ∧ rho.im = 0 ∧
                              analyticOrderNatAt
                                  (DirichletCharacter.LFunction psi) rho = 1 ∧
                                ∀ eta : DirichletCharacter ℂ q,
                                  (DirichletCharacter.LFunction eta rho = 0 ∧
                                    0 < rho.re ∧ rho.re < 1) →
                                    eta = psi := by
  obtain ⟨Ms, hMs, hstructure⟩ :=
    exists_nat_regularizedDirichletLFunctionProduct_zero_structure
  obtain ⟨Mp, hMp, hprincipal⟩ :=
    exists_nat_principal_LFunction_openStrip_zero_re_lt
  obtain ⟨Mu, hMu, hunique⟩ :=
    exists_nat_regularizedDirichletLFunctionProduct_zero_eq
  let M : ℕ := max Ms (max Mp Mu)
  have hM : 2 ≤ M := hMs.trans (le_max_left _ _)
  refine ⟨M, hM, ?_⟩
  intro q _ chi rho hzero x T hx hT _hTx hheight
  let Lrho : ℝ := Real.log ((q : ℝ) * (|rho.im| + 2))
  let LT : ℝ := Real.log ((q : ℝ) * (T + 2))
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hheightPos : 0 < |rho.im| + 2 := by
    linarith [abs_nonneg rho.im]
  have hLrhoPos : 0 < Lrho := by
    exact (Real.log_pos one_lt_two).trans_le
      (Real.log_le_log zero_lt_two
        (by
          nlinarith [mul_le_mul hq
            (show (2 : ℝ) ≤ |rho.im| + 2 by
              linarith [abs_nonneg rho.im])
            (by norm_num : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ q)]))
  have hLrhoLT : Lrho ≤ LT := by
    dsimp [Lrho, LT]
    apply Real.log_le_log (mul_pos (by exact_mod_cast NeZero.pos q) hheightPos)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  by_cases hnear :
      1 - 1 / ((M : ℝ) ^ 2 * Lrho) ≤ rho.re
  · right
    have hrhoOne : rho ≠ 1 := by
      intro hrho
      have hre := congrArg Complex.re hrho
      norm_num at hre
      linarith [hzero.2.2]
    have hproduct : regularizedDirichletLFunctionProduct q rho = 0 :=
      (regularizedDirichletLFunctionProduct_eq_zero_iff q rho).2
        ⟨hrhoOne, chi, hzero.1⟩
    have hnearStructure :
        1 - 1 / ((Ms : ℝ) ^ 2 * Lrho) ≤ rho.re :=
      near_one_of_le_of_scale_le (one_le_two.trans hMs)
        (le_max_left _ _) hLrhoPos le_rfl hnear
    obtain ⟨hproductOrder, psi, hpsi, hpsiSq, him,
        hpsiOrder, hlabel⟩ :=
      hstructure q rho (by simpa [Lrho] using hnearStructure) hproduct
    let L0 : ℝ := Real.log (|rho.im| + 2)
    have hL0Pos : 0 < L0 := by
      exact Real.log_pos (by linarith [abs_nonneg rho.im])
    have hL0Lrho : L0 ≤ Lrho := by
      dsimp [L0, Lrho]
      exact Real.log_le_log hheightPos (by nlinarith)
    have hnearPrincipal :
        1 - 1 / ((Mp : ℝ) ^ 2 * L0) ≤ rho.re :=
      near_one_of_le_of_scale_le (one_le_two.trans hMp)
        ((le_max_left Mp Mu).trans (le_max_right Ms (max Mp Mu)))
        hL0Pos hL0Lrho hnear
    have hall : ∀ eta : DirichletCharacter ℂ q,
        (DirichletCharacter.LFunction eta rho = 0 ∧
          0 < rho.re ∧ rho.re < 1) → eta = psi := by
      intro eta heta
      by_cases hetaOne : eta = 1
      · subst eta
        have hlt := hprincipal q rho heta.2.1 heta.2.2 heta.1
        exact (not_lt_of_ge (by simpa [L0] using hnearPrincipal) hlt).elim
      · apply hlabel
        exact (isNonprincipalNontrivialLFunctionZero_iff eta rho).2
          ⟨hetaOne, heta.1, heta.2.1, heta.2.2⟩
    have hnearUniqueRho :
        1 - 1 / ((Mu : ℝ) ^ 2 * Lrho) ≤ rho.re :=
      near_one_of_le_of_scale_le (one_le_two.trans hMu)
        ((le_max_right Mp Mu).trans (le_max_right Ms (max Mp Mu)))
        hLrhoPos le_rfl hnear
    have hpoint : ∀ zeta : ℂ,
        1 - 1 / ((M : ℝ) ^ 2 *
            Real.log ((q : ℝ) * (|zeta.im| + 2))) ≤ zeta.re →
          regularizedDirichletLFunctionProduct q zeta = 0 →
            zeta = rho := by
      intro zeta hnearZeta hproductZeta
      let Lzeta : ℝ := Real.log ((q : ℝ) * (|zeta.im| + 2))
      have hLzetaPos : 0 < Lzeta := by
        exact (Real.log_pos one_lt_two).trans_le
          (Real.log_le_log zero_lt_two
            (by simpa [Lzeta] using two_le_level_height (q := q) zeta.im))
      have hnearUniqueZeta :
          1 - 1 / ((Mu : ℝ) ^ 2 * Lzeta) ≤ zeta.re :=
        near_one_of_le_of_scale_le (one_le_two.trans hMu)
          ((le_max_right Mp Mu).trans (le_max_right Ms (max Mp Mu)))
          hLzetaPos le_rfl (by simpa only [Lzeta] using hnearZeta)
      exact hunique q zeta rho
        (by simpa only [Lzeta] using hnearUniqueZeta)
        (by simpa only [Lrho] using hnearUniqueRho)
        hproductZeta hproduct
    exact ⟨by simpa only [Lrho] using hnear, hproduct, hproductOrder,
      hpoint, psi, hpsi, hall chi hzero, hpsiSq, him, hpsiOrder, hall⟩
  · left
    have hfarActual :
        rho.re < 1 - 1 / ((M : ℝ) ^ 2 * Lrho) :=
      lt_of_not_ge hnear
    have hMpos : (0 : ℝ) < M := by
      exact_mod_cast (show 0 < M by omega)
    have hdenLe : (M : ℝ) ^ 2 * Lrho ≤ (M : ℝ) ^ 2 * LT :=
      mul_le_mul_of_nonneg_left hLrhoLT (sq_nonneg (M : ℝ))
    have hinv : 1 / ((M : ℝ) ^ 2 * LT) ≤
        1 / ((M : ℝ) ^ 2 * Lrho) :=
      one_div_le_one_div_of_le (mul_pos (sq_pos_of_pos hMpos) hLrhoPos)
        hdenLe
    have hfarT :
        rho.re < 1 - 1 / ((M : ℝ) ^ 2 * LT) := by
      linarith
    simpa only [M, LT] using
      (norm_kernel_le_far (M := M) hM hx hT hzero
        (by simpa only [LT] using hfarT))

end

section
open Complex Set

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
@[simp]
theorem mem_dirichletNontrivialLFunctionZeroWindowFinset_iff
    {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q}
    {t : ℝ} {rho : ℂ} :
    rho ∈ dirichletNontrivialLFunctionZeroWindowFinset chi t ↔
      (DirichletCharacter.LFunction chi rho = 0 ∧
        0 < rho.re ∧ rho.re < 1) ∧
        |rho.im - t| ≤ 1 := by
  classical
  rw [dirichletNontrivialLFunctionZeroWindowFinset, Finset.mem_filter,
    mem_dirichletNontrivialLFunctionZerosFinset_iff]
  have hcutoff : 0 ≤ |t| + 1 := by linarith [abs_nonneg t]
  rw [abs_of_nonneg hcutoff]
  constructor
  · rintro ⟨⟨hzero, _⟩, hwindow⟩
    exact ⟨hzero, hwindow⟩
  · rintro ⟨hzero, hwindow⟩
    refine ⟨⟨hzero, ?_⟩, hwindow⟩
    calc
      |rho.im| = |(rho.im - t) + t| := by ring_nf
      _ ≤ |rho.im - t| + |t| := abs_add_le _ _
      _ ≤ 1 + |t| := by
        simpa [add_comm] using add_le_add_right hwindow |t|
      _ = |t| + 1 := add_comm _ _

end

section
open Complex Set

section DirichletZeroWindowMultiplicity
theorem sum_natCast_le_finsum_intCast
    {α : Type*} (S : Finset α) (m : α → ℕ) (D : α → ℤ)
    (hDfinite : D.support.Finite) (hDnonneg : 0 ≤ D)
    (hm : ∀ a ∈ S, (m a : ℤ) ≤ D a) :
    (∑ a ∈ S, (m a : ℝ)) ≤ ((∑ᶠ a, D a : ℤ) : ℝ) := by
  have hzeroFinite : (0 : α → ℤ).support.Finite := by simp
  have hzeroNonneg : (0 : α → ℤ) ≤ 0 := le_rfl
  have hpair := sum_natCast_le_finsum_intCast_pair
    S m D 0 hDfinite hzeroFinite hDnonneg hzeroNonneg
    (fun a ha => by simpa using hm a ha)
  simpa using hpair

end DirichletZeroWindowMultiplicity

theorem
    exists_nat_sum_dirichletNontrivialZeroWindowMultiplicity_of_isPrimitive_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ t : ℝ,
            (∑ rho ∈ dirichletNontrivialLFunctionZeroWindowFinset chi t,
              (analyticOrderNatAt
                (DirichletCharacter.LFunction chi) rho : ℝ)) ≤
              2 * (A : ℝ) *
                Real.log ((q : ℝ) * (|t| + 2)) := by
  obtain ⟨Ap, hAp, hp⟩ :=
    exists_nat_finsum_divisor_LFunction_radiusSix_le
  obtain ⟨Az, hAz, hz⟩ :=
    exists_nat_finsum_divisor_riemannZeta₁_radiusSix_le
  let A := max Ap Az
  refine ⟨A, hAp.trans (Nat.le_max_left Ap Az), ?_⟩
  intro q _ chi hchi t
  by_cases hqOne : q = 1
  · subst q
    have hchiOne : chi = 1 := Subsingleton.elim _ _
    subst chi
    let D : ℂ → ℤ :=
      MeromorphicOn.divisor riemannZeta₁
        (closedBall ((2 : ℂ) + t * I) 6)
    have hDfinite : D.support.Finite := by
      simpa [D] using divisor_riemannZeta₁_closedBall_support_finite
        ((2 : ℂ) + t * I) 6
    have hDnonneg : 0 ≤ D := by
      intro rho
      exact (divisor_riemannZeta₁_nonneg
        (closedBall ((2 : ℂ) + t * I) 6)) rho
    have hcoeff : ∀ rho ∈
        dirichletNontrivialLFunctionZeroWindowFinset
          (1 : DirichletCharacter ℂ 1) t,
        (analyticOrderNatAt
            (DirichletCharacter.LFunction
              (1 : DirichletCharacter ℂ 1)) rho : ℤ) ≤ D rho := by
      intro rho hrho
      obtain ⟨hzero, hheight⟩ :=
        mem_dirichletNontrivialLFunctionZeroWindowFinset_iff.mp hrho
      have hrhoOne : rho ≠ 1 := by
        intro hrho
        have hre := congrArg Complex.re hrho
        norm_num at hre
        linarith [hzero.2.2]
      have hdisk := IsDirichletNontrivialLFunctionZero.dist_two_add_mul_I_le_six
          hzero hheight
      have horder :=
        analyticOrderNatAt_LFunction_modOne_eq_riemannZeta₁_of_ne_one
          hrhoOne
      have hD : D rho = (analyticOrderNatAt riemannZeta₁ rho : ℤ) := by
        dsimp [D]
        exact divisor_riemannZeta₁_apply_eq_analyticOrderNatAt
          (mem_closedBall.mpr hdisk)
      rw [horder, hD]
    have hsubmass := sum_natCast_le_finsum_intCast
      (dirichletNontrivialLFunctionZeroWindowFinset
        (1 : DirichletCharacter ℂ 1) t)
      (fun rho => analyticOrderNatAt
        (DirichletCharacter.LFunction
          (1 : DirichletCharacter ℂ 1)) rho)
      D hDfinite hDnonneg hcoeff
    have hAzA : (Az : ℝ) ≤ A := by
      exact_mod_cast Nat.le_max_right Ap Az
    have hlogNonneg : 0 ≤ Real.log (|t| + 2) :=
      Real.log_nonneg (by linarith [abs_nonneg t])
    calc
      (∑ rho ∈ dirichletNontrivialLFunctionZeroWindowFinset
          (1 : DirichletCharacter ℂ 1) t,
        (analyticOrderNatAt
          (DirichletCharacter.LFunction
            (1 : DirichletCharacter ℂ 1)) rho : ℝ)) ≤
          ((∑ᶠ rho, D rho : ℤ) : ℝ) := hsubmass
      _ ≤ 2 * (Az : ℝ) * Real.log (|t| + 2) := by
        simpa [D] using hz t
      _ ≤ 2 * (A : ℝ) * Real.log (|t| + 2) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hAzA (by norm_num)) hlogNonneg
      _ = 2 * (A : ℝ) *
          Real.log (((1 : ℕ) : ℝ) * (|t| + 2)) := by simp
  · have hq : 1 < q := by
      have hqpos := NeZero.pos q
      omega
    have hchiNe : chi ≠ 1 :=
      character_ne_one_of_isPrimitive hq chi hchi
    let D : ℂ → ℤ :=
      MeromorphicOn.divisor (DirichletCharacter.LFunction chi)
        (closedBall ((2 : ℂ) + t * I) 6)
    have hDfinite : D.support.Finite := by
      simpa [D] using divisor_LFunction_closedBall_support_finite
        hchiNe ((2 : ℂ) + t * I) 6
    have hDnonneg : 0 ≤ D := by
      intro rho
      exact (divisor_LFunction_nonneg hchiNe
        (closedBall ((2 : ℂ) + t * I) 6)) rho
    have hcoeff : ∀ rho ∈
        dirichletNontrivialLFunctionZeroWindowFinset chi t,
        (analyticOrderNatAt
            (DirichletCharacter.LFunction chi) rho : ℤ) ≤ D rho := by
      intro rho hrho
      obtain ⟨hzero, hheight⟩ :=
        mem_dirichletNontrivialLFunctionZeroWindowFinset_iff.mp hrho
      have hdisk := IsDirichletNontrivialLFunctionZero.dist_two_add_mul_I_le_six
          hzero hheight
      have hD : D rho =
          (analyticOrderNatAt
            (DirichletCharacter.LFunction chi) rho : ℤ) := by
        dsimp [D]
        exact divisor_LFunction_apply_eq_analyticOrderNatAt
          hchiNe (mem_closedBall.mpr hdisk)
      rw [hD]
    have hsubmass := sum_natCast_le_finsum_intCast
      (dirichletNontrivialLFunctionZeroWindowFinset chi t)
      (fun rho => analyticOrderNatAt
        (DirichletCharacter.LFunction chi) rho)
      D hDfinite hDnonneg hcoeff
    have hApA : (Ap : ℝ) ≤ A := by
      exact_mod_cast Nat.le_max_left Ap Az
    have hqReal : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have hscale : (1 : ℝ) ≤ (q : ℝ) * (|t| + 2) := by
      nlinarith [mul_le_mul hqReal
        (show (1 : ℝ) ≤ |t| + 2 by linarith [abs_nonneg t])
        (by norm_num : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ q)]
    have hlogNonneg :
        0 ≤ Real.log ((q : ℝ) * (|t| + 2)) :=
      Real.log_nonneg hscale
    calc
      (∑ rho ∈ dirichletNontrivialLFunctionZeroWindowFinset chi t,
        (analyticOrderNatAt
          (DirichletCharacter.LFunction chi) rho : ℝ)) ≤
          ((∑ᶠ rho, D rho : ℤ) : ℝ) := hsubmass
      _ ≤ 2 * (Ap : ℝ) *
          Real.log ((q : ℝ) * (|t| + 2)) := by
        simpa [D] using hp q hq chi hchi t
      _ ≤ 2 * (A : ℝ) *
          Real.log ((q : ℝ) * (|t| + 2)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hApA (by norm_num)) hlogNonneg

end

section
open Complex Set

section DirichletZeroReciprocalSum
local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi

end DirichletZeroReciprocalSum
end

section
open Complex Set

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi

noncomputable def dirichletNontrivialZeroReciprocalMultiplicitySum
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (T : ℝ) : ℝ :=
  ∑ rho ∈ dirichletNontrivialLFunctionZerosFinset chi T,
    (analyticOrderNatAt
      (DirichletCharacter.LFunction chi) rho : ℝ) /
        (1 + |rho.im|)

theorem
    dirichletNontrivialZeroReciprocalMultiplicitySum_eq_inducingPrimitive
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) (T : ℝ) :
    dirichletNontrivialZeroReciprocalMultiplicitySum chi T =
      dirichletNontrivialZeroReciprocalMultiplicitySum
        chi.primitiveCharacter T := by
  classical
  rw [dirichletNontrivialZeroReciprocalMultiplicitySum,
    dirichletNontrivialZeroReciprocalMultiplicitySum,
    dirichletNontrivialLFunctionZerosFinset_eq_inducingPrimitive chi T]
  apply Finset.sum_congr rfl
  intro rho hrho
  have hzero :=
    (mem_dirichletNontrivialLFunctionZerosFinset_iff.mp hrho).1
  have hrhoOne : rho ≠ 1 := by
    intro hrho
    have hre := congrArg Complex.re hrho
    norm_num at hre
    linarith [hzero.2.2]
  rw [analyticOrderNatAt_LFunction_eq_inducingPrimitive_of_re_pos_of_guard
    chi (.inr hrhoOne) hzero.2.1]

end

section
open Complex Set

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi

section DirichletZeroReciprocalSum
theorem sum_range_inv_nat_add_one_eq_harmonic (N : ℕ) :
    (∑ n ∈ Finset.range N, (((n + 1 : ℕ) : ℝ))⁻¹) =
      (harmonic N : ℝ) := by
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

theorem
    exists_nat_dirichletNontrivialZeroReciprocalMultiplicitySum_le_of_isPrimitive :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ T : ℝ, 2 ≤ T →
            dirichletNontrivialZeroReciprocalMultiplicitySum chi T ≤
              8 * (A : ℝ) *
                Real.log ((q : ℝ) * (T + 2)) ^ 2 := by
  obtain ⟨A, hA, hwindow⟩ :=
    exists_nat_sum_dirichletNontrivialZeroWindowMultiplicity_of_isPrimitive_le
  refine ⟨A, hA, ?_⟩
  intro q _ chi hchi T hT
  let S := dirichletNontrivialLFunctionZerosFinset chi T
  let N := ⌊T⌋₊ + 1
  let L := Real.log ((q : ℝ) * (T + 2))
  let g : ℂ → ℕ := fun rho => ⌊|rho.im|⌋₊
  let m : ℂ → ℝ := fun rho =>
    analyticOrderNatAt (DirichletCharacter.LFunction chi) rho
  have hT0 : 0 ≤ T := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq0 : (0 : ℝ) ≤ q := zero_le_one.trans hq
  have hscaleFour : (4 : ℝ) ≤ (q : ℝ) * (T + 2) := by
    nlinarith [mul_le_mul hq
      (show (4 : ℝ) ≤ T + 2 by linarith)
      (by norm_num : (0 : ℝ) ≤ 4) hq0]
  have hLOne : (1 : ℝ) ≤ L := by
    have hlogFour : (1 : ℝ) < Real.log 4 := by
      rw [Real.log_four_eq]
      nlinarith [Real.log_two_gt_d9]
    exact hlogFour.le.trans
      (Real.log_le_log (by norm_num) (by simpa [L] using hscaleFour))
  have hmaps : ∀ rho ∈ S, g rho ∈ Finset.range N := by
    intro rho hrho
    have hheight :=
      (mem_dirichletNontrivialLFunctionZerosFinset_iff.mp hrho).2
    rw [abs_of_nonneg hT0] at hheight
    rw [Finset.mem_range]
    have hfloor : ⌊|rho.im|⌋₊ ≤ ⌊T⌋₊ :=
      Nat.floor_mono hheight
    simpa [g, N] using Nat.lt_succ_of_le hfloor
  have hnT : ∀ n ∈ Finset.range N, (n : ℝ) ≤ T := by
    intro n hn
    have hnNat : n ≤ ⌊T⌋₊ := by
      simpa [N] using Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    exact (Nat.cast_le.mpr hnNat).trans (Nat.floor_le hT0)
  have hwindowScale : ∀ n ∈ Finset.range N,
      Real.log ((q : ℝ) * ((n : ℝ) + 2)) ≤ L := by
    intro n hn
    have hn := hnT n hn
    dsimp [L]
    apply Real.log_le_log (mul_pos (by linarith) (by positivity))
    exact mul_le_mul_of_nonneg_left (by linarith) hq0
  have hfiberMass : ∀ n ∈ Finset.range N,
      (∑ rho ∈ S with g rho = n, m rho) ≤
        4 * (A : ℝ) * L := by
    intro n hn
    let F := S.filter fun rho => g rho = n
    let Fplus := F.filter fun rho => 0 ≤ rho.im
    let Fminus := F.filter fun rho => ¬ 0 ≤ rho.im
    have hplusSubset : Fplus ⊆
        dirichletNontrivialLFunctionZeroWindowFinset chi (n : ℝ) := by
      intro rho hrho
      have hrho' := Finset.mem_filter.mp hrho
      have hF := Finset.mem_filter.mp hrho'.1
      have hzero :=
        (mem_dirichletNontrivialLFunctionZerosFinset_iff.mp hF.1).1
      have hfloor := hF.2
      have him := hrho'.2
      have hlower : (n : ℝ) ≤ |rho.im| := by
        rw [← hfloor]
        exact Nat.floor_le (abs_nonneg rho.im)
      have hupper : |rho.im| < (n : ℝ) + 1 := by
        have h := Nat.lt_floor_add_one |rho.im|
        have hfloor' : ⌊|rho.im|⌋₊ = n := by
          simpa [g] using hfloor
        rw [hfloor'] at h
        simpa using h
      rw [mem_dirichletNontrivialLFunctionZeroWindowFinset_iff]
      refine ⟨hzero, ?_⟩
      rw [abs_of_nonneg him] at hlower hupper
      rw [abs_le]
      constructor <;> linarith
    have hminusSubset : Fminus ⊆
        dirichletNontrivialLFunctionZeroWindowFinset chi (-(n : ℝ)) := by
      intro rho hrho
      have hrho' := Finset.mem_filter.mp hrho
      have hF := Finset.mem_filter.mp hrho'.1
      have hzero :=
        (mem_dirichletNontrivialLFunctionZerosFinset_iff.mp hF.1).1
      have hfloor := hF.2
      have him : rho.im ≤ 0 := le_of_not_ge hrho'.2
      have hlower : (n : ℝ) ≤ |rho.im| := by
        rw [← hfloor]
        exact Nat.floor_le (abs_nonneg rho.im)
      have hupper : |rho.im| < (n : ℝ) + 1 := by
        have h := Nat.lt_floor_add_one |rho.im|
        have hfloor' : ⌊|rho.im|⌋₊ = n := by
          simpa [g] using hfloor
        rw [hfloor'] at h
        simpa using h
      rw [mem_dirichletNontrivialLFunctionZeroWindowFinset_iff]
      refine ⟨hzero, ?_⟩
      rw [abs_of_nonpos him] at hlower hupper
      rw [abs_le]
      constructor <;> linarith
    have hplus : (∑ rho ∈ Fplus, m rho) ≤
        ∑ rho ∈ dirichletNontrivialLFunctionZeroWindowFinset chi (n : ℝ),
          m rho :=
      Finset.sum_le_sum_of_subset_of_nonneg hplusSubset
        (fun rho _ _ => by simp [m])
    have hminus : (∑ rho ∈ Fminus, m rho) ≤
        ∑ rho ∈
          dirichletNontrivialLFunctionZeroWindowFinset chi (-(n : ℝ)),
            m rho :=
      Finset.sum_le_sum_of_subset_of_nonneg hminusSubset
        (fun rho _ _ => by simp [m])
    have hwindowPlus := hwindow q chi hchi (n : ℝ)
    have hwindowMinus := hwindow q chi hchi (-(n : ℝ))
    have hlog := hwindowScale n hn
    have hwindowPlus' :
        (∑ rho ∈
            dirichletNontrivialLFunctionZeroWindowFinset chi (n : ℝ),
          m rho) ≤
          2 * (A : ℝ) *
            Real.log ((q : ℝ) * ((n : ℝ) + 2)) := by
      simpa [m, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) by positivity)] using
        hwindowPlus
    have hplusBound : (∑ rho ∈ Fplus, m rho) ≤
        2 * (A : ℝ) * L := by
      exact hplus.trans (hwindowPlus'.trans
        (mul_le_mul_of_nonneg_left hlog (by positivity)))
    have hminusBound : (∑ rho ∈ Fminus, m rho) ≤
        2 * (A : ℝ) * L := by
      have hwindowMinus' :
          (∑ rho ∈
              dirichletNontrivialLFunctionZeroWindowFinset chi (-(n : ℝ)),
            m rho) ≤
            2 * (A : ℝ) *
              Real.log ((q : ℝ) * ((n : ℝ) + 2)) := by
        simpa [m, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) by positivity)] using
          hwindowMinus
      exact hminus.trans (hwindowMinus'.trans
        (mul_le_mul_of_nonneg_left hlog (by positivity)))
    have hsplit := Finset.sum_filter_add_sum_filter_not
      F (fun rho => 0 ≤ rho.im) m
    change (∑ rho ∈ F, m rho) ≤ 4 * (A : ℝ) * L
    rw [← hsplit]
    linarith
  have hfiberWeight : ∀ n ∈ Finset.range N,
      (∑ rho ∈ S with g rho = n,
        m rho / (1 + |rho.im|)) ≤
          (4 * (A : ℝ) * L) * (((n + 1 : ℕ) : ℝ))⁻¹ := by
    intro n hn
    calc
      (∑ rho ∈ S with g rho = n,
          m rho / (1 + |rho.im|)) ≤
          ∑ rho ∈ S with g rho = n,
            m rho * (((n + 1 : ℕ) : ℝ))⁻¹ := by
        apply Finset.sum_le_sum
        intro rho hrho
        have hfloor := (Finset.mem_filter.mp hrho).2
        have hnle : (n : ℝ) ≤ |rho.im| := by
          rw [← hfloor]
          exact Nat.floor_le (abs_nonneg rho.im)
        have hden : ((n + 1 : ℕ) : ℝ) ≤ 1 + |rho.im| := by
          norm_num only [Nat.cast_add, Nat.cast_one]
          linarith
        have hinv : (1 + |rho.im|)⁻¹ ≤
            (((n + 1 : ℕ) : ℝ))⁻¹ := by
          simpa [one_div] using one_div_le_one_div_of_le
            (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hden
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (∑ rho ∈ S with g rho = n, m rho) *
          (((n + 1 : ℕ) : ℝ))⁻¹ := by
        rw [Finset.sum_mul]
      _ ≤ (4 * (A : ℝ) * L) * (((n + 1 : ℕ) : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_right (hfiberMass n hn) (by positivity)
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := S) (t := Finset.range N) (g := g) hmaps
    (fun rho => m rho / (1 + |rho.im|))
  have hNreal : (N : ℝ) ≤ T + 1 := by
    dsimp [N]
    norm_num only [Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le hT0]
  have hNpos : (0 : ℝ) < N := by positivity
  have hNscale : (N : ℝ) ≤ (q : ℝ) * (T + 2) := by
    calc
      (N : ℝ) ≤ T + 1 := hNreal
      _ ≤ T + 2 := by linarith
      _ = 1 * (T + 2) := by ring
      _ ≤ (q : ℝ) * (T + 2) :=
        mul_le_mul hq le_rfl (by linarith) (by norm_num)
  have hlogN : Real.log N ≤ L := by
    simpa [L] using Real.log_le_log hNpos hNscale
  have hharmonic : (harmonic N : ℝ) ≤ 2 * L := by
    have hbase := harmonic_le_one_add_log N
    linarith
  rw [dirichletNontrivialZeroReciprocalMultiplicitySum]
  change (∑ rho ∈ S, m rho / (1 + |rho.im|)) ≤ _
  rw [← hfiber]
  calc
    (∑ n ∈ Finset.range N,
        ∑ rho ∈ S with g rho = n,
          m rho / (1 + |rho.im|)) ≤
        ∑ n ∈ Finset.range N,
          (4 * (A : ℝ) * L) * (((n + 1 : ℕ) : ℝ))⁻¹ :=
      Finset.sum_le_sum hfiberWeight
    _ = (4 * (A : ℝ) * L) * (harmonic N : ℝ) := by
      rw [← Finset.mul_sum, sum_range_inv_nat_add_one_eq_harmonic]
    _ ≤ (4 * (A : ℝ) * L) * (2 * L) :=
      mul_le_mul_of_nonneg_left hharmonic (by positivity)
    _ = 8 * (A : ℝ) * L ^ 2 := by ring
    _ = 8 * (A : ℝ) *
        Real.log ((q : ℝ) * (T + 2)) ^ 2 := rfl

end DirichletZeroReciprocalSum
end

section
open Complex Set

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
theorem exists_nat_dirichletNontrivialZeroReciprocalMultiplicitySum_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q) (T : ℝ), 2 ≤ T →
          dirichletNontrivialZeroReciprocalMultiplicitySum chi T ≤
            8 * (A : ℝ) *
              Real.log ((q : ℝ) * (T + 2)) ^ 2 := by
  obtain ⟨A, hA, hprimitive⟩ :=
    exists_nat_dirichletNontrivialZeroReciprocalMultiplicitySum_le_of_isPrimitive
  refine ⟨A, hA, ?_⟩
  intro q _ chi T hT
  have hbase := hprimitive chi.conductor chi.primitiveCharacter
    chi.primitiveCharacter_isPrimitive T hT
  have hdqNat : chi.conductor ≤ q :=
    Nat.le_of_dvd (NeZero.pos q) chi.conductor_dvd_level
  have hdq : (chi.conductor : ℝ) ≤ q := by exact_mod_cast hdqNat
  have hTpos : 0 < T + 2 := by linarith
  have hdpos : (0 : ℝ) < chi.conductor := by
    exact_mod_cast NeZero.pos chi.conductor
  have hscale : (chi.conductor : ℝ) * (T + 2) ≤
      (q : ℝ) * (T + 2) :=
    mul_le_mul_of_nonneg_right hdq hTpos.le
  have hlog :
      Real.log ((chi.conductor : ℝ) * (T + 2)) ≤
        Real.log ((q : ℝ) * (T + 2)) :=
    Real.log_le_log (mul_pos hdpos hTpos) hscale
  have hleftNonneg :
      0 ≤ Real.log ((chi.conductor : ℝ) * (T + 2)) := by
    apply Real.log_nonneg
    nlinarith [mul_le_mul (show (1 : ℝ) ≤ chi.conductor by
      exact_mod_cast NeZero.pos chi.conductor)
      (show (1 : ℝ) ≤ T + 2 by linarith)
      (by norm_num : (0 : ℝ) ≤ 1)
      (by positivity : (0 : ℝ) ≤ chi.conductor)]
  have hrightNonneg : 0 ≤ Real.log ((q : ℝ) * (T + 2)) :=
    hleftNonneg.trans hlog
  have hsquare :
      Real.log ((chi.conductor : ℝ) * (T + 2)) ^ 2 ≤
        Real.log ((q : ℝ) * (T + 2)) ^ 2 :=
    sq_le_sq₀ hleftNonneg hrightNonneg |>.2 hlog
  rw [dirichletNontrivialZeroReciprocalMultiplicitySum_eq_inducingPrimitive
    chi T]
  exact hbase.trans
    (mul_le_mul_of_nonneg_left hsquare (by positivity))

end

section
open Complex

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi

noncomputable def dirichletExceptionalLFunctionZerosFinset
    (M : ℕ) {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (T : ℝ) : Finset ℂ := by
  classical
  exact (dirichletNontrivialLFunctionZerosFinset chi T).filter
    (fun rho : ℂ =>
      (1 - 1 / ((M : ℝ) ^ 2 *
           Real.log ((q : ℝ) * (|rho.im| + 2))) ≤ rho.re ∧
         regularizedDirichletLFunctionProduct q rho = 0 ∧
           analyticOrderNatAt
               (regularizedDirichletLFunctionProduct q) rho = 1 ∧
             (∀ zeta : ℂ,
               1 - 1 / ((M : ℝ) ^ 2 *
                   Real.log ((q : ℝ) * (|zeta.im| + 2))) ≤ zeta.re →
                 regularizedDirichletLFunctionProduct q zeta = 0 →
                   zeta = rho) ∧
               ∃ psi : DirichletCharacter ℂ q,
                 (psi ≠ 1 ∧
                    DirichletCharacter.completedLFunction psi.primitiveCharacter rho = 0) ∧
                   chi = psi ∧ psi ^ 2 = 1 ∧ rho.im = 0 ∧
                     analyticOrderNatAt
                         (DirichletCharacter.LFunction psi) rho = 1 ∧
                       ∀ eta : DirichletCharacter ℂ q,
                         (DirichletCharacter.LFunction eta rho = 0 ∧
                            0 < rho.re ∧ rho.re < 1) →
                           eta = psi))

noncomputable def dirichletNonexceptionalLFunctionZerosFinset
    (M : ℕ) {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (T : ℝ) : Finset ℂ := by
  classical
  exact (dirichletNontrivialLFunctionZerosFinset chi T).filter
    fun rho =>
      ¬ (1 - 1 / ((M : ℝ) ^ 2 *
             Real.log ((q : ℝ) * (|rho.im| + 2))) ≤ rho.re ∧
           regularizedDirichletLFunctionProduct q rho = 0 ∧
             analyticOrderNatAt
                 (regularizedDirichletLFunctionProduct q) rho = 1 ∧
               (∀ zeta : ℂ,
                 1 - 1 / ((M : ℝ) ^ 2 *
                     Real.log ((q : ℝ) * (|zeta.im| + 2))) ≤ zeta.re →
                   regularizedDirichletLFunctionProduct q zeta = 0 →
                     zeta = rho) ∧
                 ∃ psi : DirichletCharacter ℂ q,
                   (psi ≠ 1 ∧
                      DirichletCharacter.completedLFunction psi.primitiveCharacter rho = 0) ∧
                     chi = psi ∧ psi ^ 2 = 1 ∧ rho.im = 0 ∧
                       analyticOrderNatAt
                           (DirichletCharacter.LFunction psi) rho = 1 ∧
                         ∀ eta : DirichletCharacter ℂ q,
                           (DirichletCharacter.LFunction eta rho = 0 ∧
                              0 < rho.re ∧ rho.re < 1) →
                             eta = psi)

end

section
open Complex

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
@[simp]
theorem mem_dirichletExceptionalLFunctionZerosFinset_iff
    {M q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q}
    {T : ℝ} {rho : ℂ} :
    rho ∈ dirichletExceptionalLFunctionZerosFinset M chi T ↔
      (DirichletCharacter.LFunction chi rho = 0 ∧
        0 < rho.re ∧ rho.re < 1) ∧
        |rho.im| ≤ |T| ∧
          (1 - 1 / ((M : ℝ) ^ 2 *
              Real.log ((q : ℝ) * (|rho.im| + 2))) ≤ rho.re ∧
            regularizedDirichletLFunctionProduct q rho = 0 ∧
              analyticOrderNatAt
                  (regularizedDirichletLFunctionProduct q) rho = 1 ∧
                (∀ zeta : ℂ,
                  1 - 1 / ((M : ℝ) ^ 2 *
                      Real.log ((q : ℝ) * (|zeta.im| + 2))) ≤ zeta.re →
                    regularizedDirichletLFunctionProduct q zeta = 0 →
                      zeta = rho) ∧
                  ∃ psi : DirichletCharacter ℂ q,
                    (psi ≠ 1 ∧
                       DirichletCharacter.completedLFunction psi.primitiveCharacter rho = 0) ∧
                      chi = psi ∧ psi ^ 2 = 1 ∧ rho.im = 0 ∧
                        analyticOrderNatAt
                            (DirichletCharacter.LFunction psi) rho = 1 ∧
                          ∀ eta : DirichletCharacter ℂ q,
                            (DirichletCharacter.LFunction eta rho = 0 ∧
                               0 < rho.re ∧ rho.re < 1) →
                              eta = psi) := by
  classical
  rw [dirichletExceptionalLFunctionZerosFinset, Finset.mem_filter,
    mem_dirichletNontrivialLFunctionZerosFinset_iff, and_assoc]

@[simp]
theorem mem_dirichletNonexceptionalLFunctionZerosFinset_iff
    {M q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q}
    {T : ℝ} {rho : ℂ} :
    rho ∈ dirichletNonexceptionalLFunctionZerosFinset M chi T ↔
      (DirichletCharacter.LFunction chi rho = 0 ∧
        0 < rho.re ∧ rho.re < 1) ∧
        |rho.im| ≤ |T| ∧
          ¬ (1 - 1 / ((M : ℝ) ^ 2 *
              Real.log ((q : ℝ) * (|rho.im| + 2))) ≤ rho.re ∧
            regularizedDirichletLFunctionProduct q rho = 0 ∧
              analyticOrderNatAt
                  (regularizedDirichletLFunctionProduct q) rho = 1 ∧
                (∀ zeta : ℂ,
                  1 - 1 / ((M : ℝ) ^ 2 *
                      Real.log ((q : ℝ) * (|zeta.im| + 2))) ≤ zeta.re →
                    regularizedDirichletLFunctionProduct q zeta = 0 →
                      zeta = rho) ∧
                  ∃ psi : DirichletCharacter ℂ q,
                    (psi ≠ 1 ∧
                       DirichletCharacter.completedLFunction psi.primitiveCharacter rho = 0) ∧
                      chi = psi ∧ psi ^ 2 = 1 ∧ rho.im = 0 ∧
                        analyticOrderNatAt
                            (DirichletCharacter.LFunction psi) rho = 1 ∧
                          ∀ eta : DirichletCharacter ℂ q,
                            (DirichletCharacter.LFunction eta rho = 0 ∧
                               0 < rho.re ∧ rho.re < 1) →
                              eta = psi) := by
  classical
  rw [dirichletNonexceptionalLFunctionZerosFinset, Finset.mem_filter,
    mem_dirichletNontrivialLFunctionZerosFinset_iff, and_assoc]

end

section
open Complex

noncomputable def dirichletExceptionalZeroKernelSum
    (M : ℕ) {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (x T : ℝ) : ℂ :=
  ∑ rho ∈ dirichletExceptionalLFunctionZerosFinset M chi T,
    (analyticOrderNatAt
      (DirichletCharacter.LFunction chi) rho : ℂ) *
        dirichletExplicitFormulaKernel x rho

noncomputable def dirichletNonexceptionalZeroKernelSum
    (M : ℕ) {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (x T : ℝ) : ℂ :=
  ∑ rho ∈ dirichletNonexceptionalLFunctionZerosFinset M chi T,
    (analyticOrderNatAt
      (DirichletCharacter.LFunction chi) rho : ℂ) *
        dirichletExplicitFormulaKernel x rho

theorem card_dirichletExceptionalLFunctionZerosFinset_le_one
    (M : ℕ) {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (T : ℝ) :
    (dirichletExceptionalLFunctionZerosFinset M chi T).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro rho hrho zeta hzeta
  have hr :=
    (mem_dirichletExceptionalLFunctionZerosFinset_iff.mp hrho).2.2
  have hz :=
    (mem_dirichletExceptionalLFunctionZerosFinset_iff.mp hzeta).2.2
  exact (hr.2.2.2.1 zeta hz.1 hz.2.1).symm

theorem
    exists_nat_exceptional_card_le_one_and_norm_nonexceptionalZeroKernelSum_le :
    ∃ M A : ℕ, 2 ≤ M ∧ 37 ≤ A ∧
      (∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q) (T : ℝ),
          (dirichletExceptionalLFunctionZerosFinset M chi T).card ≤ 1) ∧
        ∀ (q : ℕ) [NeZero q]
          (chi : DirichletCharacter ℂ q) (x T : ℝ),
            4 ≤ x → 2 ≤ T → T ≤ x →
              ‖dirichletNonexceptionalZeroKernelSum M chi x T‖ ≤
                96 * (A : ℝ) *
                  x ^ (1 - 1 / ((M : ℝ) ^ 2 *
                    Real.log ((q : ℝ) * (T + 2)))) *
                      Real.log ((q : ℝ) * (T + 2)) ^ 2 := by
  classical
  obtain ⟨M, hM, hpointwise⟩ :=
    exists_nat_norm_dirichletExplicitFormulaKernel_le_or_exceptional
  obtain ⟨A, hA, hreciprocal⟩ :=
    exists_nat_dirichletNontrivialZeroReciprocalMultiplicitySum_le
  refine ⟨M, A, hM, hA,
    fun q _ chi T =>
      card_dirichletExceptionalLFunctionZerosFinset_le_one M chi T, ?_⟩
  intro q _ chi x T hx hT hTx
  let alpha : ℝ := 1 - 1 / ((M : ℝ) ^ 2 *
    Real.log ((q : ℝ) * (T + 2)))
  let C : ℝ := 12 * x ^ alpha
  let w : ℂ → ℝ := fun rho =>
    (analyticOrderNatAt
      (DirichletCharacter.LFunction chi) rho : ℝ) /
        (1 + |rho.im|)
  have hT0 : 0 ≤ T := by linarith
  have hC0 : 0 ≤ C := by positivity
  have hsubset :
      dirichletNonexceptionalLFunctionZerosFinset M chi T ⊆
        dirichletNontrivialLFunctionZerosFinset chi T := by
    intro rho hrho
    rw [dirichletNonexceptionalLFunctionZerosFinset] at hrho
    exact (Finset.mem_filter.mp hrho).1
  have hsumSubset :
      (∑ rho ∈ dirichletNonexceptionalLFunctionZerosFinset M chi T,
          w rho) ≤
        ∑ rho ∈ dirichletNontrivialLFunctionZerosFinset chi T,
          w rho :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun rho _ _ => div_nonneg (Nat.cast_nonneg _)
        (add_nonneg zero_le_one (abs_nonneg _)))
  have hterm : ∀ rho ∈
      dirichletNonexceptionalLFunctionZerosFinset M chi T,
      ‖(analyticOrderNatAt
          (DirichletCharacter.LFunction chi) rho : ℂ) *
            dirichletExplicitFormulaKernel x rho‖ ≤ C * w rho := by
    intro rho hrho
    obtain ⟨hzero, hheight, hnotExceptional⟩ :=
      mem_dirichletNonexceptionalLFunctionZerosFinset_iff.mp hrho
    have hheight' : |rho.im| ≤ T := by
      simpa [abs_of_nonneg hT0] using hheight
    have hsplit := hpointwise q chi rho hzero x T hx hT hTx hheight'
    have hkernel :
        ‖dirichletExplicitFormulaKernel x rho‖ ≤
          12 * x ^ alpha / (1 + |rho.im|) := by
      rcases hsplit with hbound | hexceptional
      · simpa only [alpha] using hbound
      · exact (hnotExceptional hexceptional).elim
    rw [norm_mul, Complex.norm_natCast]
    calc
      (analyticOrderNatAt
          (DirichletCharacter.LFunction chi) rho : ℝ) *
            ‖dirichletExplicitFormulaKernel x rho‖ ≤
          (analyticOrderNatAt
            (DirichletCharacter.LFunction chi) rho : ℝ) *
              (12 * x ^ alpha / (1 + |rho.im|)) :=
        mul_le_mul_of_nonneg_left hkernel (by positivity)
      _ = C * w rho := by
        dsimp [C, w]
        ring
  have hreciprocalBound := hreciprocal q chi T hT
  calc
    _ ≤ ∑ rho ∈ dirichletNonexceptionalLFunctionZerosFinset M chi T,
        C * w rho := norm_sum_le_of_le _ hterm
    _ = C *
        ∑ rho ∈ dirichletNonexceptionalLFunctionZerosFinset M chi T,
          w rho := by rw [Finset.mul_sum]
    _ ≤ C *
        ∑ rho ∈ dirichletNontrivialLFunctionZerosFinset chi T,
          w rho := mul_le_mul_of_nonneg_left hsumSubset hC0
    _ = C * dirichletNontrivialZeroReciprocalMultiplicitySum chi T := by
      rw [dirichletNontrivialZeroReciprocalMultiplicitySum]
    _ ≤ C * (8 * (A : ℝ) *
        Real.log ((q : ℝ) * (T + 2)) ^ 2) :=
      mul_le_mul_of_nonneg_left hreciprocalBound hC0
    _ = 96 * (A : ℝ) *
        x ^ (1 - 1 / ((M : ℝ) ^ 2 *
          Real.log ((q : ℝ) * (T + 2)))) *
            Real.log ((q : ℝ) * (T + 2)) ^ 2 := by
      dsimp [C, alpha]
      ring

end

section
open Complex

local instance {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) : NeZero chi.conductor :=
  inducingEulerProductConductorNeZero chi
theorem dirichletNontrivialZeroKernelSum_eq_nonexceptional_add_exceptional
    (M : ℕ) {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (x T : ℝ) :
    dirichletNontrivialZeroKernelSum chi x T =
      dirichletNonexceptionalZeroKernelSum M chi x T +
        dirichletExceptionalZeroKernelSum M chi x T := by
  classical
  rw [dirichletNontrivialZeroKernelSum,
    dirichletNonexceptionalZeroKernelSum,
    dirichletExceptionalZeroKernelSum,
    dirichletNonexceptionalLFunctionZerosFinset,
    dirichletExceptionalLFunctionZerosFinset]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (dirichletNontrivialLFunctionZerosFinset chi T)
    (fun (rho : ℂ) =>
      (1 - 1 / ((M : ℝ) ^ 2 *
          Real.log ((q : ℝ) * (|rho.im| + 2))) ≤ rho.re ∧
        regularizedDirichletLFunctionProduct q rho = 0 ∧
          analyticOrderNatAt
              (regularizedDirichletLFunctionProduct q) rho = 1 ∧
            (∀ zeta : ℂ,
              1 - 1 / ((M : ℝ) ^ 2 *
                  Real.log ((q : ℝ) * (|zeta.im| + 2))) ≤ zeta.re →
                regularizedDirichletLFunctionProduct q zeta = 0 →
                  zeta = rho) ∧
              ∃ psi : DirichletCharacter ℂ q,
                (psi ≠ 1 ∧
                   DirichletCharacter.completedLFunction psi.primitiveCharacter rho = 0) ∧
                  chi = psi ∧ psi ^ 2 = 1 ∧ rho.im = 0 ∧
                    analyticOrderNatAt
                        (DirichletCharacter.LFunction psi) rho = 1 ∧
                      ∀ eta : DirichletCharacter ℂ q,
                        (DirichletCharacter.LFunction eta rho = 0 ∧
                           0 < rho.re ∧ rho.re < 1) →
                          eta = psi))
    (fun rho =>
      (analyticOrderNatAt
        (DirichletCharacter.LFunction chi) rho : ℂ) *
          dirichletExplicitFormulaKernel x rho)
  simpa [add_comm] using hsplit.symm

end

noncomputable def siegelWalfiszHeight (x : ℕ) : ℝ :=
  Real.exp (Real.sqrt (Real.log (x : ℝ)))

theorem eventually_siegelWalfiszHeight_conditions
    (D : ℝ) (_hD : 0 < D) (M : ℕ) (hM : 2 ≤ M) :
    ∀ᶠ x : ℕ in Filter.atTop,
      4 ≤ x ∧
        1 ≤ Real.log (x : ℝ) ∧
          2 ≤ siegelWalfiszHeight x ∧
            siegelWalfiszHeight x ≤ (x : ℝ) ∧
              Real.log (x : ℝ) ^ D ≤ siegelWalfiszHeight x ∧
                4 * Real.sqrt (Real.log (x : ℝ)) ^ 4 ≤
                    Real.exp (Real.sqrt (Real.log (x : ℝ)) / 2) ∧
                  16 * Real.sqrt (Real.log (x : ℝ)) ^ 2 ≤
                    Real.exp (Real.sqrt (Real.log (x : ℝ)) /
                      (8 * (M : ℝ) ^ 2)) := by
  have hxTop : Tendsto (fun x : ℕ ↦ (x : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hLTop : Tendsto (fun x : ℕ ↦ Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hxTop
  have huTop : Tendsto
      (fun x : ℕ ↦ Real.sqrt (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hLTop
  have hheightTwo : ∀ᶠ x : ℕ in atTop, 2 ≤ siegelWalfiszHeight x :=
    (Real.tendsto_exp_atTop.comp huTop).eventually
      (eventually_ge_atTop 2)
  have hmodulus : ∀ᶠ x : ℕ in atTop,
      Real.log (x : ℝ) ^ D ≤ siegelWalfiszHeight x := by
    have hdom := ((isLittleO_rpow_exp_atTop (2 * D)).comp_tendsto huTop).eventuallyLE
    filter_upwards [hdom,
      hLTop.eventually (eventually_ge_atTop (0 : ℝ))] with x hdomx hLx
    let L : ℝ := Real.log (x : ℝ)
    let u : ℝ := Real.sqrt L
    have hu0 : 0 ≤ u := by dsimp [u]; positivity
    have husq : u ^ 2 = L := by
      dsimp [u]
      exact Real.sq_sqrt (by simpa [L] using hLx)
    have hpow : L ^ D = u ^ (2 * D) := by
      calc
        L ^ D = (u ^ 2) ^ D := by rw [husq]
        _ = (u ^ (2 : ℝ)) ^ D := by rw [Real.rpow_two]
        _ = u ^ (2 * D) := (Real.rpow_mul hu0 2 D).symm
    simp only [Function.comp_apply, Real.norm_eq_abs] at hdomx
    rw [abs_of_nonneg (Real.rpow_nonneg hu0 (2 * D)),
      abs_of_pos (Real.exp_pos u)] at hdomx
    simpa [L, u, siegelWalfiszHeight, hpow] using hdomx
  have hfour : ∀ᶠ x : ℕ in atTop,
      4 * Real.sqrt (Real.log (x : ℝ)) ^ 4 ≤
        Real.exp (Real.sqrt (Real.log (x : ℝ)) / 2) := by
    have hdom := (((isLittleO_pow_exp_pos_mul_atTop 4
      (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_left 4).comp_tendsto
        huTop).eventuallyLE
    filter_upwards [hdom] with x hdomx
    let u : ℝ := Real.sqrt (Real.log (x : ℝ))
    have hu0 : 0 ≤ u := by dsimp [u]; positivity
    have hleft : 0 ≤ 4 * u ^ 4 := by positivity
    simp only [Function.comp_apply, Real.norm_eq_abs] at hdomx
    rw [abs_of_nonneg hleft,
      abs_of_pos (Real.exp_pos ((1 / 2 : ℝ) * u))] at hdomx
    simpa [u, div_eq_mul_inv, mul_comm] using hdomx
  have hb : 0 < (1 / (8 * (M : ℝ) ^ 2) : ℝ) := by
    have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.zero_lt_of_lt hM
    positivity
  have hsixteen : ∀ᶠ x : ℕ in atTop,
      16 * Real.sqrt (Real.log (x : ℝ)) ^ 2 ≤
        Real.exp (Real.sqrt (Real.log (x : ℝ)) /
          (8 * (M : ℝ) ^ 2)) := by
    have hlittle := (isLittleO_pow_exp_pos_mul_atTop 2 hb).const_mul_left 16
    have hdom := (hlittle.comp_tendsto huTop).eventuallyLE
    filter_upwards [hdom] with x hdomx
    let u : ℝ := Real.sqrt (Real.log (x : ℝ))
    have hu0 : 0 ≤ u := by dsimp [u]; positivity
    have hleft : 0 ≤ 16 * u ^ 2 := by positivity
    simp only [Function.comp_apply, Real.norm_eq_abs] at hdomx
    rw [abs_of_nonneg hleft,
      abs_of_pos (Real.exp_pos ((1 / (8 * (M : ℝ) ^ 2)) * u))] at hdomx
    simpa [u, div_eq_mul_inv, mul_comm] using hdomx
  filter_upwards [eventually_ge_atTop 4,
    hLTop.eventually (eventually_ge_atTop (1 : ℝ)), hheightTwo,
    hmodulus, hfour, hsixteen] with x hx hL hheight hmodulus hfour hsixteen
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have huL : Real.sqrt (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) := by
    have hsquare := Real.sq_sqrt (zero_le_one.trans hL)
    have hu := Real.one_le_sqrt.mpr hL
    nlinarith
  have hheightX : siegelWalfiszHeight x ≤ (x : ℝ) := by
    calc
      siegelWalfiszHeight x ≤ Real.exp (Real.log (x : ℝ)) :=
        Real.exp_monotone huL
      _ = (x : ℝ) := Real.exp_log hxpos
  exact ⟨hx, hL, hheight, hheightX, hmodulus, hfour, hsixteen⟩

theorem log_modulus_mul_siegelWalfiszHeight_add_two_bounds
    {x q : ℕ} [NeZero q]
    (hxlog : 1 ≤ Real.log (x : ℝ))
    (hq : (q : ℝ) ≤ siegelWalfiszHeight x) :
    0 < Real.log ((q : ℝ) * (siegelWalfiszHeight x + 2)) ∧
      Real.log ((q : ℝ) * (siegelWalfiszHeight x + 2)) ≤
        4 * Real.sqrt (Real.log (x : ℝ)) := by
  let u : ℝ := Real.sqrt (Real.log (x : ℝ))
  let T : ℝ := Real.exp u
  have hu : 1 ≤ u := by
    dsimp [u]
    exact Real.one_le_sqrt.mpr hxlog
  have hTtwo : 2 < T := by
    dsimp [T]
    exact Real.exp_one_gt_two.trans_le (Real.exp_monotone hu)
  have hqone : (1 : ℝ) ≤ q := by
    exact_mod_cast NeZero.pos q
  have hprodOne : 1 < (q : ℝ) * (T + 2) := by
    have hTadd : 1 < T + 2 := by linarith
    nlinarith [mul_le_mul hqone hTadd.le (by norm_num : (0 : ℝ) ≤ 1)
      (by positivity : (0 : ℝ) ≤ (q : ℝ))]
  have hTadd : T + 2 ≤ 3 * T := by linarith
  have hTsqThree : 3 ≤ T ^ 2 := by nlinarith [sq_nonneg (T - 2)]
  have hprodPow : (q : ℝ) * (T + 2) ≤ T ^ 4 := by
    calc
      (q : ℝ) * (T + 2) ≤ T * (T + 2) :=
        mul_le_mul_of_nonneg_right hq (by positivity)
      _ ≤ T * (3 * T) := mul_le_mul_of_nonneg_left hTadd (by positivity)
      _ = 3 * T ^ 2 := by ring
      _ ≤ T ^ 2 * T ^ 2 :=
        mul_le_mul_of_nonneg_right hTsqThree (sq_nonneg T)
      _ = T ^ 4 := by ring
  have hlogT : Real.log T = u := by simp [T]
  constructor
  · exact Real.log_pos hprodOne
  · have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (q : ℝ) * (T + 2))
      hprodPow
    rw [Real.log_pow, hlogT] at hlog
    simpa [u, T, siegelWalfiszHeight] using hlog

theorem mul_dirichletExplicitFormulaErrorScale_siegelWalfiszHeight_le
    (K : ℝ) (hK : 0 ≤ K) {x q : ℕ} [NeZero q]
    (hxlog : 1 ≤ Real.log (x : ℝ))
    (hq : (q : ℝ) ≤ siegelWalfiszHeight x)
    (habsorb : 4 * Real.sqrt (Real.log (x : ℝ)) ^ 4 ≤
      Real.exp (Real.sqrt (Real.log (x : ℝ)) / 2)) :
    K * dirichletExplicitFormulaErrorScale
        (x : ℝ) q (siegelWalfiszHeight x) ≤
      K * ((x : ℝ) * Real.exp
        (-(1 / 2 : ℝ) * Real.sqrt (Real.log (x : ℝ)))) := by
  let L : ℝ := Real.log (x : ℝ)
  let u : ℝ := Real.sqrt L
  let T : ℝ := Real.exp u
  have hL : 1 ≤ L := by simpa [L] using hxlog
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hu : 1 ≤ u := by
    dsimp [u]
    exact Real.one_le_sqrt.mpr hL
  have huL : u ≤ L := by
    have husq : u ^ 2 = L := by
      dsimp [u]
      exact Real.sq_sqrt (zero_le_one.trans hL)
    nlinarith
  have hxone : (1 : ℝ) < x :=
    (Real.log_pos_iff (Nat.cast_nonneg x)).mp
      (zero_lt_one.trans_le hxlog)
  have hxpos : (0 : ℝ) < x := zero_lt_one.trans hxone
  have hqpos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hqone : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hqT : (q : ℝ) ≤ T := by
    simpa [T, u, L, siegelWalfiszHeight] using hq
  have hlogqNonneg : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hqone
  have hlogq : Real.log (q : ℝ) ≤ u := by
    calc
      Real.log (q : ℝ) ≤ Real.log T := Real.log_le_log hqpos hqT
      _ = u := by simp [T]
  have hlogProductNonneg : 0 ≤ Real.log ((x : ℝ) * q) := by
    rw [Real.log_mul hxpos.ne' hqpos.ne']
    exact add_nonneg (zero_le_one.trans hL) hlogqNonneg
  have hlogProduct : Real.log ((x : ℝ) * q) ≤ 2 * L := by
    rw [Real.log_mul hxpos.ne' hqpos.ne']
    linarith
  have hlogSquare : Real.log ((x : ℝ) * q) ^ 2 ≤ 4 * u ^ 4 := by
    have hsquare := pow_le_pow_left₀ hlogProductNonneg hlogProduct 2
    have husq : u ^ 2 = L := by
      dsimp [u]
      exact Real.sq_sqrt (zero_le_one.trans hL)
    calc
      Real.log ((x : ℝ) * q) ^ 2 ≤ (2 * L) ^ 2 := hsquare
      _ = 4 * u ^ 4 := by rw [← husq]; ring
  have habsorb' : 4 * u ^ 4 ≤ Real.exp (u / 2) := by
    simpa [u, L] using habsorb
  have hTpos : 0 < T := by positivity
  rw [dirichletExplicitFormulaErrorScale]
  calc
    K * ((x : ℝ) * Real.log ((x : ℝ) * q) ^ 2 / T) ≤
        K * ((x : ℝ) * (4 * u ^ 4) / T) := by
      gcongr
    _ ≤ K * ((x : ℝ) * Real.exp (u / 2) / T) := by
      gcongr
    _ = K * ((x : ℝ) * Real.exp (-(1 / 2 : ℝ) * u)) := by
      change K * ((x : ℝ) * Real.exp (u / 2) / Real.exp u) = _
      rw [div_eq_mul_inv, ← Real.exp_neg]
      calc
        K * ((x : ℝ) * Real.exp (u / 2) * Real.exp (-u)) =
            K * ((x : ℝ) * (Real.exp (u / 2) * Real.exp (-u))) := by ring
        _ = K * ((x : ℝ) * Real.exp (u / 2 + -u)) := by
          rw [← Real.exp_add]
        _ = K * ((x : ℝ) * Real.exp (-(1 / 2 : ℝ) * u)) := by
          congr 3
          ring
    _ = K * ((x : ℝ) * Real.exp
        (-(1 / 2 : ℝ) * Real.sqrt (Real.log (x : ℝ)))) := by
      rfl

theorem dirichletNonexceptionalSiegelWalfiszEnvelope_le
    (A M : ℕ) (hM : 2 ≤ M) {x q : ℕ} [NeZero q]
    (hxlog : 1 ≤ Real.log (x : ℝ))
    (hq : (q : ℝ) ≤ siegelWalfiszHeight x)
    (habsorb : 16 * Real.sqrt (Real.log (x : ℝ)) ^ 2 ≤
      Real.exp (Real.sqrt (Real.log (x : ℝ)) /
        (8 * (M : ℝ) ^ 2))) :
    96 * (A : ℝ) *
        (x : ℝ) ^ (1 - 1 / ((M : ℝ) ^ 2 *
          Real.log ((q : ℝ) * (siegelWalfiszHeight x + 2)))) *
            Real.log ((q : ℝ) * (siegelWalfiszHeight x + 2)) ^ 2 ≤
      96 * (A : ℝ) * ((x : ℝ) * Real.exp
        (-(1 / (8 * (M : ℝ) ^ 2)) *
          Real.sqrt (Real.log (x : ℝ)))) := by
  let L : ℝ := Real.log (x : ℝ)
  let u : ℝ := Real.sqrt L
  let T : ℝ := Real.exp u
  let m : ℝ := (M : ℝ) ^ 2
  let V : ℝ := Real.log ((q : ℝ) * (T + 2))
  have hL : 1 ≤ L := by simpa [L] using hxlog
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hu : 1 ≤ u := by
    dsimp [u]
    exact Real.one_le_sqrt.mpr hL
  have hupos : 0 < u := zero_lt_one.trans_le hu
  have husq : u ^ 2 = L := by
    dsimp [u]
    exact Real.sq_sqrt (zero_le_one.trans hL)
  have hmpos : 0 < m := by
    dsimp [m]
    positivity
  have hxone : (1 : ℝ) < x :=
    (Real.log_pos_iff (Nat.cast_nonneg x)).mp
      (zero_lt_one.trans_le hxlog)
  have hxpos : (0 : ℝ) < x := zero_lt_one.trans hxone
  have hVbounds : 0 < V ∧ V ≤ 4 * u := by
    simpa [V, T, u, L, siegelWalfiszHeight] using
      (log_modulus_mul_siegelWalfiszHeight_add_two_bounds hxlog hq)
  have hden : 0 < m * V := mul_pos hmpos hVbounds.1
  have hdenUpper : m * V ≤ 4 * m * u := by
    calc
      m * V ≤ m * (4 * u) :=
        mul_le_mul_of_nonneg_left hVbounds.2 hmpos.le
      _ = 4 * m * u := by ring
  have hreciprocal : 1 / (4 * m * u) ≤ 1 / (m * V) :=
    one_div_le_one_div_of_le (by positivity) hdenUpper
  have hscaledReciprocal :
      L * (1 / (4 * m * u)) ≤ L * (1 / (m * V)) :=
    mul_le_mul_of_nonneg_left hreciprocal (zero_le_one.trans hL)
  have hcancel : L * (1 / (4 * m * u)) = u / (4 * m) := by
    rw [← husq]
    field_simp [hmpos.ne', hupos.ne']
  have hlogExponent :
      L * (1 - 1 / (m * V)) ≤ L - u / (4 * m) := by
    calc
      L * (1 - 1 / (m * V)) = L - L * (1 / (m * V)) := by ring
      _ ≤ L - L * (1 / (4 * m * u)) :=
        sub_le_sub_left hscaledReciprocal L
      _ = L - u / (4 * m) := by rw [hcancel]
  have hxpower :
      (x : ℝ) ^ (1 - 1 / (m * V)) ≤
        (x : ℝ) * Real.exp (-(u / (4 * m))) := by
    rw [Real.rpow_def_of_pos hxpos]
    calc
      Real.exp (Real.log (x : ℝ) * (1 - 1 / (m * V))) ≤
          Real.exp (L - u / (4 * m)) := by
        apply Real.exp_monotone
        simpa [L] using hlogExponent
      _ = Real.exp L * Real.exp (-(u / (4 * m))) := by
        rw [show L - u / (4 * m) = L + -(u / (4 * m)) by ring,
          Real.exp_add]
      _ = (x : ℝ) * Real.exp (-(u / (4 * m))) := by
        change Real.exp (Real.log (x : ℝ)) * Real.exp (-(u / (4 * m))) = _
        rw [Real.exp_log hxpos]
  have hVsquare : V ^ 2 ≤ 16 * u ^ 2 := by
    have hsquare := pow_le_pow_left₀ hVbounds.1.le hVbounds.2 2
    calc
      V ^ 2 ≤ (4 * u) ^ 2 := hsquare
      _ = 16 * u ^ 2 := by ring
  have habsorb' : 16 * u ^ 2 ≤ Real.exp (u / (8 * m)) := by
    simpa [u, L, m] using habsorb
  change 96 * (A : ℝ) *
      (x : ℝ) ^ (1 - 1 / (m * V)) * V ^ 2 ≤ _
  calc
    96 * (A : ℝ) * (x : ℝ) ^ (1 - 1 / (m * V)) * V ^ 2 ≤
        96 * (A : ℝ) *
          ((x : ℝ) * Real.exp (-(u / (4 * m)))) * V ^ 2 := by
      gcongr
    _ ≤ 96 * (A : ℝ) *
          ((x : ℝ) * Real.exp (-(u / (4 * m)))) * (16 * u ^ 2) := by
      gcongr
    _ ≤ 96 * (A : ℝ) *
          ((x : ℝ) * Real.exp (-(u / (4 * m)))) *
            Real.exp (u / (8 * m)) := by
      gcongr
    _ = 96 * (A : ℝ) * ((x : ℝ) *
        Real.exp (-(1 / (8 * m)) * u)) := by
      calc
        96 * (A : ℝ) * ((x : ℝ) * Real.exp (-(u / (4 * m)))) *
            Real.exp (u / (8 * m)) =
          96 * (A : ℝ) * ((x : ℝ) *
            (Real.exp (-(u / (4 * m))) * Real.exp (u / (8 * m)))) := by ring
        _ = 96 * (A : ℝ) * ((x : ℝ) *
            Real.exp (-(u / (4 * m)) + u / (8 * m))) := by
          rw [← Real.exp_add]
        _ = 96 * (A : ℝ) * ((x : ℝ) *
            Real.exp (-(1 / (8 * m)) * u)) := by
          congr 3
          ring
    _ = 96 * (A : ℝ) * ((x : ℝ) * Real.exp
        (-(1 / (8 * (M : ℝ) ^ 2)) *
          Real.sqrt (Real.log (x : ℝ)))) := by
      rfl

theorem twistedChebyshevSum_one_eq_psi (x : ℕ) :
    twistedChebyshevSum x 1
        (1 : DirichletCharacter ℂ 1) =
      (Chebyshev.psi (x : ℝ) : ℂ) := by
  have h := centeredTwistedChebyshevSum_one x
  rw [centeredTwistedChebyshevSum, ite_eq_left rfl] at h
  exact sub_eq_zero.mp h

theorem dirichletExceptionalLFunctionZerosFinset_one_eq_empty
    (M : ℕ) (T : ℝ) :
    dirichletExceptionalLFunctionZerosFinset
        M (1 : DirichletCharacter ℂ 1) T = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro rho hrho
  have hexceptional :=
    (mem_dirichletExceptionalLFunctionZerosFinset_iff.mp
      hrho).2.2
  obtain ⟨_, _, _, _, psi, hpsi, _⟩ := hexceptional
  exact hpsi.1 (DirichletCharacter.level_one psi)

theorem dirichletExceptionalZeroKernelSum_one_eq_zero
    (M : ℕ) (x T : ℝ) :
    dirichletExceptionalZeroKernelSum
        M (1 : DirichletCharacter ℂ 1) x T = 0 := by
  rw [dirichletExceptionalZeroKernelSum,
    dirichletExceptionalLFunctionZerosFinset_one_eq_empty]
  simp

theorem exists_abs_chebyshevPsi_sub_natCast_le_exp_neg_sqrtLog :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∃ X0 : ℕ, 4 ≤ X0 ∧
        ∀ x : ℕ, X0 ≤ x →
          |Chebyshev.psi (x : ℝ) - (x : ℝ)| ≤
            C * ((x : ℝ) *
              Real.exp (-c * Real.sqrt (Real.log (x : ℝ)))) := by
  obtain ⟨K, hK, hformula⟩ :=
    exists_nat_norm_twistedChebyshevSum_sub_dirichletExplicitFormulaMainZeroTerms_le
  obtain ⟨M, A, hM, _hA, _hcard, hnonexceptional⟩ :=
    exists_nat_exceptional_card_le_one_and_norm_nonexceptionalZeroKernelSum_le
  let cN : ℝ := 1 / (8 * (M : ℝ) ^ 2)
  let c : ℝ := min (1 / 2 : ℝ) cN
  let C : ℝ := (K : ℝ) + 96 * (A : ℝ)
  have hcN : 0 < cN := by
    dsimp [cN]
    have hMpos : (0 : ℝ) < M := by
      exact_mod_cast Nat.zero_lt_of_lt hM
    positivity
  have hc : 0 < c := by
    dsimp [c]
    exact lt_min (by norm_num) hcN
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hevent :=
    eventually_siegelWalfiszHeight_conditions
      1 one_pos M hM
  rw [Filter.eventually_atTop] at hevent
  obtain ⟨X0, hX0⟩ := hevent
  have hX0four : 4 ≤ X0 := (hX0 X0 le_rfl).1
  refine ⟨C, c, hC, hc, X0, hX0four, ?_⟩
  intro x hxX
  obtain ⟨hx, hxlog, hheightTwo, hheightX, _hlogHeight,
    habsorbFour, habsorbTwo⟩ := hX0 x hxX
  let T : ℝ := siegelWalfiszHeight x
  let u : ℝ := Real.sqrt (Real.log (x : ℝ))
  have hu0 : 0 ≤ u := by
    dsimp [u]
    positivity
  have hqHeight : (((1 : ℕ) : ℝ)) ≤
      siegelWalfiszHeight x :=
    (by norm_num : (((1 : ℕ) : ℝ)) ≤ 2).trans hheightTwo
  have hformulaRaw := hformula 1
    (1 : DirichletCharacter ℂ 1) T hheightTwo x hx hheightX
  have hformulaHeight :
      ‖twistedChebyshevSum x 1
            (1 : DirichletCharacter ℂ 1) -
          dirichletExplicitFormulaMainZeroTerms
            (1 : DirichletCharacter ℂ 1) (x : ℝ) T‖ ≤
        (K : ℝ) * ((x : ℝ) * Real.exp (-(1 / 2 : ℝ) * u)) := by
    exact hformulaRaw.trans
      (by
        simpa [T, u] using
          (mul_dirichletExplicitFormulaErrorScale_siegelWalfiszHeight_le
            (K : ℝ) (Nat.cast_nonneg K) hxlog hqHeight habsorbFour))
  have hnonexceptionalRaw := hnonexceptional 1
    (1 : DirichletCharacter ℂ 1) (x : ℝ) T
      (by exact_mod_cast hx) hheightTwo hheightX
  have hnonexceptionalHeight :
      ‖dirichletNonexceptionalZeroKernelSum M
          (1 : DirichletCharacter ℂ 1) (x : ℝ) T‖ ≤
        96 * (A : ℝ) * ((x : ℝ) * Real.exp (-cN * u)) := by
    exact hnonexceptionalRaw.trans
      (by
        simpa only [T, u, cN] using
          (dirichletNonexceptionalSiegelWalfiszEnvelope_le
            A M hM hxlog hqHeight habsorbTwo))
  have hcHalf : c ≤ (1 / 2 : ℝ) := min_le_left _ _
  have hcNbound : c ≤ cN := min_le_right _ _
  have hformulaCommon :
      ‖twistedChebyshevSum x 1
            (1 : DirichletCharacter ℂ 1) -
          dirichletExplicitFormulaMainZeroTerms
            (1 : DirichletCharacter ℂ 1) (x : ℝ) T‖ ≤
        (K : ℝ) * ((x : ℝ) * Real.exp (-c * u)) := by
    apply hformulaHeight.trans
    gcongr
  have hnonexceptionalCommon :
      ‖dirichletNonexceptionalZeroKernelSum M
          (1 : DirichletCharacter ℂ 1) (x : ℝ) T‖ ≤
        96 * (A : ℝ) * ((x : ℝ) * Real.exp (-c * u)) := by
    apply hnonexceptionalHeight.trans
    gcongr
  have hmain :
      dirichletExplicitFormulaMainZeroTerms
          (1 : DirichletCharacter ℂ 1) (x : ℝ) T =
        ((x : ℝ) : ℂ) -
          dirichletNonexceptionalZeroKernelSum M
            (1 : DirichletCharacter ℂ 1) (x : ℝ) T := by
    rw [dirichletExplicitFormulaMainZeroTerms,
      ite_eq_left rfl,
      dirichletNontrivialZeroKernelSum_eq_nonexceptional_add_exceptional,
      dirichletExceptionalZeroKernelSum_one_eq_zero]
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  change ‖((Chebyshev.psi (x : ℝ) - (x : ℝ) : ℝ) : ℂ)‖ ≤ _
  rw [Complex.ofReal_sub, ← twistedChebyshevSum_one_eq_psi]
  calc
    ‖twistedChebyshevSum x 1
          (1 : DirichletCharacter ℂ 1) - ((x : ℝ) : ℂ)‖ =
        ‖(twistedChebyshevSum x 1
            (1 : DirichletCharacter ℂ 1) -
              dirichletExplicitFormulaMainZeroTerms
                (1 : DirichletCharacter ℂ 1) (x : ℝ) T) -
          dirichletNonexceptionalZeroKernelSum M
            (1 : DirichletCharacter ℂ 1) (x : ℝ) T‖ := by
      rw [hmain]
      congr 1
      ring
    _ ≤ ‖twistedChebyshevSum x 1
            (1 : DirichletCharacter ℂ 1) -
              dirichletExplicitFormulaMainZeroTerms
                (1 : DirichletCharacter ℂ 1) (x : ℝ) T‖ +
          ‖dirichletNonexceptionalZeroKernelSum M
            (1 : DirichletCharacter ℂ 1) (x : ℝ) T‖ := norm_sub_le _ _
    _ ≤ (K : ℝ) * ((x : ℝ) * Real.exp (-c * u)) +
          96 * (A : ℝ) * ((x : ℝ) * Real.exp (-c * u)) :=
      (add_le_add) hformulaCommon hnonexceptionalCommon
    _ = C * ((x : ℝ) *
        Real.exp (-c * Real.sqrt (Real.log (x : ℝ)))) := by
      dsimp [C, u]
      ring

end PrimeGap186
