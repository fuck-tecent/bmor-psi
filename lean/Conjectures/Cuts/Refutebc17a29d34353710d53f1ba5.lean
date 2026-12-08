import Mathlib

/-! Refutation of the desk statement kc-radical-large-sieve-few-chars.

The statement claims the large sieve bound with constant `4` for every family of at most `M₂ ^ cb δ`
Dirichlet characters modulo `N ^ κ`, for all `κ ≤ (log N) ^ A₀` and EVERY `A₀ > 0`.  This is false: when `κ`
is that large there are so many characters modulo `N ^ κ` that the pigeonhole principle produces many
characters which almost agree at all primes of a dyadic window, hence on all products of `u` such primes.

Parameters: `As = 1`, `δ = 1/2`, `A₀ = 4 r` with `1 ≤ r * c`, `c = cb (1/2) > 0`, `N = 2 ^ j`, `j = w u + 1`,
`M₂ = 2 ^ i`, `a = 2 ^ i + 1`, `b = 2 ^ (i + 1)`, `T` a family of `2 ^ (i / r)` characters pairwise
correlated on a set `Sm` of products of window primes inside `(2 ^ i, 2 ^ (i + 1))`, and
`bn n = conj (chi0 n)` on `Sm`, zero elsewhere.

Regions: PROD, WINDOW, PRIMES (independent leaves), PARAM (uses WINDOW and PRIMES),
BOX (pigeonhole lemma `box`, then `setup` which packages everything above), LSF (the main argument). -/

namespace KCR

/-- The primes of the dyadic window `(2^(w-1), 2^w]`. -/
def Pw (w : ℕ) : Finset ℕ := (Finset.Ioc (2 ^ (w - 1)) (2 ^ w)).filter Nat.Prime

/-! ### Region PROD -/

/-- `(chi1 * chi2⁻¹) x = chi1 x * conj (chi2 x)` for complex Dirichlet characters. -/
theorem char_inv_apply (q : ℕ) (chi1 chi2 : DirichletCharacter ℂ q) (x : ZMod q) :
    (chi1 * chi2⁻¹) x = chi1 x * (starRingEnd ℂ) (chi2 x) := by
  rw [MulChar.mul_apply, MulChar.inv_apply_eq_inv']
  by_cases hx : IsUnit x
  · have h1 : ‖chi2 x‖ = 1 := by
      have h := DirichletCharacter.unit_norm_eq_one chi2 hx.unit
      rwa [hx.unit_spec] at h
    rw [Complex.inv_eq_conj h1]
  · rw [MulChar.map_nonunit chi1 hx, zero_mul, zero_mul]

/-- Odd numbers are units modulo a power of a power of two. -/
theorem odd_unit (j κ p : ℕ) (hp : Odd p) : IsUnit ((p : ℕ) : ZMod ((2 ^ j) ^ κ)) := by
  rw [ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow_right _ (Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hp))

theorem pd_prod_close (q : ℕ) [NeZero q] (chi1 chi2 : DirichletCharacter ℂ q) (S : Finset ℕ) (e : ℝ)
    (hclose : ∀ p ∈ S, ‖chi1 ((p : ℕ) : ZMod q) - chi2 ((p : ℕ) : ZMod q)‖ ≤ e) :
    ‖chi1 (((∏ p ∈ S, p : ℕ)) : ZMod q) - chi2 (((∏ p ∈ S, p : ℕ)) : ZMod q)‖ ≤
      (S.card : ℝ) * e := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_mul, map_mul, map_mul]
    have h1 := hclose a (Finset.mem_insert_self a s)
    have h2 := ih (fun p hp => hclose p (Finset.mem_insert_of_mem hp))
    have e1 : chi1 ((a : ℕ) : ZMod q) * chi1 (((∏ p ∈ s, p : ℕ)) : ZMod q) -
        chi2 ((a : ℕ) : ZMod q) * chi2 (((∏ p ∈ s, p : ℕ)) : ZMod q) =
        chi1 ((a : ℕ) : ZMod q) *
          (chi1 (((∏ p ∈ s, p : ℕ)) : ZMod q) - chi2 (((∏ p ∈ s, p : ℕ)) : ZMod q)) +
        (chi1 ((a : ℕ) : ZMod q) - chi2 ((a : ℕ) : ZMod q)) *
          chi2 (((∏ p ∈ s, p : ℕ)) : ZMod q) := by ring
    rw [e1]
    have n1 : ‖chi1 ((a : ℕ) : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one chi1 _
    have n2 : ‖chi2 (((∏ p ∈ s, p : ℕ)) : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one chi2 _
    have m1 : ‖chi1 ((a : ℕ) : ZMod q) *
          (chi1 (((∏ p ∈ s, p : ℕ)) : ZMod q) - chi2 (((∏ p ∈ s, p : ℕ)) : ZMod q))‖ ≤
        (s.card : ℝ) * e := by
      rw [norm_mul]
      have := mul_le_mul_of_nonneg_right n1
        (norm_nonneg (chi1 (((∏ p ∈ s, p : ℕ)) : ZMod q) - chi2 (((∏ p ∈ s, p : ℕ)) : ZMod q)))
      linarith
    have m2 : ‖(chi1 ((a : ℕ) : ZMod q) - chi2 ((a : ℕ) : ZMod q)) *
          chi2 (((∏ p ∈ s, p : ℕ)) : ZMod q)‖ ≤ e := by
      rw [norm_mul]
      have := mul_le_mul_of_nonneg_left n2
        (norm_nonneg (chi1 ((a : ℕ) : ZMod q) - chi2 ((a : ℕ) : ZMod q)))
      linarith
    have := norm_add_le (chi1 ((a : ℕ) : ZMod q) *
          (chi1 (((∏ p ∈ s, p : ℕ)) : ZMod q) - chi2 (((∏ p ∈ s, p : ℕ)) : ZMod q)))
        ((chi1 ((a : ℕ) : ZMod q) - chi2 ((a : ℕ) : ZMod q)) *
          chi2 (((∏ p ∈ s, p : ℕ)) : ZMod q))
    have hc : ((s.card + 1 : ℕ) : ℝ) = (s.card : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [hc]
    linarith

theorem pd_prod_unit (q : ℕ) (S : Finset ℕ)
    (hunit : ∀ p ∈ S, IsUnit ((p : ℕ) : ZMod q)) :
    IsUnit ((((∏ p ∈ S, p : ℕ)) : ZMod q)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.cast_mul]
    exact (hunit a (Finset.mem_insert_self a s)).mul
      (ih (fun p hp => hunit p (Finset.mem_insert_of_mem hp)))

theorem pd_re_lower (x y : ℂ) (hy : ‖y‖ = 1) :
    1 - ‖x - y‖ ≤ (x * (starRingEnd ℂ) y).re := by
  have e1 : x * (starRingEnd ℂ) y = (x - y) * (starRingEnd ℂ) y + y * (starRingEnd ℂ) y := by ring
  have e2 : y * (starRingEnd ℂ) y = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hy]; simp
  rw [e1, e2, Complex.add_re, Complex.one_re]
  have h1 := Complex.abs_re_le_norm ((x - y) * (starRingEnd ℂ) y)
  rw [norm_mul, Complex.norm_conj, hy, mul_one] at h1
  have h2 := neg_abs_le ((x - y) * (starRingEnd ℂ) y).re
  linarith

/-- PLAN B: characters that are `e`-close on the unit primes of `S` are `|S| * e`-close on the product,
in the form of a lower bound for the real part of `chi1 n * conj (chi2 n)`. -/
theorem prod_re (q : ℕ) [NeZero q] (chi1 chi2 : DirichletCharacter ℂ q) (S : Finset ℕ) (e : ℝ)
    (hunit : ∀ p ∈ S, IsUnit ((p : ℕ) : ZMod q))
    (hclose : ∀ p ∈ S, ‖chi1 ((p : ℕ) : ZMod q) - chi2 ((p : ℕ) : ZMod q)‖ ≤ e) :
    1 - (S.card : ℝ) * e ≤
      (chi1 (((∏ p ∈ S, p : ℕ)) : ZMod q) *
        (starRingEnd ℂ) (chi2 (((∏ p ∈ S, p : ℕ)) : ZMod q))).re := by
  have hu := pd_prod_unit q S hunit
  have hy : ‖chi2 (((∏ p ∈ S, p : ℕ)) : ZMod q)‖ = 1 := by
    have h := DirichletCharacter.unit_norm_eq_one chi2 hu.unit
    rwa [hu.unit_spec] at h
  have h1 := pd_re_lower (chi1 (((∏ p ∈ S, p : ℕ)) : ZMod q)) _ hy
  have h2 := pd_prod_close q chi1 chi2 S e hclose
  linarith

theorem pd_re_sum (q : ℕ) (chi1 chi2 : DirichletCharacter ℂ q) (I : Finset ℕ) :
    (∑ n ∈ I, ((chi1 * chi2⁻¹) ((n : ℕ) : ZMod q) : ℂ)).re =
      ∑ n ∈ I, (chi1 ((n : ℕ) : ZMod q) * (starRingEnd ℂ) (chi2 ((n : ℕ) : ZMod q))).re := by
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl (fun n _ => by rw [char_inv_apply])

theorem pd_double (q : ℕ) (T : Finset (DirichletCharacter ℂ q)) (x : ZMod q) :
    ∑ chi1 ∈ T, ∑ chi2 ∈ T, (chi1 x * (starRingEnd ℂ) (chi2 x)).re =
      ‖∑ chi ∈ T, chi x‖ ^ 2 := by
  have h : (∑ chi ∈ T, chi x) * (starRingEnd ℂ) (∑ chi ∈ T, chi x) =
      ∑ chi1 ∈ T, ∑ chi2 ∈ T, chi1 x * (starRingEnd ℂ) (chi2 x) := by
    rw [map_sum, Finset.sum_mul_sum]
  have h2 := congrArg Complex.re h
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_sum] at h2
  rw [Complex.ofReal_re] at h2
  rw [h2]
  exact (Finset.sum_congr rfl (fun c _ => Complex.re_sum _ _)).symm

theorem pd_total_lower (q : ℕ) [NeZero q] (T : Finset (DirichletCharacter ℂ q)) (I : Finset ℕ)
    (Sm : Finset ℕ) (hS : Sm ⊆ I) (D : ℝ)
    (hD : ∀ chi1 ∈ T, ∀ chi2 ∈ T, ∀ n ∈ Sm,
      D ≤ (chi1 ((n : ℕ) : ZMod q) * (starRingEnd ℂ) (chi2 ((n : ℕ) : ZMod q))).re) :
    D * (T.card : ℝ) ^ 2 * (Sm.card : ℝ) ≤
      ∑ chi1 ∈ T, ∑ chi2 ∈ T, (∑ n ∈ I, ((chi1 * chi2⁻¹) ((n : ℕ) : ZMod q) : ℂ)).re := by
  have e1 : ∑ chi1 ∈ T, ∑ chi2 ∈ T, (∑ n ∈ I, ((chi1 * chi2⁻¹) ((n : ℕ) : ZMod q) : ℂ)).re =
      ∑ n ∈ I, ‖∑ chi ∈ T, chi ((n : ℕ) : ZMod q)‖ ^ 2 := by
    have a1 : ∑ chi1 ∈ T, ∑ chi2 ∈ T, (∑ n ∈ I, ((chi1 * chi2⁻¹) ((n : ℕ) : ZMod q) : ℂ)).re =
        ∑ chi1 ∈ T, ∑ n ∈ I, ∑ chi2 ∈ T,
          (chi1 ((n : ℕ) : ZMod q) * (starRingEnd ℂ) (chi2 ((n : ℕ) : ZMod q))).re := by
      refine Finset.sum_congr rfl (fun c1 _ => ?_)
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun c2 _ => pd_re_sum q c1 c2 I)
    rw [a1, Finset.sum_comm]
    exact Finset.sum_congr rfl (fun n _ => pd_double q T _)
  rw [e1]
  have e2 : D * (T.card : ℝ) ^ 2 * (Sm.card : ℝ) ≤
      ∑ n ∈ Sm, ‖∑ chi ∈ T, chi ((n : ℕ) : ZMod q)‖ ^ 2 := by
    have a2 : ∀ n ∈ Sm, D * (T.card : ℝ) ^ 2 ≤ ‖∑ chi ∈ T, chi ((n : ℕ) : ZMod q)‖ ^ 2 := by
      intro n hn
      rw [← pd_double q T _]
      have a3 : ∀ c1 ∈ T, (T.card : ℝ) * D ≤ ∑ c2 ∈ T,
          (c1 ((n : ℕ) : ZMod q) * (starRingEnd ℂ) (c2 ((n : ℕ) : ZMod q))).re := by
        intro c1 h1
        have := Finset.card_nsmul_le_sum T
          (fun c2 => (c1 ((n : ℕ) : ZMod q) * (starRingEnd ℂ) (c2 ((n : ℕ) : ZMod q))).re) D
          (fun c2 h2 => hD c1 h1 c2 h2 n hn)
        rwa [nsmul_eq_mul] at this
      have a4 := Finset.card_nsmul_le_sum T
        (fun c1 => ∑ c2 ∈ T,
          (c1 ((n : ℕ) : ZMod q) * (starRingEnd ℂ) (c2 ((n : ℕ) : ZMod q))).re)
        ((T.card : ℝ) * D) a3
      rw [nsmul_eq_mul] at a4
      nlinarith [a4]
    have a5 := Finset.card_nsmul_le_sum Sm
      (fun n => ‖∑ chi ∈ T, chi ((n : ℕ) : ZMod q)‖ ^ 2) (D * (T.card : ℝ) ^ 2) a2
    rw [nsmul_eq_mul] at a5
    linarith
  have e3 : ∑ n ∈ Sm, ‖∑ chi ∈ T, chi ((n : ℕ) : ZMod q)‖ ^ 2 ≤
      ∑ n ∈ I, ‖∑ chi ∈ T, chi ((n : ℕ) : ZMod q)‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hS (fun n _ _ => by positivity)
  linarith

theorem pd_diag (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) (I : Finset ℕ) :
    (∑ n ∈ I, ((chi * chi⁻¹) ((n : ℕ) : ZMod q) : ℂ)).re ≤ (I.card : ℝ) := by
  rw [pd_re_sum]
  have h : ∀ n ∈ I,
      (chi ((n : ℕ) : ZMod q) * (starRingEnd ℂ) (chi ((n : ℕ) : ZMod q))).re ≤ 1 := by
    intro n _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have h1 : ‖chi ((n : ℕ) : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one chi _
    have h0 := norm_nonneg (chi ((n : ℕ) : ZMod q))
    nlinarith
  have := Finset.sum_le_card_nsmul I _ 1 h
  simpa using this

/-- Averaging over pairs (used by SCS): if all pairs of `T` correlate at least `D` on every `n ∈ Sm`,
then some pair `chi1 ≠ chi2` has a large character sum of `chi1 * chi2⁻¹` over the whole interval. -/
theorem pair_extract (q : ℕ) [NeZero q] (T : Finset (DirichletCharacter ℂ q)) (a b : ℕ)
    (Sm : Finset ℕ) (hS : Sm ⊆ Finset.Icc a b) (D : ℝ) (hT : 2 ≤ T.card)
    (hD : ∀ chi1 ∈ T, ∀ chi2 ∈ T, ∀ n ∈ Sm,
      D ≤ (chi1 ((n : ℕ) : ZMod q) * (starRingEnd ℂ) (chi2 ((n : ℕ) : ZMod q))).re) :
    ∃ chi1 ∈ T, ∃ chi2 ∈ T, chi1 ≠ chi2 ∧
      D * (T.card : ℝ) ^ 2 * (Sm.card : ℝ) - (T.card : ℝ) * ((Finset.Icc a b).card : ℝ) ≤
        (T.card : ℝ) * ((T.card : ℝ) - 1) *
          (∑ n ∈ Finset.Icc a b, ((chi1 * chi2⁻¹) ((n : ℕ) : ZMod q) : ℂ)).re := by
  classical
  by_contra hcon
  push Not at hcon
  have ht2 : (2 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hT
  have htpos : 0 < (T.card : ℝ) * ((T.card : ℝ) - 1) := by nlinarith
  have hlow := pd_total_lower q T (Finset.Icc a b) Sm hS D hD
  have hsplit : ∑ chi1 ∈ T, ∑ chi2 ∈ T,
        (∑ n ∈ Finset.Icc a b, ((chi1 * chi2⁻¹) ((n : ℕ) : ZMod q) : ℂ)).re =
      ∑ c ∈ T, (∑ n ∈ Finset.Icc a b, ((c * c⁻¹) ((n : ℕ) : ZMod q) : ℂ)).re +
      ∑ x ∈ T.offDiag,
        (∑ n ∈ Finset.Icc a b, ((x.1 * x.2⁻¹) ((n : ℕ) : ZMod q) : ℂ)).re := by
    rw [← Finset.sum_product' T T
      (fun c1 c2 => (∑ n ∈ Finset.Icc a b, ((c1 * c2⁻¹) ((n : ℕ) : ZMod q) : ℂ)).re),
      ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag T),
      Finset.sum_diag]
  have hdiag : ∑ c ∈ T, (∑ n ∈ Finset.Icc a b, ((c * c⁻¹) ((n : ℕ) : ZMod q) : ℂ)).re ≤
      (T.card : ℝ) * ((Finset.Icc a b).card : ℝ) := by
    have := Finset.sum_le_card_nsmul T
      (fun c => (∑ n ∈ Finset.Icc a b, ((c * c⁻¹) ((n : ℕ) : ZMod q) : ℂ)).re)
      ((Finset.Icc a b).card : ℝ) (fun c _ => pd_diag q c (Finset.Icc a b))
    rwa [nsmul_eq_mul] at this
  have hne : T.offDiag.Nonempty := by
    rw [← Finset.card_pos, Finset.offDiag_card]
    have : T.card < T.card * T.card := by nlinarith
    omega
  have hlt := Finset.sum_lt_sum_of_nonempty hne
    (f := fun x : DirichletCharacter ℂ q × DirichletCharacter ℂ q =>
      (T.card : ℝ) * ((T.card : ℝ) - 1) *
        (∑ n ∈ Finset.Icc a b, ((x.1 * x.2⁻¹) ((n : ℕ) : ZMod q) : ℂ)).re)
    (g := fun _ => D * (T.card : ℝ) ^ 2 * (Sm.card : ℝ) -
      (T.card : ℝ) * ((Finset.Icc a b).card : ℝ))
    (fun x hx => by
      rw [Finset.mem_offDiag] at hx
      exact hcon x.1 hx.1 x.2 hx.2.1 hx.2.2)
  rw [← Finset.mul_sum, Finset.sum_const, Finset.offDiag_card, nsmul_eq_mul] at hlt
  have hcard : ((T.card * T.card - T.card : ℕ) : ℝ) = (T.card : ℝ) * ((T.card : ℝ) - 1) := by
    have : T.card ≤ T.card * T.card := by nlinarith
    rw [Nat.cast_sub this, Nat.cast_mul]; ring
  rw [hcard] at hlt
  have hoff := lt_of_mul_lt_mul_left hlt htpos.le
  linarith

/-! ### Region WINDOW -/

/-- Lower bound for binomial coefficients (PLAN C, last line). -/
theorem choose_lower (m u E : ℕ) (hu : 1 ≤ u) (h : u * E ≤ m + 1 - u) : E ^ u ≤ m.choose u := by
  have h1 : (m + 1 - u) ^ u ≤ u.factorial * m.choose u := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.pow_sub_le_descFactorial m u
  have h2 : (u * E) ^ u ≤ (m + 1 - u) ^ u := Nat.pow_le_pow_left h u
  have h3 : u.factorial * m.choose u ≤ u ^ u * m.choose u :=
    Nat.mul_le_mul_right _ (Nat.factorial_le_pow u)
  have h4 : u ^ u * E ^ u ≤ u ^ u * m.choose u := by
    rw [← mul_pow]
    exact le_trans h2 (le_trans h1 h3)
  exact Nat.le_of_mul_le_mul_left h4 (Nat.pow_pos (by omega))

/-- Natural-number division estimate (PLAN E, last line, in sharp form). -/
theorem sub_div_le (r X i : ℕ) (hr : 1 ≤ r) (hi : i < r * X) : i - i / r ≤ (r - 1) * X := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
  have hq : i / (1 + r') < X := Nat.div_lt_of_lt_mul hi
  have hm := Nat.div_add_mod i (1 + r')
  have hlt := Nat.mod_lt i (show 0 < 1 + r' by omega)
  have hr' : 1 + r' - 1 = r' := by omega
  rw [hr']
  have h5 : r' * (i / (1 + r') + 1) ≤ r' * X := Nat.mul_le_mul_left r' hq
  have h6 : i - i / (1 + r') = r' * (i / (1 + r')) + i % (1 + r') := by
    have h7 : (1 + r') * (i / (1 + r')) = i / (1 + r') + r' * (i / (1 + r')) := by ring
    omega
  rw [h6]
  have h8 : r' * (i / (1 + r') + 1) = r' * (i / (1 + r')) + r' := by ring
  omega

theorem totient_two_pow (j κ : ℕ) (hj : 1 ≤ j) (hκ : 1 ≤ κ) :
    Nat.totient ((2 ^ j) ^ κ) = 2 ^ (j * κ - 1) := by
  rw [← pow_mul, Nat.totient_prime_pow Nat.prime_two (Nat.mul_pos hj hκ)]
  simp

/-- Window primes are odd primes in `[2^(w-1), 2^w)`. -/
theorem wn_prime_bounds (w p : ℕ) (hw : 2 ≤ w) (hp : p ∈ Pw w) :
    p.Prime ∧ 2 ^ (w - 1) ≤ p ∧ p < 2 ^ w ∧ Odd p := by
  unfold Pw at hp
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  have h2le : 2 ≤ 2 ^ (w - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hodd : Odd p := h3.odd_of_ne_two (by omega)
  refine ⟨h3, h1.le, ?_, hodd⟩
  rcases Nat.lt_or_eq_of_le h2 with h | h
  · exact h
  · exfalso
    have hev : Even p := by
      rw [h]
      exact Nat.even_pow.mpr ⟨even_two, by omega⟩
    exact (Nat.not_even_iff_odd.mpr hodd) hev

/-- Size, parity and prime factors of a product of `u` window primes. -/
theorem wn_prod_facts (w u : ℕ) (hw : 2 ≤ w) (hu : 1 ≤ u) (S : Finset ℕ) (hS : S ⊆ Pw w)
    (hc : S.card = u) :
    2 ^ ((w - 1) * u) ≤ ∏ p ∈ S, p ∧ ∏ p ∈ S, p < 2 ^ (w * u) ∧ Odd (∏ p ∈ S, p) ∧
      (∏ p ∈ S, p).primeFactors = S := by
  have hb : ∀ p ∈ S, p.Prime ∧ 2 ^ (w - 1) ≤ p ∧ p < 2 ^ w ∧ Odd p :=
    fun p hp => wn_prime_bounds w p hw (hS hp)
  have hne : S.Nonempty := by
    rw [← Finset.card_pos]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pow_mul, ← hc]
    exact Finset.pow_card_le_prod S (fun p => p) (2 ^ (w - 1)) (fun p hp => (hb p hp).2.1)
  · have h1 : ∏ p ∈ S, p < ∏ _p ∈ S, 2 ^ w :=
      Finset.prod_lt_prod_of_nonempty₀ (fun p hp => (hb p hp).1.pos)
        (fun p hp => (hb p hp).2.2.1) hne
    rw [Finset.prod_const, hc, ← pow_mul] at h1
    exact h1
  · exact Finset.prod_induction (fun p => p) Odd (fun a b ha hb' => ha.mul hb') odd_one
      (fun p hp => (hb p hp).2.2.2)
  · exact Nat.primeFactors_prod (fun p hp => (hb p hp).1)

/-- PLAN C: many products of `u` distinct window primes share the same dyadic interval. -/
theorem window (w u : ℕ) (hw : 2 ≤ w) (hu : 1 ≤ u) :
    ∃ i : ℕ, (w - 1) * u ≤ i ∧ i < w * u ∧ ∃ Sm : Finset ℕ,
      (∀ n ∈ Sm, 2 ^ i < n ∧ n < 2 ^ (i + 1) ∧
        ∃ S : Finset ℕ, S ⊆ Pw w ∧ S.card = u ∧ n = ∏ p ∈ S, p) ∧
      ((Pw w).card).choose u ≤ u * Sm.card := by
  classical
  have hfacts : ∀ S ∈ Finset.powersetCard u (Pw w),
      2 ^ ((w - 1) * u) ≤ ∏ p ∈ S, p ∧ ∏ p ∈ S, p < 2 ^ (w * u) ∧ Odd (∏ p ∈ S, p) ∧
        (∏ p ∈ S, p).primeFactors = S := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    exact wn_prod_facts w u hw hu S hS.1 hS.2
  have hmaps : ∀ S ∈ Finset.powersetCard u (Pw w),
      Nat.log 2 (∏ p ∈ S, p) ∈ Finset.Ico ((w - 1) * u) (w * u) := by
    intro S hS
    obtain ⟨h1, h2, h3, h4⟩ := hfacts S hS
    rw [Finset.mem_Ico]
    refine ⟨Nat.le_log_of_pow_le (by norm_num) h1, Nat.log_lt_of_lt_pow ?_ h2⟩
    exact Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (Nat.pow_pos (by norm_num)) h1)
  have hcardIco : (Finset.Ico ((w - 1) * u) (w * u)).card = u := by
    rw [Nat.card_Ico]
    obtain ⟨w', rfl⟩ := Nat.exists_eq_add_of_le hw
    have h5 : (2 + w') * u = (2 + w' - 1) * u + u := by
      have h6 : 2 + w' - 1 = 1 + w' := by omega
      rw [h6]
      ring
    omega
  have hneIco : (Finset.Ico ((w - 1) * u) (w * u)).Nonempty := by
    rw [← Finset.card_pos, hcardIco]
    omega
  have hpig : (Finset.Ico ((w - 1) * u) (w * u)).card •
      ((((Pw w).card.choose u : ℕ) : ℚ) / (u : ℚ)) ≤
        ((Finset.powersetCard u (Pw w)).card : ℚ) := by
    rw [hcardIco, Finset.card_powersetCard, nsmul_eq_mul]
    have hu0 : (u : ℚ) ≠ 0 := by
      have : (0 : ℚ) < (u : ℚ) := by exact_mod_cast hu
      exact ne_of_gt this
    rw [mul_div_cancel₀ _ hu0]
  obtain ⟨i, hi, hfib⟩ :=
    Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps hneIco hpig
  rw [Finset.mem_Ico] at hi
  refine ⟨i, hi.1, hi.2, ?_⟩
  refine ⟨((Finset.powersetCard u (Pw w)).filter
    (fun S => Nat.log 2 (∏ p ∈ S, p) = i)).image (fun S => ∏ p ∈ S, p), ?_, ?_⟩
  · intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨S, hS, rfl⟩ := hn
    rw [Finset.mem_filter] at hS
    obtain ⟨hSU, hlog⟩ := hS
    obtain ⟨h1, h2, h3, h4⟩ := hfacts S hSU
    have hpos : (∏ p ∈ S, p) ≠ 0 :=
      Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (Nat.pow_pos (by norm_num)) h1)
    have hi1 : 1 ≤ i := by
      have h7 : 1 * 1 ≤ (w - 1) * u := Nat.mul_le_mul (by omega) hu
      omega
    have hle : 2 ^ i ≤ ∏ p ∈ S, p := by
      rw [← hlog]
      exact Nat.pow_log_le_self 2 hpos
    have hlt : ∏ p ∈ S, p < 2 ^ (i + 1) := by
      rw [← hlog]
      exact Nat.lt_pow_succ_log_self (by norm_num) _
    have hne : 2 ^ i ≠ ∏ p ∈ S, p := by
      intro heq
      have hev : Even (∏ p ∈ S, p) := by
        rw [← heq]
        exact Nat.even_pow.mpr ⟨even_two, by omega⟩
      exact (Nat.not_even_iff_odd.mpr h3) hev
    rw [Finset.mem_powersetCard] at hSU
    exact ⟨lt_of_le_of_ne hle hne, hlt, S, hSU.1, hSU.2, rfl⟩
  · have hinj : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p)
        (((Finset.powersetCard u (Pw w)).filter
          (fun S => Nat.log 2 (∏ p ∈ S, p) = i) : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
      intro S hS T hT hST
      have hS' := (Finset.mem_filter.mp (Finset.mem_coe.mp hS)).1
      have hT' := (Finset.mem_filter.mp (Finset.mem_coe.mp hT)).1
      have hs := (hfacts S hS').2.2.2
      have ht := (hfacts T hT').2.2.2
      simp only at hST
      rw [← hs, ← ht, hST]
    rw [Finset.card_image_of_injOn hinj]
    have hu0 : (0 : ℚ) < (u : ℚ) := by exact_mod_cast hu
    rw [div_le_iff₀ hu0] at hfib
    have hfib' : (((Pw w).card.choose u : ℕ) : ℚ) ≤
        ((u * ((Finset.powersetCard u (Pw w)).filter
          (fun S => Nat.log 2 (∏ p ∈ S, p) = i)).card : ℕ) : ℚ) := by
      push_cast
      rw [mul_comm]
      exact hfib
    exact_mod_cast hfib'

/-! ### Region PRIMES -/

theorem mem_Pw (w p : ℕ) : p ∈ Pw w ↔ 2 ^ (w - 1) < p ∧ p ≤ 2 ^ w ∧ p.Prime := by
  unfold Pw
  simp [Finset.mem_filter, Finset.mem_Ioc, and_assoc]

theorem Pw_odd (w p : ℕ) (hw : 2 ≤ w) (hp : p ∈ Pw w) : Odd p := by
  rw [mem_Pw] at hp
  obtain ⟨h1, -, h3⟩ := hp
  refine h3.odd_of_ne_two ?_
  have h2 : 2 ^ 1 ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem Pw_card_le (w : ℕ) : (Pw w).card ≤ 2 ^ w := by
  unfold Pw
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Nat.card_Ioc]
  exact Nat.sub_le _ _

theorem pr_card (a b : ℕ) (h : a ≤ b) :
    ((Finset.Ioc a b).filter Nat.Prime).card + Nat.primeCounting a = Nat.primeCounting b := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_eq_filter_Ioc_zero, Nat.primesLE_eq_filter_Ioc_zero,
    ← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) h, Finset.filter_union,
    Finset.card_union_of_disjoint, add_comm]
  exact Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le le_rfl)

theorem pr_tendsto : Filter.Tendsto
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) Filter.atTop (nhds 1) := by
  have h := Nat.isEquivalent_primeCounting
  rw [Asymptotics.isEquivalent_iff_tendsto_one] at h
  · exact h
  · filter_upwards [Filter.eventually_gt_atTop 1] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne'

theorem pr_ev : ∀ᶠ x : ℝ in Filter.atTop,
    (19 / 20 : ℝ) < (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) ∧
      (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) < 21 / 20 :=
  pr_tendsto.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))

/-- Primes in `(y/2, y]`, from the prime number theorem. -/
theorem pr_large_primes : ∃ y₁ : ℕ, ∀ y : ℕ, y₁ ≤ y →
    (y : ℝ) / (3 * Real.log y) ≤ (((Finset.Ioc (y / 2) y).filter Nat.Prime).card : ℝ) := by
  have h1 := tendsto_natCast_atTop_atTop.eventually pr_ev
  have h2 := (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually
    pr_ev
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (h1.and (h2.and (Filter.eventually_ge_atTop (2 ^ 20 : ℕ))))
  refine ⟨N, fun y hy => ?_⟩
  obtain ⟨⟨hA, -⟩, ⟨-, hB⟩, hy20⟩ := hN y hy
  simp only [Nat.floor_natCast] at hA hB
  have hfl : ⌊(y : ℝ) / 2⌋₊ = y / 2 := by
    rw [Nat.floor_div_ofNat, Nat.floor_natCast]
  rw [hfl] at hB
  have hcard := pr_card (y / 2) y (Nat.div_le_self y 2)
  have hcardR : (((Finset.Ioc (y / 2) y).filter Nat.Prime).card : ℝ) =
      (Nat.primeCounting y : ℝ) - (Nat.primeCounting (y / 2) : ℝ) := by
    rw [← hcard]; push_cast; ring
  rw [hcardR]
  have hyR : (2 : ℝ) ^ 20 ≤ (y : ℝ) := by exact_mod_cast hy20
  have hy1 : (1 : ℝ) < y := by linarith
  have hy0 : (0 : ℝ) < y := by linarith
  set L := Real.log y with hLdef
  have hL : 0 < L := Real.log_pos hy1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLge : 20 * Real.log 2 ≤ L := by
    have h := Real.log_le_log (by positivity) hyR
    rw [Real.log_pow] at h
    exact_mod_cast h
  have hL2 : Real.log ((y : ℝ) / 2) = L - Real.log 2 := Real.log_div hy0.ne' (by norm_num)
  rw [hL2] at hB
  have hL2ge : (19 / 20) * L ≤ L - Real.log 2 := by linarith
  have hL2pos : 0 < L - Real.log 2 := by linarith
  set a := (Nat.primeCounting y : ℝ)
  set b := (Nat.primeCounting (y / 2) : ℝ)
  set u := (y : ℝ) / L with hu
  have hupos : 0 < u := div_pos hy0 hL
  have hA' : (19 / 20) * u < a := (lt_div_iff₀ hupos).mp hA
  have hB' : b < (21 / 20) * ((y : ℝ) / 2 / (L - Real.log 2)) :=
    (div_lt_iff₀ (div_pos (by linarith) hL2pos)).mp hB
  have hle : (y : ℝ) / 2 / (L - Real.log 2) ≤ (y : ℝ) / 2 / ((19 / 20) * L) :=
    div_le_div_of_nonneg_left (by linarith) (by positivity) hL2ge
  have heq : (y : ℝ) / 2 / ((19 / 20) * L) = u * (10 / 19) := by
    rw [hu]; field_simp; ring
  have heq2 : (y : ℝ) / (3 * L) = u / 3 := by
    rw [hu]; field_simp
  rw [heq2]
  nlinarith

/-- PLAN D: the prime number theorem in dyadic windows. -/
theorem primes_window : ∃ w1 : ℕ, ∀ w : ℕ, w1 ≤ w → 2 ^ w ≤ 3 * w * (Pw w).card := by
  obtain ⟨y1, hy1⟩ := pr_large_primes
  refine ⟨max y1 1, fun w hw => ?_⟩
  have hw1 : 1 ≤ w := le_trans (le_max_right _ _) hw
  have hy : y1 ≤ 2 ^ w := le_trans (le_trans (le_max_left _ _) hw) (Nat.lt_two_pow_self).le
  have h := hy1 (2 ^ w) hy
  have hdiv : 2 ^ w / 2 = 2 ^ (w - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
    rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    simp
  rw [hdiv] at h
  have hPw : ((Finset.Ioc (2 ^ (w - 1)) (2 ^ w)).filter Nat.Prime) = Pw w := rfl
  rw [hPw] at h
  have hlog : Real.log (((2 ^ w : ℕ) : ℝ)) = (w : ℝ) * Real.log 2 := by
    push_cast
    rw [Real.log_pow]
  rw [hlog] at h
  have hl2 : Real.log 2 ≤ 1 := by
    have h9 := Real.log_two_lt_d9
    linarith
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw1
  have h2 : ((2 ^ w : ℕ) : ℝ) / (3 * (w : ℝ)) ≤ ((Pw w).card : ℝ) := by
    refine le_trans ?_ h
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  rw [div_le_iff₀ (by positivity)] at h2
  have h3 : ((2 ^ w : ℕ) : ℝ) ≤ ((3 * w * (Pw w).card : ℕ) : ℝ) := by
    push_cast
    push_cast at h2
    linarith
  exact_mod_cast h3

/-- Positivity of the constant `cb (1/2)` of both desk statements. -/
theorem cb_pos :
    (0 : ℝ) < 1 / (8 * (3 * (2400 / (1 / 2 : ℝ))) ^ 2 * Real.log (6 * (2400 / (1 / 2 : ℝ)))) := by
  have h := Real.log_pos (show (1 : ℝ) < 6 * (2400 / (1 / 2 : ℝ)) by norm_num)
  positivity

theorem log_two_pow_ge (j : ℕ) : (j : ℝ) / 2 ≤ Real.log (((2 ^ j : ℕ) : ℝ)) := by
  push_cast
  rw [Real.log_pow]
  have h9 := Real.log_two_gt_d9
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

/-- The only real-analytic input of PARAM: `u^(4r) ≤ (log 2^j)^(4r)` once `2u ≤ j`. -/
theorem log_rpow_ge (r u j : ℕ) (h : 2 * u ≤ j) :
    ((u ^ (4 * r) : ℕ) : ℝ) ≤ Real.log (((2 ^ j : ℕ) : ℝ)) ^ (4 * (r : ℝ)) := by
  have h1 := log_two_pow_ge j
  have h2 : (2 : ℝ) * (u : ℝ) ≤ (j : ℝ) := by exact_mod_cast h
  have hle : (u : ℝ) ≤ Real.log (((2 ^ j : ℕ) : ℝ)) := by linarith
  have he : ((u ^ (4 * r) : ℕ) : ℝ) = (u : ℝ) ^ (4 * (r : ℝ)) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  rw [he]
  exact Real.rpow_le_rpow (Nat.cast_nonneg u) hle (by positivity)

/-- The radical hypothesis of the desk statements for `N = 2^j`, `As = 1`. -/
theorem rad_two_pow (j : ℕ) (hj : 3 ≤ j) :
    ((((2 ^ j : ℕ).primeFactors.prod id : ℕ)) : ℝ) ≤ Real.log (((2 ^ j : ℕ) : ℝ)) ^ (1 : ℝ) := by
  rw [Nat.primeFactors_prime_pow (by omega) Nat.prime_two, Finset.prod_singleton, Real.rpow_one]
  simp only [id]
  push_cast
  rw [Real.log_pow]
  have h9 := Real.log_two_gt_d9
  have hj3 : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  nlinarith

theorem sqrt_two_pow_le (j i : ℕ) (h : j ≤ 2 * i) :
    (((2 ^ j : ℕ) : ℝ)) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ i := by
  have hR : (j : ℝ) ≤ 2 * (i : ℝ) := by exact_mod_cast h
  push_cast
  rw [← Real.rpow_natCast 2 j, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast 2 i]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem pr_div_le (c : ℝ) (r i : ℕ) (h : 1 ≤ (r : ℝ) * c) :
    (((i / r : ℕ)) : ℝ) ≤ (i : ℝ) * c := by
  have hr : (0 : ℝ) < (r : ℝ) := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0
      norm_num at h
    · exact_mod_cast h0
  have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  refine le_trans Nat.cast_div_le ?_
  rw [div_le_iff₀ hr]
  nlinarith

theorem card_le_rpow (c : ℝ) (r i : ℕ) (h : 1 ≤ (r : ℝ) * c) :
    (((2 ^ (i / r) : ℕ)) : ℝ) ≤ ((2 : ℝ) ^ i) ^ c := by
  have hd := pr_div_le c r i h
  push_cast
  rw [← Real.rpow_natCast 2 (i / r), ← Real.rpow_natCast 2 i, ← Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hd

theorem rpow_one_sub_le (c : ℝ) (r i : ℕ) (h : 1 ≤ (r : ℝ) * c) :
    ((2 : ℝ) ^ i) ^ (1 - c) ≤ (2 : ℝ) ^ (i - i / r) := by
  have hd := pr_div_le c r i h
  rw [← Real.rpow_natCast 2 (i - i / r), ← Real.rpow_natCast 2 i, ← Real.rpow_mul (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  rw [Nat.cast_sub (Nat.div_le_self i r)]
  linarith

/-! ### Region PARAM -/

theorem pm_four_mul_le (b : ℕ) (hb : 6 ≤ b) : 4 * b + 14 ≤ 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

theorem pm_forty_le (u : ℕ) (hu : 9 ≤ u) : 40 * u ≤ 2 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

/-- PLAN E, packaged: all the arithmetic of the parameters `w`, `u`, `κ` (with `j = w * u + 1`). -/
theorem param_nat (r : ℕ) (hr : 1 ≤ r) (N0 : ℕ) :
    ∃ w u κ : ℕ, 2 ≤ w ∧ 1 ≤ u ∧ 1 ≤ (w - 2) * u ∧ N0 ≤ 2 ^ (w * u + 1) ∧
      ((((2 ^ (w * u + 1) : ℕ).primeFactors.prod id : ℕ)) : ℝ) ≤
        Real.log (((2 ^ (w * u + 1) : ℕ) : ℝ)) ^ (1 : ℝ) ∧
      1 ≤ κ ∧ (κ : ℝ) ≤ Real.log (((2 ^ (w * u + 1) : ℕ) : ℝ)) ^ (4 * (r : ℝ)) ∧
      2 ^ (w * u) * (2 * (200 * u) + 1) ^ (2 * (Pw w).card) <
        Nat.totient ((2 ^ (w * u + 1)) ^ κ) ∧
      ∀ i : ℕ, i < w * u → 40 * u * 2 ^ (i - i / r) ≤ ((Pw w).card).choose u := by
  obtain ⟨w1, hw1⟩ := primes_window
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = N0 + w1 + r + 6 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = b + r + 4 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℕ, v = 2 ^ b := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = 2 ^ (v - d) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = r * v := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (Pw w).card := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = Nat.log 2 (401 * u) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = 2 ^ ((r - 1) * v + 1) := ⟨_, rfl⟩
  -- (a)
  have hvb : 4 * b + 14 ≤ v := by rw [hv]; exact pm_four_mul_le b (by omega)
  have hvd : 2 * d + 6 ≤ v := by omega
  -- (b)
  have hr2 : r < 2 ^ r := Nat.lt_two_pow_self
  have h2d : 2 ^ d = v * 2 ^ r * 16 := by rw [hd, pow_add, pow_add, ← hv]; norm_num
  have h9 : 9 * r * v ≤ 2 ^ d := by
    rw [h2d]
    have h1 : r * v ≤ 2 ^ r * v := Nat.mul_le_mul_right v hr2.le
    nlinarith [h1]
  have hpowv : 2 ^ d * u = 2 ^ v := by
    rw [hu, ← pow_add]; congr 1; omega
  have h9u : 9 * r * v * u ≤ 2 ^ v := by
    rw [← hpowv]; exact Nat.mul_le_mul_right u h9
  -- (c)
  have hu16 : 16 ≤ u := by
    rw [hu]
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (v - d) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have husq : 64 * 2 ^ v ≤ u ^ 2 := by
    rw [hu, ← pow_mul]
    calc 64 * 2 ^ v = 2 ^ (v + 6) := by rw [pow_add]; ring
      _ ≤ 2 ^ ((v - d) * 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  -- (d)
  have hwv : v ≤ w := by rw [hw]; exact Nat.le_mul_of_pos_left v (by omega)
  have hw2 : 2 ≤ w := by omega
  have hu1 : 1 ≤ u := by omega
  have hwu : w ≤ w * u := Nat.le_mul_of_pos_right w (by omega)
  have h2u : 2 * u ≤ w * u := Nat.mul_le_mul_right u hw2
  have hN0 : N0 ≤ 2 ^ (w * u + 1) := by
    have h1 : w * u + 1 < 2 ^ (w * u + 1) := Nat.lt_two_pow_self
    omega
  -- (f)
  have hL1 : L + 1 ≤ 401 * u := by
    rw [hL]; exact Nat.log_lt_self 2 (by omega)
  have hm2 : m ≤ 2 ^ w := by rw [hm]; exact Pw_card_le w
  have hA1 : 64 * 2 ^ w ≤ (u ^ 2) ^ r := by
    calc 64 * 2 ^ w ≤ 64 ^ r * (2 ^ v) ^ r := by
          rw [hw, mul_comm r v, pow_mul]
          exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 64)
      _ = (64 * 2 ^ v) ^ r := by rw [mul_pow]
      _ ≤ (u ^ 2) ^ r := Nat.pow_le_pow_left husq r
  have hA2 : 16 * u ≤ (u ^ 2) ^ r := by
    calc 16 * u ≤ u * u := Nat.mul_le_mul_right u hu16
      _ = u ^ 2 := by ring
      _ ≤ (u ^ 2) ^ r := Nat.le_self_pow (by omega) _
  have hu4 : u ^ (4 * r) = (u ^ 2) ^ r * (u ^ 2) ^ r := by
    rw [← pow_add, ← pow_mul]; congr 1; omega
  have hκ : 2 + 2 * m * (L + 1) ≤ u ^ (4 * r) := by
    rw [hu4]
    have h1 : 2 * m * (L + 1) ≤ 2 * 2 ^ w * (401 * u) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm2) hL1
    have h2 : 64 * 2 ^ w * (16 * u) ≤ (u ^ 2) ^ r * (u ^ 2) ^ r := Nat.mul_le_mul hA1 hA2
    have h3 : 1 ≤ 2 ^ w * u := Nat.mul_pos (by positivity) (by omega)
    have h4 : 2 * 2 ^ w * (401 * u) = 802 * (2 ^ w * u) := by ring
    have h5 : 64 * 2 ^ w * (16 * u) = 1024 * (2 ^ w * u) := by ring
    omega
  -- (g)
  have hK : 2 * (200 * u) + 1 ≤ 2 ^ (L + 1) := by
    have h1 : 401 * u < 2 ^ (L + 1) := by
      rw [hL]; exact Nat.lt_pow_succ_log_self (by norm_num) _
    omega
  have htot : 2 ^ (w * u) * (2 * (200 * u) + 1) ^ (2 * m) <
      2 ^ ((w * u + 1) * (2 + 2 * m * (L + 1)) - 1) := by
    calc 2 ^ (w * u) * (2 * (200 * u) + 1) ^ (2 * m)
        ≤ 2 ^ (w * u) * (2 ^ (L + 1)) ^ (2 * m) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK _)
      _ = 2 ^ (w * u + (L + 1) * (2 * m)) := by rw [← pow_mul, ← pow_add]
      _ < 2 ^ ((w * u + 1) * (2 + 2 * m * (L + 1)) - 1) := by
          apply Nat.pow_lt_pow_right (by norm_num)
          have h1 : (w * u + 1) * (2 + 2 * m * (L + 1)) =
              2 * (w * u) + (w * u) * (2 * m * (L + 1)) + 2 * m * (L + 1) + 2 := by ring
          have h2 : (L + 1) * (2 * m) = 2 * m * (L + 1) := by ring
          rw [h1, h2]
          omega
  -- (h)
  have hrv : (r - 1) * v + v = r * v := by
    rw [← add_one_mul, Nat.sub_add_cancel hr]
  have hE2 : 2 ≤ E := by
    rw [hE]; exact Nat.le_self_pow (by omega) 2
  have hvE : 2 ^ v * E = 2 * 2 ^ w := by
    rw [hE, hw, ← pow_add, ← hrv, ← pow_succ']; congr 1; omega
  have hpw : 2 ^ w ≤ 3 * w * m := by rw [hm]; exact hw1 w (by omega)
  have h3uE : 3 * (u * E) ≤ 2 * m := by
    have h1 : 9 * r * v * u * E ≤ 2 ^ v * E := Nat.mul_le_mul_right E h9u
    have h2 : 3 * r * v * (3 * (u * E)) ≤ 3 * r * v * (2 * m) := by
      calc 3 * r * v * (3 * (u * E)) = 9 * r * v * u * E := by ring
        _ ≤ 2 ^ v * E := h1
        _ = 2 * 2 ^ w := hvE
        _ ≤ 2 * (3 * w * m) := Nat.mul_le_mul_left 2 hpw
        _ = 3 * r * v * (2 * m) := by rw [hw]; ring
    exact Nat.le_of_mul_le_mul_left h2 (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  have huE : u * 2 ≤ u * E := Nat.mul_le_mul_left u hE2
  have hch : E ^ u ≤ m.choose u := choose_lower m u E hu1 (by omega)
  have hEu : E ^ u = 2 ^ ((r - 1) * (v * u)) * 2 ^ u := by
    rw [hE, ← pow_mul, ← pow_add]; congr 1; ring
  have h40 : 40 * u ≤ 2 ^ u := pm_forty_le u (by omega)
  subst hm
  refine ⟨w, u, 2 + 2 * (Pw w).card * (L + 1), hw2, hu1, Nat.mul_pos (by omega) (by omega), hN0,
    rad_two_pow (w * u + 1) (by omega), by omega,
    (Nat.cast_le.mpr hκ).trans (log_rpow_ge r u (w * u + 1) (by omega)), ?_, ?_⟩
  · rw [totient_two_pow (w * u + 1) _ (by omega) (by omega)]
    exact htot
  · intro i hi
    have hi2 : i < r * (v * u) := by rw [← mul_assoc, ← hw]; exact hi
    have h1 : i - i / r ≤ (r - 1) * (v * u) := sub_div_le r (v * u) i hr hi2
    have h2 : 2 ^ (i - i / r) ≤ 2 ^ ((r - 1) * (v * u)) :=
      Nat.pow_le_pow_right (by norm_num) h1
    calc 40 * u * 2 ^ (i - i / r) ≤ 2 ^ u * 2 ^ ((r - 1) * (v * u)) := Nat.mul_le_mul h40 h2
      _ = E ^ u := by rw [hEu, mul_comm]
      _ ≤ ((Pw w).card).choose u := hch

/-! ### Region BOX -/

theorem bx_card_char (q : ℕ) [NeZero q] :
    Fintype.card (DirichletCharacter ℂ q) = q.totient := by
  simpa only [Nat.card_eq_fintype_card] using
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q

theorem bx_floor_close (K : ℕ) (hK : 1 ≤ K) (x y : ℝ) (hx : 0 ≤ (K : ℝ) * (x + 1))
    (hy : 0 ≤ (K : ℝ) * (y + 1))
    (h : Nat.floor ((K : ℝ) * (x + 1)) = Nat.floor ((K : ℝ) * (y + 1))) :
    |x - y| ≤ 1 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 := Nat.floor_le hx
  have h2 := Nat.lt_floor_add_one ((K : ℝ) * (x + 1))
  have h3 := Nat.floor_le hy
  have h4 := Nat.lt_floor_add_one ((K : ℝ) * (y + 1))
  rw [h] at h1 h2
  rw [abs_le]
  constructor
  · have e : -(1 / (K : ℝ)) = (-1) / K := by ring
    rw [e, div_le_iff₀ hKpos]
    linarith
  · rw [le_div_iff₀ hKpos]
    linarith

theorem bx_bin_bound (K : ℕ) (x : ℝ) (hx : |x| ≤ 1) :
    0 ≤ (K : ℝ) * (x + 1) ∧ Nat.floor ((K : ℝ) * (x + 1)) < 2 * K + 1 := by
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  have h0 : 0 ≤ (K : ℝ) * (x + 1) := mul_nonneg hK0 (by linarith)
  refine ⟨h0, ?_⟩
  rw [Nat.floor_lt h0]
  push_cast
  nlinarith

/-- Pigeonhole (PLAN A): if there are more than `(t-1) * (2K+1)^(2|P|)` characters mod `q`, then some `t`
of them pairwise agree up to `2/K` at every `p ∈ P`. -/
theorem box (q : ℕ) [NeZero q] (P : Finset ℕ) (K t : ℕ) (hK : 1 ≤ K) (ht : 1 ≤ t)
    (h : (t - 1) * (2 * K + 1) ^ (2 * P.card) < q.totient) :
    ∃ T : Finset (DirichletCharacter ℂ q), T.card = t ∧
      ∀ chi1 ∈ T, ∀ chi2 ∈ T, ∀ p ∈ P,
        ‖chi1 ((p : ℕ) : ZMod q) - chi2 ((p : ℕ) : ZMod q)‖ ≤ 2 / (K : ℝ) := by
  classical
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := bx_card_char q
  let f : DirichletCharacter ℂ q → ({p // p ∈ P} → ℕ × ℕ) := fun chi p =>
    (Nat.floor ((K : ℝ) * ((chi ((p.1 : ℕ) : ZMod q)).re + 1)),
     Nat.floor ((K : ℝ) * ((chi ((p.1 : ℕ) : ZMod q)).im + 1)))
  let B : Finset ({p // p ∈ P} → ℕ × ℕ) :=
    Fintype.piFinset (fun _ => Finset.range (2 * K + 1) ×ˢ Finset.range (2 * K + 1))
  have hB : B.card = (2 * K + 1) ^ (2 * P.card) := by
    simp only [B, Fintype.card_piFinset, Finset.prod_const, Finset.card_product, Finset.card_range,
      Finset.card_univ, Fintype.card_coe]
    rw [← pow_two, ← pow_mul]
  have hre : ∀ (chi : DirichletCharacter ℂ q) (x : ZMod q), |(chi x).re| ≤ 1 := fun chi x =>
    (Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one chi x)
  have him : ∀ (chi : DirichletCharacter ℂ q) (x : ZMod q), |(chi x).im| ≤ 1 := fun chi x =>
    (Complex.abs_im_le_norm _).trans (DirichletCharacter.norm_le_one chi x)
  have hmaps : ∀ chi ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)), f chi ∈ B := by
    intro chi _
    simp only [B, f, Fintype.mem_piFinset, Finset.mem_product, Finset.mem_range]
    intro p
    exact ⟨(bx_bin_bound K _ (hre chi _)).2, (bx_bin_bound K _ (him chi _)).2⟩
  have hlt : B.card * (t - 1) < (Finset.univ : Finset (DirichletCharacter ℂ q)).card := by
    rw [Finset.card_univ, hcard, hB, mul_comm]
    exact h
  obtain ⟨y, hy, hfib⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hlt
  have htle : t ≤ ((Finset.univ : Finset (DirichletCharacter ℂ q)).filter
      (fun x => f x = y)).card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq htle
  refine ⟨T, hTcard, ?_⟩
  intro chi1 h1 chi2 h2 p hp
  have e1 : f chi1 = y := (Finset.mem_filter.mp (hTsub h1)).2
  have e2 : f chi2 = y := (Finset.mem_filter.mp (hTsub h2)).2
  have e : f chi1 ⟨p, hp⟩ = f chi2 ⟨p, hp⟩ := by rw [e1, e2]
  have ere := congrArg Prod.fst e
  have eim := congrArg Prod.snd e
  simp only [f] at ere eim
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have c1 := bx_floor_close K hK _ _ (bx_bin_bound K _ (hre chi1 _)).1
    (bx_bin_bound K _ (hre chi2 _)).1 ere
  have c2 := bx_floor_close K hK _ _ (bx_bin_bound K _ (him chi1 _)).1
    (bx_bin_bound K _ (him chi2 _)).1 eim
  have c3 := Complex.norm_le_abs_re_add_abs_im
    (chi1 ((p : ℕ) : ZMod q) - chi2 ((p : ℕ) : ZMod q))
  rw [Complex.sub_re, Complex.sub_im] at c3
  have e2K : 2 / (K : ℝ) = 1 / (K : ℝ) + 1 / (K : ℝ) := by ring
  rw [e2K]
  linarith

/-- Everything the two main theorems need: modulus `(2^j)^κ`, scale `2^i`, a set `Sm` of integers in
`(2^i, 2^(i+1))`, and for every `t ≤ 2^i` a family of `t` characters pairwise correlated on `Sm`. -/
theorem setup (r : ℕ) (hr : 1 ≤ r) (N0 : ℕ) :
    ∃ j κ i : ℕ, ∃ Sm : Finset ℕ,
      N0 ≤ 2 ^ j ∧
      ((((2 ^ j : ℕ).primeFactors.prod id : ℕ)) : ℝ) ≤ Real.log (((2 ^ j : ℕ) : ℝ)) ^ (1 : ℝ) ∧
      1 ≤ κ ∧ (κ : ℝ) ≤ Real.log (((2 ^ j : ℕ) : ℝ)) ^ (4 * (r : ℝ)) ∧
      1 ≤ i ∧ i < j ∧ j ≤ 2 * i ∧
      (∀ n ∈ Sm, 2 ^ i < n ∧ n < 2 ^ (i + 1)) ∧
      40 * 2 ^ (i - i / r) ≤ Sm.card ∧
      ∀ t : ℕ, 1 ≤ t → t ≤ 2 ^ i →
        ∃ T : Finset (DirichletCharacter ℂ ((2 ^ j) ^ κ)), T.card = t ∧
          ∀ chi1 ∈ T, ∀ chi2 ∈ T, ∀ n ∈ Sm,
            (99 / 100 : ℝ) ≤ (chi1 ((n : ℕ) : ZMod ((2 ^ j) ^ κ)) *
              (starRingEnd ℂ) (chi2 ((n : ℕ) : ZMod ((2 ^ j) ^ κ)))).re := by
  obtain ⟨w, u, κ, hw, hu, hwu, hN0, hrad, hκ1, hκ, hbox, hch⟩ := param_nat r hr N0
  obtain ⟨i, hi1, hi2, Sm, hSm, hchoose⟩ := window w u hw hu
  obtain ⟨w', rfl⟩ : ∃ w' : ℕ, w = w' + 2 := ⟨w - 2, by omega⟩
  have hw2 : w' + 2 - 2 = w' := by omega
  have hw1 : w' + 2 - 1 = w' + 1 := by omega
  rw [hw2] at hwu
  rw [hw1] at hi1
  have ea : (w' + 1) * u = w' * u + u := by ring
  have eb : (w' + 2) * u = w' * u + 2 * u := by ring
  refine ⟨(w' + 2) * u + 1, κ, i, Sm, hN0, hrad, hκ1, hκ, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · intro n hn
    exact ⟨(hSm n hn).1, (hSm n hn).2.1⟩
  · have h1 := hch i hi2
    have h2 : u * (40 * 2 ^ (i - i / r)) ≤ u * Sm.card := by
      calc u * (40 * 2 ^ (i - i / r)) = 40 * u * 2 ^ (i - i / r) := by ring
        _ ≤ ((Pw (w' + 2)).card).choose u := h1
        _ ≤ u * Sm.card := hchoose
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  · intro t ht1 ht2
    have hNZ : NeZero ((2 ^ ((w' + 2) * u + 1)) ^ κ) :=
      ⟨pow_ne_zero _ (pow_ne_zero _ two_ne_zero)⟩
    have hlt : (t - 1) * (2 * (200 * u) + 1) ^ (2 * (Pw (w' + 2)).card) <
        Nat.totient ((2 ^ ((w' + 2) * u + 1)) ^ κ) := by
      refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) hbox
      have h3 : (2 : ℕ) ^ i ≤ 2 ^ ((w' + 2) * u) := Nat.pow_le_pow_right (by norm_num) hi2.le
      omega
    obtain ⟨T, hTcard, hT⟩ := box ((2 ^ ((w' + 2) * u + 1)) ^ κ) (Pw (w' + 2)) (200 * u) t
      (by omega) ht1 hlt
    refine ⟨T, hTcard, ?_⟩
    intro chi1 h1 chi2 h2 n hn
    obtain ⟨_, _, S, hS, hScard, rfl⟩ := hSm n hn
    have hunit : ∀ p ∈ S, IsUnit ((p : ℕ) : ZMod ((2 ^ ((w' + 2) * u + 1)) ^ κ)) := fun p hp =>
      odd_unit ((w' + 2) * u + 1) κ p (Pw_odd (w' + 2) p hw (hS hp))
    have hclose : ∀ p ∈ S, ‖chi1 ((p : ℕ) : ZMod ((2 ^ ((w' + 2) * u + 1)) ^ κ)) -
        chi2 ((p : ℕ) : ZMod ((2 ^ ((w' + 2) * u + 1)) ^ κ))‖ ≤ 2 / ((200 * u : ℕ) : ℝ) :=
      fun p hp => hT chi1 h1 chi2 h2 p (hS hp)
    have hmain := prod_re ((2 ^ ((w' + 2) * u + 1)) ^ κ) chi1 chi2 S _ hunit hclose
    have hupos : (0 : ℝ) < u := by exact_mod_cast hu
    have e99 : 1 - (S.card : ℝ) * (2 / ((200 * u : ℕ) : ℝ)) = 99 / 100 := by
      rw [hScard]
      push_cast
      field_simp
      norm_num
    rw [e99] at hmain
    exact hmain

/-! ### Region LSF -/

/-- Left side: the coefficient sequence has square mass at most `|Sm|`. -/
theorem lsf_aux_left (q : ℕ) (chi0 : DirichletCharacter ℂ q) (Sm : Finset ℕ) (a b : ℕ)
    (hS : Sm ⊆ Finset.Icc a b) :
    ∑ n ∈ Finset.Icc a b,
      ‖(if n ∈ Sm then (starRingEnd ℂ) (chi0 ((n : ℕ) : ZMod q)) else 0 : ℂ)‖ ^ 2 ≤
        (Sm.card : ℝ) := by
  rw [← Finset.sum_subset hS (fun n _ hn => by simp [hn])]
  calc ∑ n ∈ Sm, ‖(if n ∈ Sm then (starRingEnd ℂ) (chi0 ((n : ℕ) : ZMod q)) else 0 : ℂ)‖ ^ 2
      ≤ ∑ _n ∈ Sm, (1 : ℝ) := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        rw [ite_eq_left_of_eq_true _ _ (eq_true hn), RCLike.norm_conj]
        have h1 := DirichletCharacter.norm_le_one chi0 ((n : ℕ) : ZMod q)
        have h0 := norm_nonneg (chi0 ((n : ℕ) : ZMod q))
        nlinarith
    _ = (Sm.card : ℝ) := by simp

/-- Right side: every character of the correlated family has a large sum against the coefficients. -/
theorem lsf_aux_right (q : ℕ) (T : Finset (DirichletCharacter ℂ q)) (chi0 : DirichletCharacter ℂ q)
    (hchi0 : chi0 ∈ T) (Sm : Finset ℕ) (a b : ℕ) (hS : Sm ⊆ Finset.Icc a b)
    (hT : ∀ chi1 ∈ T, ∀ chi2 ∈ T, ∀ n ∈ Sm,
      (99 / 100 : ℝ) ≤ (chi1 ((n : ℕ) : ZMod q) * (starRingEnd ℂ) (chi2 ((n : ℕ) : ZMod q))).re) :
    (T.card : ℝ) * ((99 / 100 : ℝ) * (Sm.card : ℝ)) ^ 2 ≤
      ∑ ψ ∈ T, ‖∑ n ∈ Finset.Icc a b,
        (if n ∈ Sm then (starRingEnd ℂ) (chi0 ((n : ℕ) : ZMod q)) else 0 : ℂ) *
          (ψ ((n : ℕ) : ZMod q) : ℂ)‖ ^ 2 := by
  have key : ∀ ψ ∈ T, ((99 / 100 : ℝ) * (Sm.card : ℝ)) ^ 2 ≤
      ‖∑ n ∈ Finset.Icc a b,
        (if n ∈ Sm then (starRingEnd ℂ) (chi0 ((n : ℕ) : ZMod q)) else 0 : ℂ) *
          (ψ ((n : ℕ) : ZMod q) : ℂ)‖ ^ 2 := by
    intro ψ hψ
    have hsum : ∑ n ∈ Finset.Icc a b,
        (if n ∈ Sm then (starRingEnd ℂ) (chi0 ((n : ℕ) : ZMod q)) else 0 : ℂ) *
          (ψ ((n : ℕ) : ZMod q) : ℂ) =
        ∑ n ∈ Sm, ψ ((n : ℕ) : ZMod q) * (starRingEnd ℂ) (chi0 ((n : ℕ) : ZMod q)) := by
      rw [← Finset.sum_subset hS (fun n _ hn => by simp [hn])]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hn), mul_comm]
    rw [hsum]
    have hre : (99 / 100 : ℝ) * (Sm.card : ℝ) ≤
        (∑ n ∈ Sm, ψ ((n : ℕ) : ZMod q) * (starRingEnd ℂ) (chi0 ((n : ℕ) : ZMod q))).re := by
      rw [Complex.re_sum]
      calc (99 / 100 : ℝ) * (Sm.card : ℝ) = ∑ _n ∈ Sm, (99 / 100 : ℝ) := by
            simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun n hn => hT ψ hψ chi0 hchi0 n hn)
    have hnorm := Complex.re_le_norm
      (∑ n ∈ Sm, ψ ((n : ℕ) : ZMod q) * (starRingEnd ℂ) (chi0 ((n : ℕ) : ZMod q)))
    have h0 : (0 : ℝ) ≤ (99 / 100 : ℝ) * (Sm.card : ℝ) := by positivity
    exact pow_le_pow_left₀ h0 (hre.trans hnorm) 2
  calc (T.card : ℝ) * ((99 / 100 : ℝ) * (Sm.card : ℝ)) ^ 2
      = ∑ _ψ ∈ T, ((99 / 100 : ℝ) * (Sm.card : ℝ)) ^ 2 := by simp
    _ ≤ _ := Finset.sum_le_sum key

/-- The final real arithmetic. -/
theorem lsf_aux_arith (P t e s L R : ℝ) (hP : 0 < P) (ht : 0 < t) (he : 0 < e) (hte : t * e = P)
    (hs : 40 * e ≤ s) (hL : L ≤ s) (hR : t * ((99 / 100 : ℝ) * s) ^ 2 ≤ R) :
    4 * P * L < R := by
  have hs0 : 0 < s := by linarith
  have h1 : 40 * P ≤ t * s := by
    rw [← hte]
    nlinarith [mul_le_mul_of_nonneg_left hs ht.le]
  have h2 : 4 * P * L ≤ 4 * P * s := by
    exact mul_le_mul_of_nonneg_left hL (by positivity)
  have h3 : 4 * P * s < t * ((99 / 100 : ℝ) * s) ^ 2 := by
    have h4 : 0 < P * s := mul_pos hP hs0
    nlinarith [mul_le_mul_of_nonneg_right h1 hs0.le]
  linarith

/-- The counterexample family for LSF, for an arbitrary exponent `c > 0`. -/
theorem lsf_core (c : ℝ) (hc : 0 < c) :
    ∃ A0 : ℝ, 0 < A0 ∧ ∀ N0 : ℕ, ∃ N : ℕ, N0 ≤ N ∧
      ((N.primeFactors.prod id : ℕ) : ℝ) ≤ Real.log (N : ℝ) ^ (1 : ℝ) ∧
      ∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ Real.log (N : ℝ) ^ A0 ∧
      ∃ M₂ : ℝ, (N : ℝ) ^ (1 / 2 : ℝ) ≤ M₂ ∧ M₂ ≤ (N : ℝ) ∧
      ∃ T : Finset (DirichletCharacter ℂ (N ^ κ)), (T.card : ℝ) ≤ M₂ ^ c ∧
      ∃ (bn : ℕ → ℂ) (a b : ℕ), M₂ < (a : ℝ) ∧ a ≤ b ∧ (b : ℝ) ≤ 2 * M₂ ∧
        4 * M₂ * ∑ n ∈ Finset.Icc a b, ‖bn n‖ ^ 2 <
          ∑ ψ ∈ T, ‖∑ n ∈ Finset.Icc a b, bn n * (ψ ((n : ℕ) : ZMod (N ^ κ)) : ℂ)‖ ^ 2 := by
  have hr : 1 ≤ Nat.ceil (1 / c) := Nat.ceil_pos.mpr (by positivity)
  have hrc : 1 ≤ ((Nat.ceil (1 / c) : ℕ) : ℝ) * c := by
    have h := Nat.le_ceil (1 / c)
    rwa [div_le_iff₀ hc] at h
  generalize Nat.ceil (1 / c) = r at hr hrc
  refine ⟨4 * (r : ℝ), by positivity, fun N0 => ?_⟩
  obtain ⟨j, κ, i, Sm, hN0, hrad, hκ1, hκ, hi1, hij, hji, hSm, hcard, hfam⟩ := setup r hr N0
  obtain ⟨T, hTcard, hT⟩ := hfam (2 ^ (i / r)) Nat.one_le_two_pow
    (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self i r))
  have hTpos : 0 < T.card := by rw [hTcard]; positivity
  obtain ⟨chi0, hchi0⟩ := Finset.card_pos.mp hTpos
  have hS : Sm ⊆ Finset.Icc (2 ^ i + 1) (2 ^ (i + 1)) := by
    intro n hn
    obtain ⟨h1, h2⟩ := hSm n hn
    rw [Finset.mem_Icc]
    omega
  refine ⟨2 ^ j, hN0, hrad, κ, hκ1, hκ, (2 : ℝ) ^ i, sqrt_two_pow_le j i hji, ?_, T, ?_,
    fun n => if n ∈ Sm then (starRingEnd ℂ) (chi0 ((n : ℕ) : ZMod ((2 ^ j) ^ κ))) else 0,
    2 ^ i + 1, 2 ^ (i + 1), ?_, ?_, ?_, ?_⟩
  · have h : (2 : ℕ) ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hij.le
    exact_mod_cast h
  · rw [hTcard]
    exact card_le_rpow c r i hrc
  · push_cast
    linarith
  · have h : (1 : ℕ) ≤ 2 ^ i := Nat.one_le_two_pow
    rw [pow_succ]
    omega
  · push_cast
    rw [pow_succ]
    linarith
  · have hL := lsf_aux_left ((2 ^ j) ^ κ) chi0 Sm (2 ^ i + 1) (2 ^ (i + 1)) hS
    have hR := lsf_aux_right ((2 ^ j) ^ κ) T chi0 hchi0 Sm (2 ^ i + 1) (2 ^ (i + 1)) hS hT
    have hte : (2 : ℕ) ^ (i / r) * 2 ^ (i - i / r) = 2 ^ i := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.div_le_self i r)]
    have hteR : ((T.card : ℕ) : ℝ) * (2 : ℝ) ^ (i - i / r) = (2 : ℝ) ^ i := by
      rw [hTcard]
      exact_mod_cast hte
    have hsR : 40 * (2 : ℝ) ^ (i - i / r) ≤ (Sm.card : ℝ) := by
      exact_mod_cast hcard
    exact lsf_aux_arith ((2 : ℝ) ^ i) (T.card : ℝ) ((2 : ℝ) ^ (i - i / r)) (Sm.card : ℝ) _ _
      (by positivity) (by exact_mod_cast hTpos) (by positivity) hteR hsR hL hR

/-- The LSF desk statement is false.  (Proof complete given `lsf_core` and `cb_pos`; keep it verbatim.) -/
theorem not_lsf : ¬ (by
  classical
  exact
    let rad : ℕ → ℝ := fun N => ((N.primeFactors.prod id : ℕ) : ℝ)
    let cb : ℝ → ℝ := fun δ => 1 / (8 * (3 * (2400 / δ)) ^ 2 * Real.log (6 * (2400 / δ)))
    ∀ As : ℝ, 1 ≤ As → ∀ A₀ : ℝ, 0 < A₀ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → rad N ≤ (Real.log (N : ℝ)) ^ As →
        ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ (Real.log (N : ℝ)) ^ A₀ →
        ∀ M₂ : ℝ, (N : ℝ) ^ δ ≤ M₂ → M₂ ≤ (N : ℝ) →
        ∀ [NeZero (N ^ κ)] (T : Finset (DirichletCharacter ℂ (N ^ κ))),
          (T.card : ℝ) ≤ M₂ ^ (cb δ) →
        ∀ (bn : ℕ → ℂ), ∀ a b : ℕ, M₂ < (a : ℝ) → a ≤ b → (b : ℝ) ≤ 2 * M₂ →
        (∑ ψ ∈ T, ‖∑ n ∈ Finset.Icc a b, bn n * (ψ ((n : ℕ) : ZMod (N ^ κ)) : ℂ)‖ ^ 2) ≤
          4 * M₂ * ∑ n ∈ Finset.Icc a b, ‖bn n‖ ^ 2) := by
  intro h
  obtain ⟨A0, hA0, hcore⟩ := lsf_core _ cb_pos
  obtain ⟨N0, hN0, hN⟩ := h 1 le_rfl A0 hA0 (1 / 2) (by norm_num) le_rfl
  obtain ⟨N, hN0N, hrad, κ, hκ1, hκ, M₂, hM1, hM2, T, hT, bn, a, b, ha, hab, hb, hlt⟩ := hcore N0
  have hNZ : NeZero (N ^ κ) := ⟨pow_ne_zero _ (by omega)⟩
  exact absurd (hN N hN0N hrad κ hκ1 hκ M₂ hM1 hM2 T hT bn a b ha hab hb) (not_le.mpr hlt)

end KCR

theorem Conjectures.Cuts.Refutebc17a29d34353710d53f1ba5 : ¬ (by
  classical
  exact
    let rad : ℕ → ℝ := fun N => ((N.primeFactors.prod id : ℕ) : ℝ)
    let cb : ℝ → ℝ := fun δ => 1 / (8 * (3 * (2400 / δ)) ^ 2 * Real.log (6 * (2400 / δ)))
    ∀ As : ℝ, 1 ≤ As → ∀ A₀ : ℝ, 0 < A₀ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → rad N ≤ (Real.log (N : ℝ)) ^ As →
        ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ (Real.log (N : ℝ)) ^ A₀ →
        ∀ M₂ : ℝ, (N : ℝ) ^ δ ≤ M₂ → M₂ ≤ (N : ℝ) →
        ∀ [NeZero (N ^ κ)] (T : Finset (DirichletCharacter ℂ (N ^ κ))),
          (T.card : ℝ) ≤ M₂ ^ (cb δ) →
        ∀ (bn : ℕ → ℂ), ∀ a b : ℕ, M₂ < (a : ℝ) → a ≤ b → (b : ℝ) ≤ 2 * M₂ →
        (∑ ψ ∈ T, ‖∑ n ∈ Finset.Icc a b, bn n * (ψ ((n : ℕ) : ZMod (N ^ κ)) : ℂ)‖ ^ 2) ≤
          4 * M₂ * ∑ n ∈ Finset.Icc a b, ‖bn n‖ ^ 2) := KCR.not_lsf
