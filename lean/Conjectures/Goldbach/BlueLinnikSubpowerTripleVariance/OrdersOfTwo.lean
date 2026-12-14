import Mathlib
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.ShiftMoment

/- OrderTailAlg -/
section

/-!
# Orders of powers of two modulo odd primes

For `d : ℕ`, an odd prime `p`, and a finite set `t` of odd primes, this module studies the
multiplicative order of `2 ^ d` in `ZMod p` and in `ZMod (∏ p ∈ t, p)`. It proves:

* `OrderTail.orderOf_prod_pos`: the order of `2 ^ d` modulo a product of odd primes is positive;
* `OrderTail.orderOf_dvd_orderOf_prod`: the order modulo a prime factor `p ∈ t` divides the
  order modulo the product;
* `OrderTail.dvd_two_pow_mul_orderOf_sub_one`: `p ∣ 2 ^ (d * ord) - 1`, where `ord` is the order
  of `2 ^ d` modulo `p`;
* `OrderTail.two_le_orderOf`: `2 ≤ ord` whenever `p` does not divide `2 ^ d - 1`;
* `OrderTail.pow_factorization_succ_dvd_sub_one`: if a prime `ℓ` divides the order of `2 ^ d`
  modulo `p` (with `d > 0`), then `ℓ ^ (v_ℓ(d) + 1) ∣ p - 1`.

The arguments are elementary and only use standard results from Mathlib: orders of elements
(`orderOf_pow'`, `orderOf_map_dvd`, `orderOf_units`), units of `ZMod`, Fermat's little theorem
(`ZMod.orderOf_dvd_card_sub_one`) and `Nat.factorization`.
-/

namespace OrderTail.Alg

/-- `2` is coprime to a product of odd primes. -/
theorem coprime_two_prod (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime ∧ p ≠ 2) :
    Nat.Coprime 2 (∏ p ∈ t, p) :=
  Nat.Coprime.prod_right fun p hp =>
    (Nat.coprime_primes Nat.prime_two (ht p hp).1).mpr (ht p hp).2.symm

/-- The order of `2 ^ d` in `ZMod q` is positive when `q ≠ 0` is odd. -/
theorem orderOf_two_pow_pos_of_coprime {q : ℕ} (hq : q ≠ 0) (hc : Nat.Coprime 2 q) (d : ℕ) :
    0 < orderOf ((2 : ZMod q) ^ d) := by
  have : NeZero q := ⟨hq⟩
  have h2 : (((ZMod.unitOfCoprime 2 hc) ^ d : (ZMod q)ˣ) : ZMod q) = (2 : ZMod q) ^ d := by
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Nat.cast_ofNat]
  rw [← h2, orderOf_units]
  exact orderOf_pos _

/-- If `m ∣ n`, the order of `2 ^ d` in `ZMod m` divides its order in `ZMod n`. -/
theorem orderOf_two_pow_dvd_of_dvd {m n : ℕ} (h : m ∣ n) (d : ℕ) :
    orderOf ((2 : ZMod m) ^ d) ∣ orderOf ((2 : ZMod n) ^ d) := by
  apply orderOf_dvd_of_pow_eq_one
  have h1 := congrArg (ZMod.castHom h (ZMod m)) (pow_orderOf_eq_one ((2 : ZMod n) ^ d))
  rwa [map_pow, map_pow, map_ofNat, map_one] at h1

/-- In any `ZMod n`, if `(2 : ZMod n) ^ k = 1` then `n ∣ 2 ^ k - 1`. -/
theorem dvd_two_pow_sub_one_of_eq_one {n k : ℕ} (h : (2 : ZMod n) ^ k = 1) :
    n ∣ 2 ^ k - 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one, h, sub_self]

/-- For an odd prime `p`, `(2 : ZMod p) ≠ 0`. -/
theorem two_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) h') hp.two_le)

/-- If a prime `ℓ` divides `e / gcd e d` with `e, d ≠ 0`, then `ℓ ^ (v_ℓ(d) + 1) ∣ e`. -/
theorem pow_factorization_succ_dvd_of_dvd_div_gcd {e d ℓ : ℕ} (he : e ≠ 0) (hd : d ≠ 0)
    (hℓ : ℓ.Prime) (h : ℓ ∣ e / Nat.gcd e d) : ℓ ^ (d.factorization ℓ + 1) ∣ e := by
  have hge : Nat.gcd e d ∣ e := Nat.gcd_dvd_left e d
  have hg : 0 < Nat.gcd e d := Nat.gcd_pos_of_pos_left d (Nat.pos_of_ne_zero he)
  have hm : e / Nat.gcd e d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero he) hge) hg).ne'
  have h1 : 1 ≤ (e / Nat.gcd e d).factorization ℓ := (hℓ.dvd_iff_one_le_factorization hm).mp h
  rw [Nat.factorization_div hge, Finsupp.tsub_apply, Nat.factorization_gcd he hd,
    Finsupp.inf_apply] at h1
  rw [hℓ.pow_dvd_iff_le_factorization he]
  rcases le_total (e.factorization ℓ) (d.factorization ℓ) with hle | hle
  · rw [inf_of_le_left hle] at h1
    omega
  · rw [inf_of_le_right hle] at h1
    omega

end OrderTail.Alg

namespace OrderTail

open OrderTail.Alg

theorem orderOf_prod_pos (d : ℕ) (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime ∧ p ≠ 2) :
    0 < orderOf ((2 : ZMod (∏ p ∈ t, p)) ^ d) :=
  orderOf_two_pow_pos_of_coprime
    (Finset.prod_ne_zero_iff.mpr fun p hp => (ht p hp).1.ne_zero) (coprime_two_prod t ht) d

theorem orderOf_dvd_orderOf_prod (d : ℕ) (t : Finset ℕ) (_ht : ∀ p ∈ t, p.Prime ∧ p ≠ 2)
    {p : ℕ} (hp : p ∈ t) :
    orderOf ((2 : ZMod p) ^ d) ∣ orderOf ((2 : ZMod (∏ q ∈ t, q)) ^ d) :=
  orderOf_two_pow_dvd_of_dvd (Finset.dvd_prod_of_mem (fun q => q) hp) d

theorem dvd_two_pow_mul_orderOf_sub_one (d : ℕ) {p : ℕ} (_hp : p.Prime) (_hp2 : p ≠ 2) :
    p ∣ 2 ^ (d * orderOf ((2 : ZMod p) ^ d)) - 1 := by
  apply dvd_two_pow_sub_one_of_eq_one
  rw [pow_mul, pow_orderOf_eq_one]

theorem two_le_orderOf (d : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpd : ¬ p ∣ 2 ^ d - 1) :
    2 ≤ orderOf ((2 : ZMod p) ^ d) := by
  have := Fact.mk hp
  have hne : (2 : ZMod p) ^ d ≠ 0 := pow_ne_zero d (two_ne_zero_zmod hp hp2)
  have hdvd : orderOf ((2 : ZMod p) ^ d) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hne
  have hp1 : 0 < p - 1 := by
    have := hp.two_le
    omega
  have hpos : 0 < orderOf ((2 : ZMod p) ^ d) := Nat.pos_of_dvd_of_pos hdvd hp1
  have hne1 : orderOf ((2 : ZMod p) ^ d) ≠ 1 := fun h1 =>
    hpd (dvd_two_pow_sub_one_of_eq_one (orderOf_eq_one_iff.mp h1))
  omega

theorem pow_factorization_succ_dvd_sub_one {d : ℕ} (hd : 0 < d) {p ℓ : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓn : ℓ ∣ orderOf ((2 : ZMod p) ^ d)) :
    ℓ ^ (d.factorization ℓ + 1) ∣ p - 1 := by
  have := Fact.mk hp
  have he : orderOf (2 : ZMod p) ∣ p - 1 :=
    ZMod.orderOf_dvd_card_sub_one (two_ne_zero_zmod hp hp2)
  have hp1 : p - 1 ≠ 0 := by
    have := hp.two_le
    omega
  have he0 : orderOf (2 : ZMod p) ≠ 0 := fun h0 => hp1 (Nat.eq_zero_of_zero_dvd (h0 ▸ he))
  rw [orderOf_pow' _ hd.ne'] at hℓn
  exact dvd_trans (pow_factorization_succ_dvd_of_dvd_div_gcd he0 hd.ne' hℓ hℓn) he

end OrderTail

end

/- OrderTailMertens -/
section

/-!
# A Mertens-type upper bound for reciprocal sums of primes

This module proves `OrderTail.sum_inv_prime_le_of_card_le`: if `S` is a finite set of primes
with at most `2 ^ K` elements and `1 ≤ K`, then `∑ p ∈ S, 1 / p ≤ 6 + 4 * log K`.

Proof outline.
* Primes `p ∈ S` with `Nat.log 2 p > K` satisfy `2 ^ K ≤ p`, so together they contribute
  at most `#S / 2 ^ K ≤ 1`.
* The remaining primes are grouped into dyadic blocks `k = Nat.log 2 p ∈ [1, K]`, so that
  `2 ^ k ≤ p < 2 ^ (k + 1)`.  For a block `B`, Chebyshev's bound gives
  `#B * (k * log 2) ≤ ∑ p ∈ B, log p ≤ θ (2 ^ (k + 1)) ≤ log 4 * 2 ^ (k + 1)`,
  hence `#B * k ≤ 4 * 2 ^ k` and the block contributes at most `#B / 2 ^ k ≤ 4 / k`.
* Summing over blocks, `∑ k ∈ [1, K], 4 / k = 4 * harmonic K ≤ 4 * (1 + log K)`.

The Chebyshev input `Chebyshev.theta_le_log4_mul_x` and the description of `θ` as a sum
of `log p` over primes (`Chebyshev.theta_eq_sum_primesLE_log`) are taken from Mathlib's
`Mathlib/NumberTheory/Chebyshev.lean`; the block-counting argument is adapted from the
elementary Chebyshev estimates there.  The harmonic bound is Mathlib's
`harmonic_le_one_add_log`.
-/

namespace OrderTail.Mertens

open Finset

/-- A dyadic block of primes with `Nat.log 2 p = k` (`k ≥ 1`) contributes at most `4 / k`. -/
theorem block_sum_le (F : Finset ℕ) (k : ℕ) (hk : 1 ≤ k) (hF : ∀ p ∈ F, p.Prime)
    (hlog : ∀ p ∈ F, Nat.log 2 p = k) :
    ∑ p ∈ F, (1 : ℝ) / (p : ℝ) ≤ 4 / (k : ℝ) := by
  have hge : ∀ p ∈ F, 2 ^ k ≤ p := by
    intro p hp
    have h := Nat.pow_log_le_self 2 (hF p hp).ne_zero
    rw [hlog p hp] at h
    exact h
  have hlt : ∀ p ∈ F, p < 2 ^ (k + 1) := by
    intro p hp
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
    rw [hlog p hp] at h
    exact h
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlower : (F.card : ℝ) * ((k : ℝ) * Real.log 2) ≤ ∑ p ∈ F, Real.log (p : ℝ) := by
    rw [← nsmul_eq_mul]
    apply card_nsmul_le_sum
    intro p hp
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hge p hp)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hchain : (F.card : ℝ) * ((k : ℝ) * Real.log 2) ≤ 2 * Real.log 2 * (2 : ℝ) ^ (k + 1) := by
    calc (F.card : ℝ) * ((k : ℝ) * Real.log 2) ≤ ∑ p ∈ F, Real.log (p : ℝ) := hlower
      _ ≤ ∑ p ∈ Nat.primesLE (2 ^ (k + 1)), Real.log (p : ℝ) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp
            rw [Nat.mem_primesLE]
            exact ⟨(hlt p hp).le, hF p hp⟩
          · intro p _ _
            exact Real.log_natCast_nonneg p
      _ = Chebyshev.theta ((2 ^ (k + 1) : ℕ) : ℝ) :=
          (Chebyshev.theta_eq_sum_primesLE_log _).symm
      _ ≤ Real.log 4 * ((2 ^ (k + 1) : ℕ) : ℝ) :=
          Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)
      _ = 2 * Real.log 2 * (2 : ℝ) ^ (k + 1) := by
          rw [hlog4]
          norm_num
  have hcard : (F.card : ℝ) * (k : ℝ) ≤ 4 * (2 : ℝ) ^ k := by
    have h' : ((F.card : ℝ) * (k : ℝ)) * Real.log 2 ≤ (4 * (2 : ℝ) ^ k) * Real.log 2 := by
      calc ((F.card : ℝ) * (k : ℝ)) * Real.log 2
          = (F.card : ℝ) * ((k : ℝ) * Real.log 2) := by ring
        _ ≤ 2 * Real.log 2 * (2 : ℝ) ^ (k + 1) := hchain
        _ = (4 * (2 : ℝ) ^ k) * Real.log 2 := by ring
    exact le_of_mul_le_mul_right h' hlog2
  have hsum : ∑ p ∈ F, (1 : ℝ) / (p : ℝ) ≤ (F.card : ℝ) * (1 / (2 : ℝ) ^ k) := by
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro p hp
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast hge p hp
  calc ∑ p ∈ F, (1 : ℝ) / (p : ℝ) ≤ (F.card : ℝ) * (1 / (2 : ℝ) ^ k) := hsum
    _ ≤ 4 / (k : ℝ) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hkpos]
      exact hcard

end OrderTail.Mertens

namespace OrderTail

open Finset

theorem sum_inv_prime_le_of_card_le (S : Finset ℕ) (K : ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hcard : S.card ≤ 2 ^ K) (hK : 1 ≤ K) :
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ 6 + 4 * Real.log (K : ℝ) := by
  -- The hypothesis `hK` is not needed by the argument below; it is recorded for the API.
  have _hK : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  have htail : ∑ p ∈ S with ¬ Nat.log 2 p < K + 1, (1 : ℝ) / (p : ℝ) ≤ 1 := by
    calc ∑ p ∈ S with ¬ Nat.log 2 p < K + 1, (1 : ℝ) / (p : ℝ)
        ≤ ((S.filter (fun p => ¬ Nat.log 2 p < K + 1)).card : ℝ) * (1 / (2 : ℝ) ^ K) := by
          rw [← nsmul_eq_mul]
          apply sum_le_card_nsmul
          intro p hp
          obtain ⟨hpS, hplog⟩ := mem_filter.mp hp
          apply one_div_le_one_div_of_le (by positivity)
          have h1 : 2 ^ K ≤ 2 ^ Nat.log 2 p := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h2 := Nat.pow_log_le_self 2 (hS p hpS).ne_zero
          exact_mod_cast h1.trans h2
      _ ≤ (S.card : ℝ) * (1 / (2 : ℝ) ^ K) := by
          gcongr
          exact filter_subset _ _
      _ ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity)]
          exact_mod_cast hcard
  have hhead : ∑ p ∈ S with Nat.log 2 p < K + 1, (1 : ℝ) / (p : ℝ)
      ≤ 4 * (1 + Real.log (K : ℝ)) := by
    have hmaps : ∀ p ∈ S.filter (fun p => Nat.log 2 p < K + 1), Nat.log 2 p ∈ Icc 1 K := by
      intro p hp
      obtain ⟨hpS, hplog⟩ := mem_filter.mp hp
      have hpos : 0 < Nat.log 2 p := Nat.log_pos (by norm_num) (hS p hpS).two_le
      rw [mem_Icc]
      omega
    rw [← sum_fiberwise_of_maps_to hmaps]
    calc _ ≤ ∑ k ∈ Icc 1 K, 4 / (k : ℝ) := by
          apply sum_le_sum
          intro k hk
          apply Mertens.block_sum_le _ k (mem_Icc.mp hk).1
          · intro p hp
            exact hS p (mem_filter.mp (mem_filter.mp hp).1).1
          · intro p hp
            exact (mem_filter.mp hp).2
      _ = 4 * (harmonic K : ℝ) := by
          simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, mul_sum,
            div_eq_mul_inv]
      _ ≤ 4 * (1 + Real.log (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_le_one_add_log K) (by norm_num)
  calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
      = (∑ p ∈ S with Nat.log 2 p < K + 1, (1 : ℝ) / (p : ℝ))
        + ∑ p ∈ S with ¬ Nat.log 2 p < K + 1, (1 : ℝ) / (p : ℝ) :=
        (sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ 4 * (1 + Real.log (K : ℝ)) + 1 := add_le_add hhead htail
    _ ≤ 6 + 4 * Real.log (K : ℝ) := by
      linarith

end OrderTail

end

/- OrderTailRecip -/
section

/-! # Reciprocal sums for the order-tail estimate

This module proves three elementary bounds on sums of reciprocals.

* `OrderTail.sum_inv_ap_le`: for distinct integers `2 ≤ m ≤ Y` with `R ∣ m - 1`,
  `∑ 1 / m ≤ (1 + log Y) / R`. Write `m = R * k + 1` with `1 ≤ k ≤ Y`; the map
  `m ↦ k` is injective, so the sum is at most `(1 / R) * ∑_{k ≤ Y} 1 / k`.
* `OrderTail.sum_inv_sq_tail_le`: for distinct integers `ℓ > Q ≥ 1`,
  `∑ 1 / ℓ ^ 2 ≤ 1 / Q`, by telescoping with `1 / ℓ ^ 2 ≤ 1 / (ℓ - 1) - 1 / ℓ`.
* `OrderTail.sum_inv_prime_window_le`: for distinct primes `P < ℓ ≤ Q`,
  `∑ 1 / ℓ ≤ log 4 * Q / (P * log P)`, since `1 / ℓ ≤ log ℓ / (P * log P)` and the
  primes up to `Q` have `∑ log p = θ Q ≤ log 4 * Q`.

The proofs only use Mathlib, in particular `harmonic_floor_le_one_add_log`
(harmonic numbers) and `Chebyshev.theta_le_log4_mul_x` (Chebyshev's bound on `θ`).
-/

namespace OrderTail.Recip

/-- `∑_{1 ≤ k ≤ ⌊Y⌋} 1 / k ≤ 1 + log Y`. -/
theorem sum_Icc_inv_le (Y : ℝ) (hY : 1 ≤ Y) :
    ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log Y := by
  have h := harmonic_floor_le_one_add_log Y hY
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
  simpa [one_div] using h

/-- `1 / (a + 1) ^ 2 ≤ 1 / a - 1 / (a + 1)` for a natural number `a ≥ 1`. -/
theorem inv_sq_le_sub (a : ℕ) (ha : 1 ≤ a) :
    1 / ((a + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (a : ℝ) - 1 / ((a + 1 : ℕ) : ℝ) := by
  have h : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have h1 : (0 : ℝ) < (a : ℝ) + 1 := by linarith
  push_cast
  rw [div_sub_div _ _ h.ne' h1.ne', div_le_div_iff₀ (pow_pos h1 2) (mul_pos h h1)]
  nlinarith

/-- Telescoping: `∑_{Q < ℓ ≤ Q + n} 1 / ℓ ^ 2 ≤ 1 / Q - 1 / (Q + n)`. -/
theorem sum_Ioc_inv_sq_le (Q : ℕ) (hQ : 1 ≤ Q) (n : ℕ) :
    ∑ ℓ ∈ Finset.Ioc Q (Q + n), (1 : ℝ) / (ℓ : ℝ) ^ 2 ≤
      1 / (Q : ℝ) - 1 / ((Q + n : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Finset.sum_Ioc_succ_top (Nat.le_add_right Q n)]
    have hstep := inv_sq_le_sub (Q + n) (le_trans hQ (Nat.le_add_right Q n))
    linarith

end OrderTail.Recip

namespace OrderTail

theorem sum_inv_ap_le (S : Finset ℕ) (R : ℕ) (Y : ℝ) (hR : 1 ≤ R) (hY : 1 ≤ Y)
    (hS : ∀ m ∈ S, 2 ≤ m ∧ (m : ℝ) ≤ Y ∧ R ∣ m - 1) :
    ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ≤ (1 + Real.log Y) / (R : ℝ) := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, f = fun m => (m - 1) / R := ⟨_, rfl⟩
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have key : ∀ m ∈ S, m = R * f m + 1 := by
    intro m hm
    have h1 : R * f m = m - 1 := by
      rw [hf]
      exact Nat.mul_div_cancel' (hS m hm).2.2
    have h2 := (hS m hm).1
    generalize R * f m = t at h1 ⊢
    omega
  have hfpos : ∀ m ∈ S, 1 ≤ f m := by
    intro m hm
    have h1 := key m hm
    have h2 := (hS m hm).1
    by_contra hcon
    have h0 : f m = 0 := by omega
    rw [h0, Nat.mul_zero] at h1
    omega
  have hfle : ∀ m ∈ S, f m ≤ ⌊Y⌋₊ := by
    intro m hm
    apply Nat.le_floor
    have h3 : f m ≤ m := by
      rw [hf]
      exact le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
    calc ((f m : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h3
      _ ≤ Y := (hS m hm).2.1
  have hinj : Set.InjOn f S := by
    intro m hm m' hm' h
    rw [key m hm, key m' hm', h]
  calc ∑ m ∈ S, (1 : ℝ) / (m : ℝ)
      ≤ ∑ m ∈ S, (1 / (R : ℝ)) * (1 / ((f m : ℕ) : ℝ)) := by
        apply Finset.sum_le_sum
        intro m hm
        have hk : (1 : ℝ) ≤ ((f m : ℕ) : ℝ) := by exact_mod_cast hfpos m hm
        have hm' : (m : ℝ) = (R : ℝ) * ((f m : ℕ) : ℝ) + 1 := by exact_mod_cast key m hm
        rw [hm', div_mul_div_comm, one_mul]
        apply one_div_le_one_div_of_le
        · exact mul_pos hRpos (by linarith)
        · linarith
    _ = (1 / (R : ℝ)) * ∑ k ∈ S.image f, (1 : ℝ) / (k : ℝ) := by
        rw [Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ (1 / (R : ℝ)) * ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (1 : ℝ) / (k : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          rw [Finset.mem_image] at hk
          obtain ⟨m, hm, rfl⟩ := hk
          rw [Finset.mem_Icc]
          exact ⟨hfpos m hm, hfle m hm⟩
        · intro k _ _
          positivity
    _ ≤ (1 / (R : ℝ)) * (1 + Real.log Y) :=
        mul_le_mul_of_nonneg_left (Recip.sum_Icc_inv_le Y hY) (by positivity)
    _ = (1 + Real.log Y) / (R : ℝ) := by ring

theorem sum_inv_sq_tail_le (Q : ℕ) (S : Finset ℕ) (hQ : 1 ≤ Q) (hS : ∀ ℓ ∈ S, Q < ℓ) :
    ∑ ℓ ∈ S, (1 : ℝ) / (ℓ : ℝ) ^ 2 ≤ 1 / (Q : ℝ) := by
  have hsub : S ⊆ Finset.Ioc Q (Q + S.sup id) := by
    intro ℓ hℓ
    rw [Finset.mem_Ioc]
    have h1 : ℓ ≤ S.sup id := Finset.le_sup (f := id) hℓ
    exact ⟨hS ℓ hℓ, by omega⟩
  have hpos : (0 : ℝ) < ((Q + S.sup id : ℕ) : ℝ) := by
    have h1 : 1 ≤ Q + S.sup id := le_trans hQ (Nat.le_add_right _ _)
    exact_mod_cast h1
  have hinv : (0 : ℝ) < 1 / ((Q + S.sup id : ℕ) : ℝ) := one_div_pos.mpr hpos
  calc ∑ ℓ ∈ S, (1 : ℝ) / (ℓ : ℝ) ^ 2
      ≤ ∑ ℓ ∈ Finset.Ioc Q (Q + S.sup id), (1 : ℝ) / (ℓ : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 / (Q : ℝ) - 1 / ((Q + S.sup id : ℕ) : ℝ) := Recip.sum_Ioc_inv_sq_le Q hQ _
    _ ≤ 1 / (Q : ℝ) := by linarith

theorem sum_inv_prime_window_le (P Q : ℕ) (S : Finset ℕ) (hP : 2 ≤ P)
    (hS : ∀ ℓ ∈ S, ℓ.Prime ∧ P < ℓ ∧ ℓ ≤ Q) :
    ∑ ℓ ∈ S, (1 : ℝ) / (ℓ : ℝ) ≤ Real.log 4 * (Q : ℝ) / ((P : ℝ) * Real.log (P : ℝ)) := by
  have hP0 : (0 : ℝ) < (P : ℝ) := by
    have h1 : 0 < P := by omega
    exact_mod_cast h1
  have hlogP : 0 < Real.log (P : ℝ) := by
    apply Real.log_pos
    have h1 : 1 < P := by omega
    exact_mod_cast h1
  have hD : 0 < (P : ℝ) * Real.log (P : ℝ) := mul_pos hP0 hlogP
  have hterm : ∀ ℓ ∈ S,
      (1 : ℝ) / (ℓ : ℝ) ≤ Real.log (ℓ : ℝ) / ((P : ℝ) * Real.log (P : ℝ)) := by
    intro ℓ hℓ
    have hPl : (P : ℝ) < (ℓ : ℝ) := by exact_mod_cast (hS ℓ hℓ).2.1
    have hl0 : (0 : ℝ) < (ℓ : ℝ) := lt_trans hP0 hPl
    have hlog : Real.log (P : ℝ) ≤ Real.log (ℓ : ℝ) := Real.log_le_log hP0 hPl.le
    have h1 : (P : ℝ) * Real.log (P : ℝ) ≤ (ℓ : ℝ) * Real.log (P : ℝ) :=
      mul_le_mul_of_nonneg_right hPl.le hlogP.le
    have h2 : (ℓ : ℝ) * Real.log (P : ℝ) ≤ (ℓ : ℝ) * Real.log (ℓ : ℝ) :=
      mul_le_mul_of_nonneg_left hlog hl0.le
    rw [div_le_div_iff₀ hl0 hD]
    nlinarith
  have hsub : S ⊆ Nat.primesLE Q := by
    intro ℓ hℓ
    rw [Nat.mem_primesLE]
    exact ⟨(hS ℓ hℓ).2.2, (hS ℓ hℓ).1⟩
  have hθ : ∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ) ≤ Real.log 4 * (Q : ℝ) := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg Q)
  calc ∑ ℓ ∈ S, (1 : ℝ) / (ℓ : ℝ)
      ≤ ∑ ℓ ∈ S, Real.log (ℓ : ℝ) / ((P : ℝ) * Real.log (P : ℝ)) := Finset.sum_le_sum hterm
    _ = (∑ ℓ ∈ S, Real.log (ℓ : ℝ)) / ((P : ℝ) * Real.log (P : ℝ)) := by
        rw [Finset.sum_div]
    _ ≤ (∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ)) / ((P : ℝ) * Real.log (P : ℝ)) := by
        apply div_le_div_of_nonneg_right _ hD.le
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun p _ _ => Real.log_natCast_nonneg p)
    _ ≤ Real.log 4 * (Q : ℝ) / ((P : ℝ) * Real.log (P : ℝ)) :=
        div_le_div_of_nonneg_right hθ hD.le

end OrderTail

end

/- OrderTailComb -/
section

/-!
# Combinatorial powerset bounds for the order tail

This module proves three elementary inequalities for sums over the powerset of a finite
set `s` of natural numbers.

* `OrderTail.head_bound`: if every element of `s \ F` has a prime witness `f p` dividing
  `n p`, and `n p ∣ N t` for `p ∈ t`, then the weighted sum of `1 / N t` factorizes over
  `F` and over the fibers of `f`.
* `OrderTail.tail_bound`: the part of the sum with `T 0 < N t ≤ T K` is bounded by
  grouping the subsets by the scale `T k < N t ≤ T (k + 1)`.
* `OrderTail.split_bound`: the powerset of `s` is covered by the subsets of
  `{p ∈ s | n p ≤ T}` and the subsets with `T < N t`.

The proofs only use standard Mathlib results on finite sums and products
(`Finset.prod_one_add`, `Finset.sum_powerset_insert`, `Finset.prod_primes_dvd`, ...).
-/

namespace OrderTail.Comb

/-- Sum over the powerset of a disjoint union, as a double sum. -/
theorem sum_powerset_union (A B : Finset ℕ) :
    Disjoint A B → ∀ g : Finset ℕ → ℝ,
      ∑ t ∈ (A ∪ B).powerset, g t = ∑ u ∈ A.powerset, ∑ v ∈ B.powerset, g (u ∪ v) := by
  induction B using Finset.induction_on with
  | empty => intro _ g; simp
  | insert x B hx ih =>
    intro hAB g
    have hxA : x ∉ A := fun h => Finset.disjoint_left.1 hAB h (Finset.mem_insert_self x B)
    have hAB' : Disjoint A B := Finset.disjoint_of_subset_right (Finset.subset_insert x B) hAB
    have hxAB : x ∉ A ∪ B := by
      rw [Finset.mem_union, not_or]
      exact ⟨hxA, hx⟩
    rw [Finset.union_insert, Finset.sum_powerset_insert hxAB, ih hAB' g,
      ih hAB' (fun t => g (insert x t)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.sum_powerset_insert hx]
    congr 1
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.union_insert]

/-- The fiber identity: summing over subsets `v ⊆ R`, with weight `c ℓ` for every value
`ℓ` of `f` on `v`, factorizes over the values of `f`. -/
theorem sum_prod_image_fiber (a c : ℕ → ℝ) (f : ℕ → ℕ) (L : Finset ℕ) :
    ∀ R : Finset ℕ, R.image f ⊆ L →
      ∑ v ∈ R.powerset, (∏ p ∈ v, a p) * ∏ ℓ ∈ v.image f, c ℓ =
        ∏ ℓ ∈ L, (1 + c ℓ * ((∏ p ∈ R.filter (fun p => f p = ℓ), (1 + a p)) - 1)) := by
  induction L using Finset.induction_on with
  | empty =>
    intro R hR
    have hR0 : R = ∅ := Finset.image_eq_empty.1 (Finset.subset_empty.1 hR)
    subst hR0
    simp
  | insert ℓ₀ L hℓ₀ ih =>
    intro R hR
    have hsplit : R = R.filter (fun p => ¬ f p = ℓ₀) ∪ R.filter (fun p => f p = ℓ₀) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint (R.filter (fun p => ¬ f p = ℓ₀)) (R.filter (fun p => f p = ℓ₀)) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
    have himg : (R.filter (fun p => ¬ f p = ℓ₀)).image f ⊆ L := by
      intro ℓ hℓ
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hℓ
      have hpR := Finset.mem_filter.1 hp
      have hmem : f p ∈ insert ℓ₀ L := hR (Finset.mem_image_of_mem f hpR.1)
      rcases Finset.mem_insert.1 hmem with h | h
      · exact absurd h hpR.2
      · exact h
    have hfib : ∀ ℓ ∈ L, (R.filter (fun p => ¬ f p = ℓ₀)).filter (fun p => f p = ℓ) =
        R.filter (fun p => f p = ℓ) := by
      intro ℓ hℓ
      have hne : ℓ ≠ ℓ₀ := fun h => hℓ₀ (by rw [← h]; exact hℓ)
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun h => hne (h2.symm.trans h)⟩, h2⟩
    have hRHS : ∏ ℓ ∈ L, (1 + c ℓ * ((∏ p ∈ R.filter (fun p => f p = ℓ), (1 + a p)) - 1)) =
        ∏ ℓ ∈ L, (1 + c ℓ * ((∏ p ∈ (R.filter (fun p => ¬ f p = ℓ₀)).filter
          (fun p => f p = ℓ), (1 + a p)) - 1)) :=
      Finset.prod_congr rfl (fun ℓ hℓ => by rw [hfib ℓ hℓ])
    have hdec := sum_powerset_union _ _ hdisj
      (fun v => (∏ p ∈ v, a p) * ∏ ℓ ∈ v.image f, c ℓ)
    rw [← hsplit] at hdec
    have hinner : ∀ u ∈ (R.filter (fun p => ¬ f p = ℓ₀)).powerset,
        ∑ v ∈ (R.filter (fun p => f p = ℓ₀)).powerset,
          (∏ p ∈ u ∪ v, a p) * ∏ ℓ ∈ (u ∪ v).image f, c ℓ =
        ((∏ p ∈ u, a p) * ∏ ℓ ∈ u.image f, c ℓ) *
          ∑ v ∈ (R.filter (fun p => f p = ℓ₀)).powerset,
            (∏ p ∈ v, a p) * ∏ ℓ ∈ v.image f, c ℓ := by
      intro u hu
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      have huR := Finset.mem_powerset.1 hu
      have hvC := Finset.mem_powerset.1 hv
      have huv : Disjoint u v :=
        Finset.disjoint_of_subset_left huR (Finset.disjoint_of_subset_right hvC hdisj)
      have himuv : Disjoint (u.image f) (v.image f) := by
        rw [Finset.disjoint_left]
        intro ℓ h1 h2
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨q, hq, hqp⟩ := Finset.mem_image.1 h2
        have hp' := (Finset.mem_filter.1 (huR hp)).2
        have hq' := (Finset.mem_filter.1 (hvC hq)).2
        exact hp' (hqp.symm.trans hq')
      rw [Finset.prod_union huv, Finset.image_union, Finset.prod_union himuv]
      ring
    have hS : ∑ v ∈ (R.filter (fun p => f p = ℓ₀)).powerset,
          (∏ p ∈ v, a p) * ∏ ℓ ∈ v.image f, c ℓ =
        1 + c ℓ₀ * ((∏ p ∈ R.filter (fun p => f p = ℓ₀), (1 + a p)) - 1) := by
      have h0 : (∅ : Finset ℕ) ∈ (R.filter (fun p => f p = ℓ₀)).powerset :=
        Finset.empty_mem_powerset _
      rw [← Finset.add_sum_erase _ _ h0, Finset.prod_one_add, ← Finset.add_sum_erase _ _ h0]
      simp only [Finset.prod_empty, Finset.image_empty, mul_one, add_sub_cancel_left]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      have hv0 : v ≠ ∅ := Finset.ne_of_mem_erase hv
      have hvC := Finset.mem_powerset.1 (Finset.mem_of_mem_erase hv)
      have hvimg : v.image f = {ℓ₀} := by
        apply Finset.eq_singleton_iff_unique_mem.2
        obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.2 hv0
        refine ⟨?_, ?_⟩
        · have hqC := (Finset.mem_filter.1 (hvC hq)).2
          rw [← hqC]
          exact Finset.mem_image_of_mem f hq
        · intro x hx
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
          exact (Finset.mem_filter.1 (hvC hp)).2
      rw [hvimg, Finset.prod_singleton, mul_comm]
    rw [Finset.prod_insert hℓ₀, hRHS, ← ih _ himg, hdec, Finset.sum_congr rfl hinner,
      ← Finset.sum_mul, hS, mul_comm]

end OrderTail.Comb

namespace OrderTail

theorem head_bound (s F : Finset ℕ) (a : ℕ → ℝ) (f n : ℕ → ℕ) (N : Finset ℕ → ℕ)
    (ha : ∀ p ∈ s, 0 ≤ a p) (hF : F ⊆ s)
    (hf : ∀ p ∈ s \ F, (f p).Prime ∧ f p ∣ n p)
    (hN : ∀ t ⊆ s, 0 < N t)
    (hdvd : ∀ t ⊆ s, ∀ p ∈ t, n p ∣ N t) :
    ∑ t ∈ s.powerset, (∏ p ∈ t, a p) / (N t : ℝ) ≤
      (∏ p ∈ F, (1 + a p)) *
        ∏ ℓ ∈ (s \ F).image f,
          (1 + ((∏ p ∈ (s \ F).filter (fun p => f p = ℓ), (1 + a p)) - 1) / (ℓ : ℝ)) := by
  have step1 : ∀ t ∈ s.powerset, (∏ p ∈ t, a p) / (N t : ℝ) ≤
      (∏ p ∈ t, a p) * ∏ ℓ ∈ (t \ F).image f, ((ℓ : ℝ))⁻¹ := by
    intro t ht
    have hts : t ⊆ s := Finset.mem_powerset.1 ht
    have hprod : 0 ≤ ∏ p ∈ t, a p := Finset.prod_nonneg (fun p hp => ha p (hts hp))
    have hwit : ∀ ℓ ∈ (t \ F).image f, ℓ.Prime ∧ ℓ ∣ N t := by
      intro ℓ hℓ
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hℓ
      have hp' := Finset.mem_sdiff.1 hp
      have hpsF : p ∈ s \ F := Finset.mem_sdiff.2 ⟨hts hp'.1, hp'.2⟩
      exact ⟨(hf p hpsF).1, (hf p hpsF).2.trans (hdvd t hts p hp'.1)⟩
    have hdiv : (∏ ℓ ∈ (t \ F).image f, ℓ) ∣ N t :=
      Finset.prod_primes_dvd _ (fun ℓ hℓ => (hwit ℓ hℓ).1.prime) (fun ℓ hℓ => (hwit ℓ hℓ).2)
    have hle : (∏ ℓ ∈ (t \ F).image f, ℓ) ≤ N t := Nat.le_of_dvd (hN t hts) hdiv
    have hpos : 0 < ∏ ℓ ∈ (t \ F).image f, ℓ := Nat.pos_of_dvd_of_pos hdiv (hN t hts)
    rw [div_eq_mul_inv, Finset.prod_inv_distrib, ← Nat.cast_prod]
    refine mul_le_mul_of_nonneg_left ?_ hprod
    apply inv_anti₀ (by exact_mod_cast hpos)
    exact_mod_cast hle
  calc ∑ t ∈ s.powerset, (∏ p ∈ t, a p) / (N t : ℝ)
      ≤ ∑ t ∈ s.powerset, (∏ p ∈ t, a p) * ∏ ℓ ∈ (t \ F).image f, ((ℓ : ℝ))⁻¹ :=
        Finset.sum_le_sum step1
    _ = (∏ p ∈ F, (1 + a p)) *
          ∑ v ∈ (s \ F).powerset, (∏ p ∈ v, a p) * ∏ ℓ ∈ v.image f, ((ℓ : ℝ))⁻¹ := by
        have hs : s = F ∪ (s \ F) := (Finset.union_sdiff_of_subset hF).symm
        have hdec := Comb.sum_powerset_union F (s \ F) Finset.disjoint_sdiff
          (fun t => (∏ p ∈ t, a p) * ∏ ℓ ∈ (t \ F).image f, ((ℓ : ℝ))⁻¹)
        rw [← hs] at hdec
        rw [hdec, Finset.prod_one_add, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun u hu => Finset.sum_congr rfl (fun v hv => ?_))
        have huF : u ⊆ F := Finset.mem_powerset.1 hu
        have hvR : v ⊆ s \ F := Finset.mem_powerset.1 hv
        have huv : Disjoint u v :=
          Finset.disjoint_of_subset_left huF (Finset.disjoint_of_subset_right hvR
            Finset.disjoint_sdiff)
        have hsd : (u ∪ v) \ F = v := by
          ext p
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨h1 | h1, h2⟩
            · exact absurd (huF h1) h2
            · exact h1
          · intro h1
            exact ⟨Or.inr h1, (Finset.mem_sdiff.1 (hvR h1)).2⟩
        rw [Finset.prod_union huv, hsd]
        ring
    _ = _ := by
        rw [Comb.sum_prod_image_fiber a (fun ℓ => ((ℓ : ℝ))⁻¹) f ((s \ F).image f) (s \ F)
          (Finset.Subset.refl _)]
        congr 1
        refine Finset.prod_congr rfl (fun ℓ _ => ?_)
        rw [div_eq_inv_mul]

theorem tail_bound (s : Finset ℕ) (a : ℕ → ℝ) (n : ℕ → ℕ) (N : Finset ℕ → ℕ) (T : ℕ → ℕ)
    (K : ℕ) (ha : ∀ p ∈ s, 0 ≤ a p) (hN : ∀ t ⊆ s, 0 < N t)
    (hdvd : ∀ t ⊆ s, ∀ p ∈ t, n p ∣ N t)
    (hT : Monotone T) (hT0 : 0 < T 0) (hK : ∀ t ⊆ s, N t ≤ T K) :
    ∑ t ∈ s.powerset.filter (fun t => T 0 < N t), (∏ p ∈ t, a p) / (N t : ℝ) ≤
      ∑ k ∈ Finset.range K,
        (∏ p ∈ s.filter (fun p => n p ≤ T (k + 1)), (1 + a p)) / (T k : ℝ) := by
  have hex : ∀ m K' : ℕ, T 0 < m → m ≤ T K' → ∃ k < K', T k < m ∧ m ≤ T (k + 1) := by
    intro m K'
    induction K' with
    | zero =>
      intro h1 h2
      exact absurd h2 (not_le.2 h1)
    | succ j ih =>
      intro h1 h2
      by_cases hj : m ≤ T j
      · obtain ⟨k, hk, hk'⟩ := ih h1 hj
        exact ⟨k, Nat.lt_succ_of_lt hk, hk'⟩
      · exact ⟨j, Nat.lt_succ_self j, not_le.1 hj, h2⟩
  have step : ∀ t ∈ s.powerset.filter (fun t => T 0 < N t), (∏ p ∈ t, a p) / (N t : ℝ) ≤
      ∑ k ∈ Finset.range K,
        (if (T k < N t ∧ N t ≤ T (k + 1)) then (∏ p ∈ t, a p) / (T k : ℝ) else 0) := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_powerset] at ht
    obtain ⟨k, hk, hk1, hk2⟩ := hex (N t) K ht.2 (hK t ht.1)
    have hnn : 0 ≤ ∏ p ∈ t, a p := Finset.prod_nonneg (fun p hp => ha p (ht.1 hp))
    have hTk : (0 : ℝ) < T k := by exact_mod_cast lt_of_lt_of_le hT0 (hT (Nat.zero_le k))
    have hnn' : ∀ j ∈ Finset.range K,
        0 ≤ (if (T j < N t ∧ N t ≤ T (j + 1)) then (∏ p ∈ t, a p) / (T j : ℝ) else 0) := by
      intro j _
      split_ifs
      · exact div_nonneg hnn (Nat.cast_nonneg _)
      · exact le_refl 0
    have key := Finset.single_le_sum hnn' (Finset.mem_range.2 hk)
    rw [ite_eq_left ⟨hk1, hk2⟩] at key
    exact (div_le_div_of_nonneg_left hnn hTk (by exact_mod_cast hk1.le)).trans key
  calc ∑ t ∈ s.powerset.filter (fun t => T 0 < N t), (∏ p ∈ t, a p) / (N t : ℝ)
      ≤ ∑ t ∈ s.powerset.filter (fun t => T 0 < N t), ∑ k ∈ Finset.range K,
          (if (T k < N t ∧ N t ≤ T (k + 1)) then (∏ p ∈ t, a p) / (T k : ℝ) else 0) :=
        Finset.sum_le_sum step
    _ = ∑ k ∈ Finset.range K, ∑ t ∈ s.powerset.filter (fun t => T 0 < N t),
          (if (T k < N t ∧ N t ≤ T (k + 1)) then (∏ p ∈ t, a p) / (T k : ℝ) else 0) :=
        Finset.sum_comm
    _ ≤ _ := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        rw [← Finset.sum_filter, Finset.prod_one_add, Finset.sum_div]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_powerset] at ht
          rw [Finset.mem_powerset]
          intro p hp
          rw [Finset.mem_filter]
          exact ⟨ht.1.1 hp, (Nat.le_of_dvd (hN t ht.1.1) (hdvd t ht.1.1 p hp)).trans ht.2.2⟩
        · intro t ht _
          have hts : t ⊆ s := (Finset.mem_powerset.1 ht).trans (Finset.filter_subset _ _)
          exact div_nonneg (Finset.prod_nonneg (fun p hp => ha p (hts hp))) (Nat.cast_nonneg _)

theorem split_bound (s : Finset ℕ) (g : Finset ℕ → ℝ) (n : ℕ → ℕ) (N : Finset ℕ → ℕ) (T : ℕ)
    (hg : ∀ t ⊆ s, 0 ≤ g t) (hN : ∀ t ⊆ s, 0 < N t)
    (hdvd : ∀ t ⊆ s, ∀ p ∈ t, n p ∣ N t) :
    ∑ t ∈ s.powerset, g t ≤
      ∑ t ∈ (s.filter (fun p => n p ≤ T)).powerset, g t +
        ∑ t ∈ s.powerset.filter (fun t => T < N t), g t := by
  have hsub : s.powerset ⊆
      (s.filter (fun p => n p ≤ T)).powerset ∪ s.powerset.filter (fun t => T < N t) := by
    intro t ht
    have hts : t ⊆ s := Finset.mem_powerset.1 ht
    rw [Finset.mem_union]
    by_cases h : ∃ p ∈ t, T < n p
    · right
      obtain ⟨p, hp, hpT⟩ := h
      exact Finset.mem_filter.2
        ⟨ht, lt_of_lt_of_le hpT (Nat.le_of_dvd (hN t hts) (hdvd t hts p hp))⟩
    · left
      rw [Finset.mem_powerset]
      intro p hp
      exact Finset.mem_filter.2 ⟨hts hp, not_lt.1 (fun hlt => h ⟨p, hp, hlt⟩)⟩
  have hnonneg : ∀ t ∈ (s.filter (fun p => n p ≤ T)).powerset ∪
      s.powerset.filter (fun t => T < N t), 0 ≤ g t := by
    intro t ht
    rcases Finset.mem_union.1 ht with h | h
    · exact hg t ((Finset.mem_powerset.1 h).trans (Finset.filter_subset _ _))
    · exact hg t (Finset.mem_powerset.1 (Finset.mem_filter.1 h).1)
  calc ∑ t ∈ s.powerset, g t
      ≤ ∑ t ∈ (s.filter (fun p => n p ≤ T)).powerset ∪
          s.powerset.filter (fun t => T < N t), g t :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t ht _ => hnonneg t ht)
    _ ≤ _ := by
        rw [← Finset.sum_union_inter]
        have hI : 0 ≤ ∑ t ∈ (s.filter (fun p => n p ≤ T)).powerset ∩
            s.powerset.filter (fun t => T < N t), g t :=
          Finset.sum_nonneg
            (fun t ht => hnonneg t (Finset.mem_union_left _ (Finset.mem_inter.1 ht).1))
        linarith

end OrderTail

end

/- OrderTailHead -/
section

/-!
# Head estimate for the tuple-order sum

This module provides the witness function `OrderTail.wit` (a prime `ℓ > P` dividing `m`, if one
exists), the set `OrderTail.headF` of primes that are either large (`p > d T^2 P`) or have an
order `n p` without prime factors above `P`, and the analytic estimate `OrderTail.head_rhs_le`
for the right-hand side of the combinatorial head bound:

  `∏_{p ∈ F} (1 + A/p) * ∏_ℓ (1 + (G_ℓ - 1)/ℓ) ≤ exp (38 A/P + e^(37 A) log 4 cQ / log P + 2/Z)`.

The argument is a streamlined form of the estimate (A') of `scouts/round29/torus/alias.md`
(sections 2 and 3.1), adapted for this formalization:
* with `Y = d T^2 P` one has `1 + log Y ≤ 37 P`;
* primes `p > Y` contribute at most `card s / Y ≤ 1 / P` to `∑ 1/p`;
* a prime `p ≤ Y` of `F` satisfies `ℓ^(v_ℓ(d)+1) ∣ p - 1` for some prime `ℓ ≤ P`, and
  `ℓ^(v_ℓ(d)+1) ≥ P^3`, so these primes contribute at most `P * 37 P / P^3 = 37 / P`;
* the other primes are grouped by a witness prime `ℓ > P` with `ℓ ∣ p - 1`, so every class has
  `G_ℓ ≤ exp (37 A P / ℓ)`; the witnesses are split into the window `P < ℓ ≤ cQ P` and the
  range `ℓ > cQ P`.
The reciprocal-sum bound over progressions, the prime-window bound and the bound for
`∑ 1/ℓ^2` enter as hypotheses (they are proved in a sibling module).
-/

namespace OrderTail

open Classical in
/-- A prime `ℓ > P` dividing `m` if one exists, else `1`. -/
noncomputable def wit (P m : ℕ) : ℕ :=
  if h : ∃ ℓ, ℓ.Prime ∧ P < ℓ ∧ ℓ ∣ m then Classical.choose h else 1

open Classical in
/-- Big primes (`p > d T^2 P`), or primes whose `n p` has no prime factor above `P`. -/
noncomputable def headF (P d T : ℕ) (s : Finset ℕ) (n : ℕ → ℕ) : Finset ℕ :=
  s.filter (fun p => (d : ℝ) * (T : ℝ) ^ 2 * (P : ℝ) < (p : ℝ) ∨
    ¬ ∃ ℓ, ℓ.Prime ∧ P < ℓ ∧ ℓ ∣ n p)

open Classical in
theorem headF_subset (P d T : ℕ) (s : Finset ℕ) (n : ℕ → ℕ) : headF P d T s n ⊆ s := by
  unfold headF
  exact Finset.filter_subset _ _

open Classical in
private lemma mem_headF {P d T : ℕ} {s : Finset ℕ} {n : ℕ → ℕ} {p : ℕ} :
    p ∈ headF P d T s n ↔ p ∈ s ∧ ((d : ℝ) * (T : ℝ) ^ 2 * (P : ℝ) < (p : ℝ) ∨
      ¬ ∃ ℓ, ℓ.Prime ∧ P < ℓ ∧ ℓ ∣ n p) := by
  unfold headF
  exact Finset.mem_filter

private lemma mem_sdiff_headF {P d T : ℕ} {s : Finset ℕ} {n : ℕ → ℕ} {p : ℕ}
    (hp : p ∈ s \ headF P d T s n) :
    p ∈ s ∧ (p : ℝ) ≤ (d : ℝ) * (T : ℝ) ^ 2 * (P : ℝ) ∧ ∃ ℓ, ℓ.Prime ∧ P < ℓ ∧ ℓ ∣ n p := by
  rw [Finset.mem_sdiff, mem_headF] at hp
  obtain ⟨hs, hF⟩ := hp
  refine ⟨hs, ?_, ?_⟩
  · by_contra h
    exact hF ⟨hs, Or.inl (not_le.mp h)⟩
  · by_contra h
    exact hF ⟨hs, Or.inr h⟩

private lemma wit_spec {P m : ℕ} (h : ∃ ℓ, ℓ.Prime ∧ P < ℓ ∧ ℓ ∣ m) :
    (wit P m).Prime ∧ P < wit P m ∧ wit P m ∣ m := by
  unfold wit
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem wit_spec_of_mem (P d T : ℕ) (s : Finset ℕ) (n : ℕ → ℕ) {p : ℕ}
    (hp : p ∈ s \ headF P d T s n) :
    (wit P (n p)).Prime ∧ P < wit P (n p) ∧ wit P (n p) ∣ n p :=
  wit_spec (mem_sdiff_headF hp).2.2

/-- `∏ (1 + f i) ≤ exp (∑ f i)` for nonnegative `f`. -/
private lemma prod_one_add_le_exp {ι : Type*} (t : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ t, 0 ≤ f i) :
    ∏ i ∈ t, (1 + f i) ≤ Real.exp (∑ i ∈ t, f i) := by
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i hi => ?_) (fun i _ => ?_)
  · linarith [hf i hi]
  · linarith [Real.add_one_le_exp (f i)]

private lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ 2 * x := by
  have h := Real.abs_exp_sub_one_le (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
  rw [abs_of_nonneg hx0] at h
  exact (le_abs_self _).trans h

/-- `1 + log (d T^2 P) ≤ 37 P`. -/
private lemma one_add_log_le (P d T : ℕ) (hP : 2 ≤ P) (hd : 1 ≤ d)
    (hdexp : (d : ℝ) ≤ Real.exp (33 * (P : ℝ))) (hT : T = 2 ^ P) :
    1 + Real.log ((d : ℝ) * (T : ℝ) ^ 2 * (P : ℝ)) ≤ 37 * (P : ℝ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hT0 : (T : ℝ) = 2 ^ P := by rw [hT]; norm_cast
  have hTpos : (0 : ℝ) < T := by rw [hT0]; positivity
  have hY : Real.log ((d : ℝ) * (T : ℝ) ^ 2 * (P : ℝ)) =
      Real.log d + 2 * ((P : ℝ) * Real.log 2) + Real.log P := by
    rw [Real.log_mul (mul_pos hd0 (pow_pos hTpos 2)).ne' hP0.ne',
      Real.log_mul hd0.ne' (pow_pos hTpos 2).ne', Real.log_pow, hT0, Real.log_pow]
    push_cast
    ring
  have h1 : Real.log d ≤ 33 * P := by
    calc Real.log d ≤ Real.log (Real.exp (33 * (P : ℝ))) := Real.log_le_log hd0 hdexp
      _ = 33 * P := Real.log_exp _
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_le_sub_one_of_pos hP0
  have h4 : (P : ℝ) * Real.log 2 ≤ P * 0.7 := by
    refine mul_le_mul_of_nonneg_left ?_ hP0.le
    linarith
  rw [hY]
  linarith

/-- The primes of `F`: big ones (`p > Y`) and those with `r ℓ ∣ p - 1` for a prime `ℓ ≤ P`. -/
private lemma sum_F_le (P : ℕ) (hP : 2 ≤ P) (Y : ℝ) (hY1 : 1 ≤ Y)
    (hlog : 1 + Real.log Y ≤ 37 * (P : ℝ)) (F : Finset ℕ)
    (hFcard : (F.card : ℝ) * (P : ℝ) ≤ Y) (hF2 : ∀ p ∈ F, 2 ≤ p) (r : ℕ → ℕ)
    (hr : ∀ ℓ, ℓ.Prime → ℓ ≤ P → P ^ 3 ≤ r ℓ)
    (hFsm : ∀ p ∈ F, (p : ℝ) ≤ Y → ∃ ℓ, ℓ.Prime ∧ ℓ ≤ P ∧ r ℓ ∣ p - 1)
    (hAP : ∀ (S : Finset ℕ) (R : ℕ) (Y : ℝ), 1 ≤ R → 1 ≤ Y →
      (∀ m ∈ S, 2 ≤ m ∧ (m : ℝ) ≤ Y ∧ R ∣ m - 1) →
      ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ≤ (1 + Real.log Y) / (R : ℝ)) :
    ∑ p ∈ F, (1 : ℝ) / (p : ℝ) ≤ 38 / (P : ℝ) := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hPne : (P : ℝ) ≠ 0 := hP0.ne'
  have hY0 : (0 : ℝ) < Y := by linarith
  have hbig : ∑ p ∈ F.filter (fun p : ℕ => Y < (p : ℝ)), (1 : ℝ) / (p : ℝ) ≤ 1 / (P : ℝ) := by
    calc ∑ p ∈ F.filter (fun p : ℕ => Y < (p : ℝ)), (1 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ F.filter (fun p : ℕ => Y < (p : ℝ)), (1 : ℝ) / Y := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          exact one_div_le_one_div_of_le hY0 (Finset.mem_filter.mp hp).2.le
      _ = ((F.filter (fun p : ℕ => Y < (p : ℝ))).card : ℝ) * (1 / Y) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (F.card : ℝ) * (1 / Y) := by
          refine mul_le_mul_of_nonneg_right ?_ (one_div_pos.mpr hY0).le
          exact_mod_cast Finset.card_filter_le _ _
      _ ≤ 1 / (P : ℝ) := by
          rw [mul_one_div, div_le_div_iff₀ hY0 hP0]
          linarith
  have hsmall : ∑ p ∈ F.filter (fun p : ℕ => ¬ Y < (p : ℝ)), (1 : ℝ) / (p : ℝ) ≤ 37 / (P : ℝ) := by
    have hcover : ∀ p ∈ F.filter (fun p : ℕ => ¬ Y < (p : ℝ)),
        ∃ ℓ ∈ (Finset.Icc 1 P).filter Nat.Prime, r ℓ ∣ p - 1 := by
      intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨ℓ, hℓ, hℓP, hdvd⟩ := hFsm p hp.1 (not_lt.mp hp.2)
      exact ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hℓ.one_lt.le, hℓP⟩, hℓ⟩, hdvd⟩
    calc ∑ p ∈ F.filter (fun p : ℕ => ¬ Y < (p : ℝ)), (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ F.filter (fun p : ℕ => ¬ Y < (p : ℝ)), ∑ ℓ ∈ (Finset.Icc 1 P).filter Nat.Prime,
            (if r ℓ ∣ p - 1 then (1 : ℝ) / (p : ℝ) else 0) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          obtain ⟨ℓ, hℓL, hℓdvd⟩ := hcover p hp
          have key : ∀ i ∈ (Finset.Icc 1 P).filter Nat.Prime,
              (0 : ℝ) ≤ (if r i ∣ p - 1 then (1 : ℝ) / (p : ℝ) else 0) := by
            intro i _
            split_ifs <;> positivity
          have hle := Finset.single_le_sum key hℓL
          rw [ite_eq_left hℓdvd] at hle
          exact hle
      _ = ∑ ℓ ∈ (Finset.Icc 1 P).filter Nat.Prime, ∑ p ∈ F.filter (fun p : ℕ => ¬ Y < (p : ℝ)),
            (if r ℓ ∣ p - 1 then (1 : ℝ) / (p : ℝ) else 0) := Finset.sum_comm
      _ = ∑ ℓ ∈ (Finset.Icc 1 P).filter Nat.Prime,
            ∑ p ∈ (F.filter (fun p : ℕ => ¬ Y < (p : ℝ))).filter (fun p => r ℓ ∣ p - 1),
              (1 : ℝ) / (p : ℝ) := by
          refine Finset.sum_congr rfl (fun ℓ _ => ?_)
          exact (Finset.sum_filter _ _).symm
      _ ≤ ∑ _ℓ ∈ (Finset.Icc 1 P).filter Nat.Prime, 37 / (P : ℝ) ^ 2 := by
          refine Finset.sum_le_sum (fun ℓ hℓ => ?_)
          rw [Finset.mem_filter, Finset.mem_Icc] at hℓ
          have hR : P ^ 3 ≤ r ℓ := hr ℓ hℓ.2 hℓ.1.2
          have hR1 : 1 ≤ r ℓ := le_trans (Nat.one_le_pow _ _ (by omega)) hR
          have hRR : (P : ℝ) ^ 3 ≤ (r ℓ : ℝ) := by exact_mod_cast hR
          calc ∑ p ∈ (F.filter (fun p : ℕ => ¬ Y < (p : ℝ))).filter (fun p => r ℓ ∣ p - 1),
                (1 : ℝ) / (p : ℝ)
              ≤ (1 + Real.log Y) / (r ℓ : ℝ) := by
                refine hAP _ _ _ hR1 hY1 (fun m hm => ?_)
                simp only [Finset.mem_filter] at hm
                exact ⟨hF2 m hm.1.1, not_lt.mp hm.1.2, hm.2⟩
            _ ≤ (37 * (P : ℝ)) / ((P : ℝ) ^ 3) :=
                div_le_div₀ (by positivity) hlog (pow_pos hP0 3) hRR
            _ = 37 / (P : ℝ) ^ 2 := by
                rw [div_eq_div_iff (pow_ne_zero 3 hPne) (pow_ne_zero 2 hPne)]
                ring
      _ = (((Finset.Icc 1 P).filter Nat.Prime).card : ℝ) * (37 / (P : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (P : ℝ) * (37 / (P : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hc : ((Finset.Icc 1 P).filter Nat.Prime).card ≤ P := by
            calc ((Finset.Icc 1 P).filter Nat.Prime).card ≤ (Finset.Icc 1 P).card :=
                  Finset.card_filter_le _ _
              _ = P := by simp
          exact_mod_cast hc
      _ = 37 / (P : ℝ) := by
          rw [← mul_div_assoc, div_eq_div_iff (pow_ne_zero 2 hPne) hPne]
          ring
  calc ∑ p ∈ F, (1 : ℝ) / (p : ℝ)
      = ∑ p ∈ F.filter (fun p : ℕ => Y < (p : ℝ)), (1 : ℝ) / (p : ℝ)
        + ∑ p ∈ F.filter (fun p : ℕ => ¬ Y < (p : ℝ)), (1 : ℝ) / (p : ℝ) :=
        (Finset.sum_filter_add_sum_filter_not F _ _).symm
    _ ≤ 1 / (P : ℝ) + 37 / (P : ℝ) := add_le_add hbig hsmall
    _ = 38 / (P : ℝ) := by ring

/-- The rough part: classes of primes grouped by a witness prime `ℓ = w p > P`. -/
private lemma rough_le (A : ℝ) (hA : 0 < A) (P : ℕ) (hP : 2 ≤ P) (Y : ℝ) (hY1 : 1 ≤ Y)
    (hlog : 1 + Real.log Y ≤ 37 * (P : ℝ)) (R : Finset ℕ) (w : ℕ → ℕ)
    (hR : ∀ p ∈ R, 2 ≤ p ∧ (p : ℝ) ≤ Y ∧ (w p).Prime ∧ P < w p ∧ w p ∣ p - 1)
    (Z : ℝ) (hZ : 1 ≤ Z) (cQ : ℕ) (hcQ : 37 * A * Z ≤ (cQ : ℝ))
    (hAP : ∀ (S : Finset ℕ) (R : ℕ) (Y : ℝ), 1 ≤ R → 1 ≤ Y →
      (∀ m ∈ S, 2 ≤ m ∧ (m : ℝ) ≤ Y ∧ R ∣ m - 1) →
      ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ≤ (1 + Real.log Y) / (R : ℝ))
    (hwin : ∀ (P Q : ℕ) (S : Finset ℕ), 2 ≤ P → (∀ ℓ ∈ S, ℓ.Prime ∧ P < ℓ ∧ ℓ ≤ Q) →
      ∑ ℓ ∈ S, (1 : ℝ) / (ℓ : ℝ) ≤ Real.log 4 * (Q : ℝ) / ((P : ℝ) * Real.log (P : ℝ)))
    (hsq : ∀ (Q : ℕ) (S : Finset ℕ), 1 ≤ Q → (∀ ℓ ∈ S, Q < ℓ) →
      ∑ ℓ ∈ S, (1 : ℝ) / (ℓ : ℝ) ^ 2 ≤ 1 / (Q : ℝ)) :
    ∏ ℓ ∈ R.image w,
        (1 + ((∏ p ∈ R.filter (fun p => w p = ℓ), (1 + A / (p : ℝ))) - 1) / (ℓ : ℝ))
      ≤ Real.exp (Real.exp (37 * A) * Real.log 4 * (cQ : ℝ) / Real.log (P : ℝ) + 2 / Z) := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hPne : (P : ℝ) ≠ 0 := hP0.ne'
  have hA37 : (0 : ℝ) ≤ 37 * A := by linarith
  have hI : ∀ ℓ ∈ R.image w, ℓ.Prime ∧ P < ℓ := by
    intro ℓ hℓ
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hℓ
    exact ⟨(hR p hp).2.2.1, (hR p hp).2.2.2.1⟩
  have hG : ∀ ℓ ∈ R.image w, ∏ p ∈ R.filter (fun p => w p = ℓ), (1 + A / (p : ℝ))
      ≤ Real.exp (37 * A * (P : ℝ) / (ℓ : ℝ)) := by
    intro ℓ hℓ
    have hℓ1 : 1 ≤ ℓ := (hI ℓ hℓ).1.one_lt.le
    have hsum : ∑ p ∈ R.filter (fun p => w p = ℓ), (1 : ℝ) / (p : ℝ)
        ≤ 37 * (P : ℝ) / (ℓ : ℝ) := by
      calc ∑ p ∈ R.filter (fun p => w p = ℓ), (1 : ℝ) / (p : ℝ)
          ≤ (1 + Real.log Y) / (ℓ : ℝ) := by
            refine hAP _ ℓ Y hℓ1 hY1 (fun m hm => ?_)
            obtain ⟨hmR, hmw⟩ := Finset.mem_filter.mp hm
            obtain ⟨h2, hmY, -, -, hdvd⟩ := hR m hmR
            refine ⟨h2, hmY, ?_⟩
            rw [← hmw]
            exact hdvd
        _ ≤ 37 * (P : ℝ) / (ℓ : ℝ) := div_le_div_of_nonneg_right hlog (Nat.cast_nonneg _)
    calc ∏ p ∈ R.filter (fun p => w p = ℓ), (1 + A / (p : ℝ))
        ≤ Real.exp (∑ p ∈ R.filter (fun p => w p = ℓ), A / (p : ℝ)) :=
          prod_one_add_le_exp _ _ (fun p _ => div_nonneg hA.le (Nat.cast_nonneg _))
      _ ≤ Real.exp (37 * A * (P : ℝ) / (ℓ : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          calc ∑ p ∈ R.filter (fun p => w p = ℓ), A / (p : ℝ)
              = A * ∑ p ∈ R.filter (fun p => w p = ℓ), (1 : ℝ) / (p : ℝ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun p _ => ?_)
                ring
            _ ≤ A * (37 * (P : ℝ) / (ℓ : ℝ)) := mul_le_mul_of_nonneg_left hsum hA.le
            _ = 37 * A * (P : ℝ) / (ℓ : ℝ) := by ring
  have hG1 : ∀ ℓ, 1 ≤ ∏ p ∈ R.filter (fun p => w p = ℓ), (1 + A / (p : ℝ)) := by
    intro ℓ
    refine Finset.one_le_prod₀ (fun p _ => ?_)
    have : 0 ≤ A / (p : ℝ) := div_nonneg hA.le (Nat.cast_nonneg _)
    linarith
  have hprod : ∏ ℓ ∈ R.image w,
        (1 + ((∏ p ∈ R.filter (fun p => w p = ℓ), (1 + A / (p : ℝ))) - 1) / (ℓ : ℝ))
      ≤ Real.exp (∑ ℓ ∈ R.image w, (Real.exp (37 * A * (P : ℝ) / (ℓ : ℝ)) - 1) / (ℓ : ℝ)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun ℓ _ => ?_) (fun ℓ hℓ => ?_)
    · have h1 := hG1 ℓ
      have : 0 ≤ ((∏ p ∈ R.filter (fun p => w p = ℓ), (1 + A / (p : ℝ))) - 1) / (ℓ : ℝ) :=
        div_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith
    · have h1 := hG ℓ hℓ
      have h2 := Real.add_one_le_exp ((Real.exp (37 * A * (P : ℝ) / (ℓ : ℝ)) - 1) / (ℓ : ℝ))
      have h3 : ((∏ p ∈ R.filter (fun p => w p = ℓ), (1 + A / (p : ℝ))) - 1) / (ℓ : ℝ)
          ≤ (Real.exp (37 * A * (P : ℝ) / (ℓ : ℝ)) - 1) / (ℓ : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      linarith
  have hZ0 : 0 < Z := by linarith
  have hcQ0 : (0 : ℝ) < cQ := by
    have : 0 < 37 * A * Z := mul_pos (mul_pos (by norm_num) hA) hZ0
    linarith
  have hcQ1 : 1 ≤ cQ := by
    have : 0 < cQ := by exact_mod_cast hcQ0
    omega
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℕ, Q = cQ * P := ⟨_, rfl⟩
  have hQR : (Q : ℝ) = (cQ : ℝ) * (P : ℝ) := by rw [hQdef, Nat.cast_mul]
  have hQ1 : 1 ≤ Q := by
    rw [hQdef]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hlogP : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have h37 : 37 * A ≤ (cQ : ℝ) := by
    have := mul_le_mul_of_nonneg_left hZ hA37
    linarith
  have hwinpart : ∑ ℓ ∈ (R.image w).filter (fun ℓ => ℓ ≤ Q),
      (Real.exp (37 * A * (P : ℝ) / (ℓ : ℝ)) - 1) / (ℓ : ℝ)
      ≤ Real.exp (37 * A) * Real.log 4 * (cQ : ℝ) / Real.log (P : ℝ) := by
    calc ∑ ℓ ∈ (R.image w).filter (fun ℓ => ℓ ≤ Q),
          (Real.exp (37 * A * (P : ℝ) / (ℓ : ℝ)) - 1) / (ℓ : ℝ)
        ≤ ∑ ℓ ∈ (R.image w).filter (fun ℓ => ℓ ≤ Q),
            Real.exp (37 * A) * ((1 : ℝ) / (ℓ : ℝ)) := by
          refine Finset.sum_le_sum (fun ℓ hℓ => ?_)
          obtain ⟨hℓp, hPℓ⟩ := hI ℓ (Finset.mem_filter.mp hℓ).1
          have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓp.pos
          have hPℓ' : (P : ℝ) ≤ ℓ := by exact_mod_cast hPℓ.le
          have hx : 37 * A * (P : ℝ) / (ℓ : ℝ) ≤ 37 * A := by
            rw [div_le_iff₀ hℓ0]
            exact mul_le_mul_of_nonneg_left hPℓ' hA37
          have hexp := Real.exp_le_exp.mpr hx
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (by linarith) hℓ0.le
      _ = Real.exp (37 * A) *
            ∑ ℓ ∈ (R.image w).filter (fun ℓ => ℓ ≤ Q), (1 : ℝ) / (ℓ : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ Real.exp (37 * A) * (Real.log 4 * (Q : ℝ) / ((P : ℝ) * Real.log (P : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          refine hwin P Q _ hP (fun ℓ hℓ => ?_)
          have hℓ' := Finset.mem_filter.mp hℓ
          exact ⟨(hI ℓ hℓ'.1).1, (hI ℓ hℓ'.1).2, hℓ'.2⟩
      _ = Real.exp (37 * A) * Real.log 4 * (cQ : ℝ) / Real.log (P : ℝ) := by
          rw [hQR, mul_div_assoc', div_eq_div_iff (mul_ne_zero hPne hlogP.ne') hlogP.ne']
          ring
  have htailpart : ∑ ℓ ∈ (R.image w).filter (fun ℓ => ¬ ℓ ≤ Q),
      (Real.exp (37 * A * (P : ℝ) / (ℓ : ℝ)) - 1) / (ℓ : ℝ) ≤ 2 / Z := by
    calc ∑ ℓ ∈ (R.image w).filter (fun ℓ => ¬ ℓ ≤ Q),
          (Real.exp (37 * A * (P : ℝ) / (ℓ : ℝ)) - 1) / (ℓ : ℝ)
        ≤ ∑ ℓ ∈ (R.image w).filter (fun ℓ => ¬ ℓ ≤ Q),
            74 * A * (P : ℝ) * ((1 : ℝ) / (ℓ : ℝ) ^ 2) := by
          refine Finset.sum_le_sum (fun ℓ hℓ => ?_)
          have hQℓ : (Q : ℝ) < ℓ := by exact_mod_cast not_le.mp (Finset.mem_filter.mp hℓ).2
          have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ1
          have hℓ0 : (0 : ℝ) < ℓ := by linarith
          have hx0 : 0 ≤ 37 * A * (P : ℝ) / (ℓ : ℝ) :=
            div_nonneg (mul_nonneg hA37 hP0.le) hℓ0.le
          have hx1 : 37 * A * (P : ℝ) / (ℓ : ℝ) ≤ 1 := by
            rw [div_le_one₀ hℓ0]
            have h1 : 37 * A * (P : ℝ) ≤ (cQ : ℝ) * (P : ℝ) :=
              mul_le_mul_of_nonneg_right h37 hP0.le
            linarith
          have h2 := exp_sub_one_le_two_mul hx0 hx1
          calc (Real.exp (37 * A * (P : ℝ) / (ℓ : ℝ)) - 1) / (ℓ : ℝ)
              ≤ (2 * (37 * A * (P : ℝ) / (ℓ : ℝ))) / (ℓ : ℝ) :=
                div_le_div_of_nonneg_right h2 hℓ0.le
            _ = 74 * A * (P : ℝ) * ((1 : ℝ) / (ℓ : ℝ) ^ 2) := by
                field_simp
                ring
      _ = 74 * A * (P : ℝ) *
            ∑ ℓ ∈ (R.image w).filter (fun ℓ => ¬ ℓ ≤ Q), (1 : ℝ) / (ℓ : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ 74 * A * (P : ℝ) * (1 / (Q : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by linarith) hP0.le)
          exact hsq Q _ hQ1 (fun ℓ hℓ => not_le.mp (Finset.mem_filter.mp hℓ).2)
      _ = 74 * A / (cQ : ℝ) := by
          rw [hQR, mul_one_div, div_eq_div_iff (mul_ne_zero hcQ0.ne' hPne) hcQ0.ne']
          ring
      _ ≤ 2 / Z := by
          rw [div_le_div_iff₀ hcQ0 hZ0]
          linarith
  calc ∏ ℓ ∈ R.image w,
        (1 + ((∏ p ∈ R.filter (fun p => w p = ℓ), (1 + A / (p : ℝ))) - 1) / (ℓ : ℝ))
      ≤ Real.exp (∑ ℓ ∈ R.image w, (Real.exp (37 * A * (P : ℝ) / (ℓ : ℝ)) - 1) / (ℓ : ℝ)) :=
        hprod
    _ ≤ Real.exp (Real.exp (37 * A) * Real.log 4 * (cQ : ℝ) / Real.log (P : ℝ) + 2 / Z) := by
        refine Real.exp_le_exp.mpr ?_
        rw [← Finset.sum_filter_add_sum_filter_not (R.image w) (fun ℓ => ℓ ≤ Q)]
        exact add_le_add hwinpart htailpart

theorem head_rhs_le (A : ℝ) (hA : 0 < A) (P d T : ℕ) (hP : 2 ≤ P) (hd : 1 ≤ d)
    (hdexp : (d : ℝ) ≤ Real.exp (33 * (P : ℝ))) (hT : T = 2 ^ P)
    (s : Finset ℕ) (n : ℕ → ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 2 ≤ n p)
    (hcard : s.card ≤ d * T ^ 2)
    (hfac : ∀ p ∈ s, ∀ ℓ, ℓ.Prime → ℓ ∣ n p → ℓ ^ (d.factorization ℓ + 1) ∣ p - 1)
    (hbig : ∀ ℓ, ℓ.Prime → ℓ ≤ P → P ^ 3 ≤ ℓ ^ (d.factorization ℓ + 1))
    (Z : ℝ) (hZ : 1 ≤ Z) (cQ : ℕ) (hcQ : 37 * A * Z ≤ (cQ : ℝ))
    (hAP : ∀ (S : Finset ℕ) (R : ℕ) (Y : ℝ), 1 ≤ R → 1 ≤ Y →
      (∀ m ∈ S, 2 ≤ m ∧ (m : ℝ) ≤ Y ∧ R ∣ m - 1) →
      ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ≤ (1 + Real.log Y) / (R : ℝ))
    (hwin : ∀ (P Q : ℕ) (S : Finset ℕ), 2 ≤ P → (∀ ℓ ∈ S, ℓ.Prime ∧ P < ℓ ∧ ℓ ≤ Q) →
      ∑ ℓ ∈ S, (1 : ℝ) / (ℓ : ℝ) ≤ Real.log 4 * (Q : ℝ) / ((P : ℝ) * Real.log (P : ℝ)))
    (hsq : ∀ (Q : ℕ) (S : Finset ℕ), 1 ≤ Q → (∀ ℓ ∈ S, Q < ℓ) →
      ∑ ℓ ∈ S, (1 : ℝ) / (ℓ : ℝ) ^ 2 ≤ 1 / (Q : ℝ)) :
    (∏ p ∈ headF P d T s n, (1 + A / (p : ℝ))) *
      ∏ ℓ ∈ (s \ headF P d T s n).image (fun p => wit P (n p)),
        (1 + ((∏ p ∈ (s \ headF P d T s n).filter (fun p => wit P (n p) = ℓ),
          (1 + A / (p : ℝ))) - 1) / (ℓ : ℝ))
      ≤ Real.exp (38 * A / (P : ℝ) + Real.exp (37 * A) * Real.log 4 * (cQ : ℝ) / Real.log (P : ℝ)
          + 2 / Z) := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hT1 : 1 ≤ T := by rw [hT]; exact Nat.one_le_two_pow
  have hlog := one_add_log_le P d T hP hd hdexp hT
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hT2 : (1 : ℝ) ≤ (T : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hT1)
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast (by omega : 1 ≤ P)
  have hdT : (1 : ℝ) ≤ (d : ℝ) * (T : ℝ) ^ 2 := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (d : ℝ) * (T : ℝ) ^ 2 := mul_le_mul hd1 hT2 zero_le_one (by linarith)
  have hY1 : (1 : ℝ) ≤ (d : ℝ) * (T : ℝ) ^ 2 * (P : ℝ) := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (d : ℝ) * (T : ℝ) ^ 2 * (P : ℝ) := mul_le_mul hdT hP1 zero_le_one (by linarith)
  have hFsum : ∑ p ∈ headF P d T s n, (1 : ℝ) / (p : ℝ) ≤ 38 / (P : ℝ) := by
    refine sum_F_le P hP _ hY1 hlog (headF P d T s n) ?_ ?_
      (fun ℓ => ℓ ^ (d.factorization ℓ + 1)) hbig ?_ hAP
    · have hc : (headF P d T s n).card ≤ d * T ^ 2 :=
        (Finset.card_le_card (headF_subset P d T s n)).trans hcard
      have hc' : ((headF P d T s n).card : ℝ) ≤ (d : ℝ) * (T : ℝ) ^ 2 := by exact_mod_cast hc
      exact mul_le_mul_of_nonneg_right hc' hP0.le
    · intro p hp
      exact (hs p (headF_subset P d T s n hp)).1.two_le
    · intro p hp hpY
      rw [mem_headF] at hp
      obtain ⟨hps, hpF⟩ := hp
      have hn1 : n p ≠ 1 := by
        have := (hs p hps).2
        omega
      obtain ⟨ℓ, hℓ, hℓn⟩ := Nat.exists_prime_and_dvd hn1
      have hℓP : ℓ ≤ P := by
        by_contra hlt
        rcases hpF with h | h
        · exact absurd hpY (not_le.mpr h)
        · exact h ⟨ℓ, hℓ, by omega, hℓn⟩
      exact ⟨ℓ, hℓ, hℓP, hfac p hps ℓ hℓ hℓn⟩
  have hFprod : ∏ p ∈ headF P d T s n, (1 + A / (p : ℝ)) ≤ Real.exp (38 * A / (P : ℝ)) := by
    calc ∏ p ∈ headF P d T s n, (1 + A / (p : ℝ))
        ≤ Real.exp (∑ p ∈ headF P d T s n, A / (p : ℝ)) :=
          prod_one_add_le_exp _ _ (fun p _ => div_nonneg hA.le (Nat.cast_nonneg _))
      _ ≤ Real.exp (38 * A / (P : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          calc ∑ p ∈ headF P d T s n, A / (p : ℝ)
              = A * ∑ p ∈ headF P d T s n, (1 : ℝ) / (p : ℝ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun p _ => ?_)
                ring
            _ ≤ A * (38 / (P : ℝ)) := mul_le_mul_of_nonneg_left hFsum hA.le
            _ = 38 * A / (P : ℝ) := by ring
  have hRprop : ∀ p ∈ s \ headF P d T s n, 2 ≤ p ∧
      (p : ℝ) ≤ (d : ℝ) * (T : ℝ) ^ 2 * (P : ℝ) ∧
      (wit P (n p)).Prime ∧ P < wit P (n p) ∧ wit P (n p) ∣ p - 1 := by
    intro p hp
    obtain ⟨hps, hpY, -⟩ := mem_sdiff_headF hp
    obtain ⟨hw1, hw2, hw3⟩ := wit_spec_of_mem P d T s n hp
    refine ⟨(hs p hps).1.two_le, hpY, hw1, hw2, ?_⟩
    exact (dvd_pow_self _ (Nat.succ_ne_zero _)).trans (hfac p hps _ hw1 hw3)
  have hrough := rough_le A hA P hP _ hY1 hlog (s \ headF P d T s n) (fun p => wit P (n p))
    hRprop Z hZ cQ hcQ hAP hwin hsq
  have hnonneg : 0 ≤ ∏ ℓ ∈ (s \ headF P d T s n).image (fun p => wit P (n p)),
      (1 + ((∏ p ∈ (s \ headF P d T s n).filter (fun p => wit P (n p) = ℓ),
        (1 + A / (p : ℝ))) - 1) / (ℓ : ℝ)) := by
    refine Finset.prod_nonneg (fun ℓ _ => ?_)
    have h1 : 1 ≤ ∏ p ∈ (s \ headF P d T s n).filter (fun p => wit P (n p) = ℓ),
        (1 + A / (p : ℝ)) := by
      refine Finset.one_le_prod₀ (fun p _ => ?_)
      have : 0 ≤ A / (p : ℝ) := div_nonneg hA.le (Nat.cast_nonneg _)
      linarith
    have : 0 ≤ ((∏ p ∈ (s \ headF P d T s n).filter (fun p => wit P (n p) = ℓ),
        (1 + A / (p : ℝ))) - 1) / (ℓ : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg _)
    linarith
  calc (∏ p ∈ headF P d T s n, (1 + A / (p : ℝ))) *
        ∏ ℓ ∈ (s \ headF P d T s n).image (fun p => wit P (n p)),
          (1 + ((∏ p ∈ (s \ headF P d T s n).filter (fun p => wit P (n p) = ℓ),
            (1 + A / (p : ℝ))) - 1) / (ℓ : ℝ))
      ≤ Real.exp (38 * A / (P : ℝ)) *
          Real.exp (Real.exp (37 * A) * Real.log 4 * (cQ : ℝ) / Real.log (P : ℝ) + 2 / Z) :=
        mul_le_mul hFprod hrough hnonneg (Real.exp_pos _).le
    _ = Real.exp (38 * A / (P : ℝ) + Real.exp (37 * A) * Real.log 4 * (cQ : ℝ) /
          Real.log (P : ℝ) + 2 / Z) := by
        rw [← Real.exp_add]
        congr 1
        ring

end OrderTail

end

/- OrderTailParam -/
section

/-!
# Order-tail parameters

This module defines two auxiliary parameters of the order-tail argument and proves their basic
arithmetic properties.

* `OrderTail.dpar P = lcm (1, ..., P) ^ 6`. It is positive, its `ℓ`-adic valuation is large for
  every prime `ℓ ≤ P` (`dpar_big`), it satisfies `dpar P ≤ exp (33 P)` (Chebyshev's bound on
  `ψ`), and every odd prime `p ≤ P` divides `2 ^ dpar P - 1` (Fermat's little theorem).
* `OrderTail.Mpar d = 2 * rad (2 ^ d - 1)`. It is positive and even, it is squarefree for
  `d ≥ 1`, and its odd prime divisors are exactly the prime divisors of `2 ^ d - 1`.
* `OrderTail.card_le_of_dvd_two_pow`: a finite set of primes, each dividing some `2 ^ (d h) - 1`
  with `1 ≤ h ≤ N`, has at most `d N ^ 2` elements.

The proofs only use Mathlib, in particular `Nat.lcmUpto`, `Nat.factorization_lcmUpto`,
`Chebyshev.psi_eq_log_lcmUpto` and `Chebyshev.psi_le_const_mul_self` from
`Mathlib.NumberTheory.Chebyshev`.
-/

namespace OrderTail

/-- `dpar P = lcm (1, ..., P) ^ 6`. -/
def dpar (P : ℕ) : ℕ := (Finset.Icc 1 P).lcm id ^ 6

namespace Param

theorem dpar_eq (P : ℕ) : dpar P = Nat.lcmUpto P ^ 6 := rfl

theorem prod_primeFactors_pos (n : ℕ) : 0 < ∏ p ∈ n.primeFactors, p :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem two_le_two_pow {k : ℕ} (hk : 1 ≤ k) : 2 ≤ 2 ^ k := by
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk

theorem not_two_dvd_two_pow_sub_one {d : ℕ} (hd : 1 ≤ d) : ¬ 2 ∣ 2 ^ d - 1 := by
  have h1 : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
  have h2 : 2 ≤ 2 ^ d := two_le_two_pow hd
  omega

end Param

open Param

theorem dpar_pos (P : ℕ) : 0 < dpar P := by
  rw [dpar_eq]
  exact pow_pos (Nat.lcmUpto_pos P) 6

theorem dpar_big (P : ℕ) : ∀ ℓ, ℓ.Prime → ℓ ≤ P → P ^ 3 ≤ ℓ ^ ((dpar P).factorization ℓ + 1) := by
  intro ℓ hℓ hℓP
  have hfac : (dpar P).factorization ℓ = 6 * Nat.log ℓ P := by
    rw [dpar_eq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_lcmUpto P hℓ]
  have ha : 0 < Nat.log ℓ P := Nat.log_pos hℓ.one_lt hℓP
  have hlt : P < ℓ ^ (Nat.log ℓ P + 1) := Nat.lt_pow_succ_log_self hℓ.one_lt P
  rw [hfac]
  calc P ^ 3 ≤ (ℓ ^ (Nat.log ℓ P + 1)) ^ 3 := Nat.pow_le_pow_left hlt.le 3
    _ = ℓ ^ (3 * Nat.log ℓ P + 3) := by ring
    _ ≤ ℓ ^ (6 * Nat.log ℓ P + 1) := Nat.pow_le_pow_right hℓ.pos (by omega)

theorem dpar_le_exp (P : ℕ) : (dpar P : ℝ) ≤ Real.exp (33 * (P : ℝ)) := by
  have hpos : (0 : ℝ) < (dpar P : ℝ) := by exact_mod_cast dpar_pos P
  rw [← Real.log_le_iff_le_exp hpos, dpar_eq, Nat.cast_pow, Real.log_pow,
    ← Chebyshev.psi_eq_log_lcmUpto]
  have hpsi : Chebyshev.psi (P : ℝ) ≤ (Real.log 4 + 4) * (P : ℝ) :=
    Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg P)
  have hlog4 : Real.log 4 < 3 / 2 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have h2 := Real.log_two_lt_d9
    rw [h4]
    norm_num at h2
    linarith
  have hP : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr hlog4.le) hP]

theorem dvd_two_pow_dpar_sub_one {P p : ℕ} (hp : p.Prime) (hpP : p ≤ P) (hp2 : p ≠ 2) :
    p ∣ 2 ^ dpar P - 1 := by
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
  have hferm : 2 ^ (p - 1) ≡ 1 [MOD p] := by
    have := Nat.ModEq.pow_totient hcop
    rwa [Nat.totient_prime hp] at this
  have hmem : p - 1 ∈ Finset.Icc 1 P := by
    have := hp.two_le
    rw [Finset.mem_Icc]
    omega
  have hdvd : p - 1 ∣ dpar P := by
    have h1 : p - 1 ∣ Nat.lcmUpto P := Finset.dvd_lcm (f := id) hmem
    rw [dpar_eq]
    exact h1.trans (dvd_pow_self _ (by norm_num))
  obtain ⟨k, hk⟩ := hdvd
  have hmod : 2 ^ dpar P ≡ 1 [MOD p] := by
    have := hferm.pow k
    rwa [one_pow, ← pow_mul, ← hk] at this
  exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp hmod.symm

/-- `Mpar d` is twice the product of the distinct prime factors of `2 ^ d - 1`. -/
def Mpar (d : ℕ) : ℕ := 2 * ∏ p ∈ (2 ^ d - 1).primeFactors, p

theorem Mpar_pos (d : ℕ) : 0 < Mpar d :=
  Nat.mul_pos two_pos (prod_primeFactors_pos _)

theorem Mpar_squarefree {d : ℕ} (hd : 1 ≤ d) : Squarefree (Mpar d) := by
  unfold Mpar
  rw [Nat.squarefree_mul_iff]
  refine ⟨?_, Nat.squarefree_two, Nat.squarefree_prod_primeFactors _⟩
  apply Nat.Coprime.prod_right
  intro q hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  rw [Nat.coprime_primes Nat.prime_two hqp]
  intro h2q
  rw [← h2q] at hq
  exact not_two_dvd_two_pow_sub_one hd (Nat.dvd_of_mem_primeFactors hq)

theorem two_dvd_Mpar (d : ℕ) : 2 ∣ Mpar d :=
  dvd_mul_right 2 _

theorem dvd_Mpar {d p : ℕ} (hd : 1 ≤ d) (hp : p.Prime) (hpd : p ∣ 2 ^ d - 1) : p ∣ Mpar d := by
  have hne : 2 ^ d - 1 ≠ 0 := by
    have := two_le_two_pow hd
    omega
  have hmem : p ∈ (2 ^ d - 1).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hne⟩
  exact (Finset.dvd_prod_of_mem (fun q => q) hmem).mul_left 2

theorem dvd_of_dvd_Mpar {d p : ℕ} (hp : p.Prime) (hpM : p ∣ Mpar d) (hp2 : p ≠ 2) :
    p ∣ 2 ^ d - 1 := by
  unfold Mpar at hpM
  rcases (Nat.Prime.dvd_mul hp).mp hpM with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h) hp2
  · obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd h
    have hqp := Nat.prime_of_mem_primeFactors hq
    rw [(Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq]
    exact Nat.dvd_of_mem_primeFactors hq

theorem card_le_of_dvd_two_pow (d N : ℕ) (S : Finset ℕ) (hd : 1 ≤ d)
    (hS : ∀ p ∈ S, p.Prime ∧ ∃ h, 1 ≤ h ∧ h ≤ N ∧ p ∣ 2 ^ (d * h) - 1) :
    S.card ≤ d * N ^ 2 := by
  have hBpos : 0 < ∏ h ∈ Finset.Icc 1 N, (2 ^ (d * h) - 1) := by
    apply Finset.prod_pos
    intro h hh
    have h1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have := two_le_two_pow (Nat.mul_pos hd h1)
    omega
  have hdvd : ∏ p ∈ S, p ∣ ∏ h ∈ Finset.Icc 1 N, (2 ^ (d * h) - 1) := by
    apply Finset.prod_primes_dvd
    · intro a ha
      exact (hS a ha).1.prime
    · intro a ha
      obtain ⟨h, h1, hN, hdiv⟩ := (hS a ha).2
      exact hdiv.trans
        (Finset.dvd_prod_of_mem (fun h => 2 ^ (d * h) - 1) (Finset.mem_Icc.mpr ⟨h1, hN⟩))
  have h1 : 2 ^ S.card ≤ ∏ p ∈ S, p :=
    Finset.pow_card_le_prod S (fun p => p) 2 (fun p hp => (hS p hp).1.two_le)
  have h2 : ∏ p ∈ S, p ≤ ∏ h ∈ Finset.Icc 1 N, (2 ^ (d * h) - 1) := Nat.le_of_dvd hBpos hdvd
  have hsum : ∑ h ∈ Finset.Icc 1 N, d * h ≤ d * N ^ 2 := by
    calc ∑ h ∈ Finset.Icc 1 N, d * h ≤ ∑ _h ∈ Finset.Icc 1 N, d * N :=
          Finset.sum_le_sum fun h hh => Nat.mul_le_mul_left d (Finset.mem_Icc.mp hh).2
      _ = N * (d * N) := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
      _ = d * N ^ 2 := by ring
  have h3 : ∏ h ∈ Finset.Icc 1 N, (2 ^ (d * h) - 1) ≤ 2 ^ (d * N ^ 2) := by
    calc ∏ h ∈ Finset.Icc 1 N, (2 ^ (d * h) - 1) ≤ ∏ h ∈ Finset.Icc 1 N, 2 ^ (d * h) :=
          Finset.prod_le_prod fun h _ => Nat.sub_le _ _
      _ = 2 ^ (∑ h ∈ Finset.Icc 1 N, d * h) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ 2 ^ (d * N ^ 2) := Nat.pow_le_pow_right (by norm_num) hsum
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp (h1.trans (h2.trans h3))

end OrderTail

end

/- OrderTailTail -/
section

/-!
# Dyadic tail of the order sum, and the final choice of the parameter `P`

This module proves the tail estimate and the final parameter choice of the `OrderTail`
argument. Put `T k = 2 ^ (P * 2 ^ k)`. It proves:

* `OrderTail.tail_sum_le`: the dyadic tail sum
  `∑_{k < K} (∏_{p ∈ s, n p ≤ T (k + 1)} (1 + A / p)) / T k` is at most
  `2 * exp (6 A + 4 A log (52 P) - P log 2)`, when `4 A + 1 ≤ P` and `d ≤ exp (33 P)`.
  The counting bound `card ≤ d N ^ 2` and the Mertens-type bound `∑ 1 / p ≤ 6 + 4 log K`
  (for at most `2 ^ K` primes) enter as hypotheses.
* `OrderTail.eventually_small`: for all large `P`, the head error `38 A / P + c / log P` and the
  tail bound `2 * exp (6 A + 4 A log (52 P) - P log 2)` are both at most `ε`.

Proof of the tail bound: the `k`-th set has at most `d T (k + 1) ^ 2 ≤ 2 ^ (52 P 2 ^ k)`
elements, so its reciprocal sum is at most `6 + 4 log (52 P) + 4 k log 2`. With
`1 + x ≤ exp x` and `T k ≥ 2 ^ (P (k + 1))`, the `k`-th term is at most
`exp (6 A + 4 A log (52 P) - P log 2) * (1 / 2) ^ k`. The geometric sum gives the factor `2`.

The argument is streamlined from the tail estimate of `scouts/round29/torus/alias.md` §2.
-/

namespace OrderTail

namespace Tail

/-- `2 ^ m = exp (m log 2)` in `ℝ`. -/
theorem two_pow_eq_exp (m : ℕ) : (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- `exp (B - k log 2) = exp B * (1 / 2) ^ k`. -/
theorem exp_sub_mul_log_two (B : ℝ) (k : ℕ) :
    Real.exp (B - (k : ℝ) * Real.log 2) = Real.exp B * (1 / 2) ^ k := by
  rw [Real.exp_sub, ← two_pow_eq_exp k, one_div_pow, mul_one_div]

/-- `d ≤ exp (33 P)` implies `d ≤ 2 ^ (48 P)`, since `33 < 48 log 2`. -/
theorem d_le (P d : ℕ) (hdexp : (d : ℝ) ≤ Real.exp (33 * (P : ℝ))) : d ≤ 2 ^ (48 * P) := by
  have h1 : Real.exp (33 * (P : ℝ)) ≤ ((2 ^ (48 * P) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, two_pow_eq_exp, Real.exp_le_exp]
    have hl := Real.log_two_gt_d9
    have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg P
    push_cast
    nlinarith [mul_nonneg hP (by linarith : (0 : ℝ) ≤ Real.log 2 - 0.6931471803)]
  exact Nat.cast_le.mp (hdexp.trans h1)

/-- `d * (2 ^ (P * 2 ^ (k + 1))) ^ 2 ≤ 2 ^ (52 P 2 ^ k)` when `d ≤ 2 ^ (48 P)`. -/
theorem card_le (P d k c : ℕ) (hd48 : d ≤ 2 ^ (48 * P))
    (hc : c ≤ d * (2 ^ (P * 2 ^ (k + 1))) ^ 2) : c ≤ 2 ^ (52 * P * 2 ^ k) := by
  have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  calc c ≤ d * (2 ^ (P * 2 ^ (k + 1))) ^ 2 := hc
    _ ≤ 2 ^ (48 * P) * (2 ^ (P * 2 ^ (k + 1))) ^ 2 := Nat.mul_le_mul_right _ hd48
    _ = 2 ^ (48 * P + 4 * P * 2 ^ k) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    _ ≤ 2 ^ (52 * P * 2 ^ k) := by
      apply Nat.pow_le_pow_right (by norm_num)
      nlinarith [Nat.mul_le_mul_left (48 * P) hk]

/-- `log (52 P 2 ^ k) = log (52 P) + k log 2`. -/
theorem log_K (P k : ℕ) (hP : 1 ≤ P) :
    Real.log ((52 * P * 2 ^ k : ℕ) : ℝ) = Real.log (52 * (P : ℝ)) + (k : ℝ) * Real.log 2 := by
  have hP' : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have h52 : (52 : ℝ) * (P : ℝ) ≠ 0 := (mul_pos (by norm_num) hP').ne'
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  push_cast
  rw [Real.log_mul h52 h2k, Real.log_pow]

/-- `∏ (1 + A / p) ≤ exp (A ∑ 1 / p)`. -/
theorem prod_le_exp (A : ℝ) (hA : 0 ≤ A) (S : Finset ℕ) :
    ∏ p ∈ S, (1 + A / (p : ℝ)) ≤ Real.exp (A * ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) := by
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro p _
    have : 0 ≤ A / (p : ℝ) := div_nonneg hA (Nat.cast_nonneg p)
    linarith
  · intro p _
    rw [mul_one_div]
    have := Real.add_one_le_exp (A / (p : ℝ))
    linarith

/-- The bound for the `k`-th term of the tail sum. -/
theorem term_le (A : ℝ) (hA : 0 < A) (P : ℕ) (hPA : 4 * A + 1 ≤ (P : ℝ)) (k : ℕ)
    (S : Finset ℕ)
    (hsum : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤
      6 + 4 * (Real.log (52 * (P : ℝ)) + (k : ℝ) * Real.log 2)) :
    (∏ p ∈ S, (1 + A / (p : ℝ))) / ((2 ^ (P * 2 ^ k) : ℕ) : ℝ) ≤
      Real.exp (6 * A + 4 * A * Real.log (52 * (P : ℝ)) - (P : ℝ) * Real.log 2) *
        (1 / 2) ^ k := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hnum : ∏ p ∈ S, (1 + A / (p : ℝ)) ≤
      Real.exp (A * (6 + 4 * (Real.log (52 * (P : ℝ)) + (k : ℝ) * Real.log 2))) :=
    (prod_le_exp A hA.le S).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum hA.le))
  have hk2 : k < 2 ^ k := Nat.lt_two_pow_self
  have hden : Real.exp (((P * (k + 1) : ℕ) : ℝ) * Real.log 2) ≤
      ((2 ^ (P * 2 ^ k) : ℕ) : ℝ) := by
    rw [← two_pow_eq_exp, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left P hk2)
  calc (∏ p ∈ S, (1 + A / (p : ℝ))) / ((2 ^ (P * 2 ^ k) : ℕ) : ℝ)
      ≤ Real.exp (A * (6 + 4 * (Real.log (52 * (P : ℝ)) + (k : ℝ) * Real.log 2))) /
          Real.exp (((P * (k + 1) : ℕ) : ℝ) * Real.log 2) :=
        div_le_div₀ (Real.exp_pos _).le hnum (Real.exp_pos _) hden
    _ = Real.exp (A * (6 + 4 * (Real.log (52 * (P : ℝ)) + (k : ℝ) * Real.log 2)) -
          ((P * (k + 1) : ℕ) : ℝ) * Real.log 2) := by rw [Real.exp_sub]
    _ ≤ Real.exp (6 * A + 4 * A * Real.log (52 * (P : ℝ)) - (P : ℝ) * Real.log 2 -
          (k : ℝ) * Real.log 2) := by
        apply Real.exp_le_exp.mpr
        push_cast
        nlinarith [mul_nonneg (mul_nonneg hk hl2.le) (by linarith : (0 : ℝ) ≤ (P : ℝ) - 4 * A - 1)]
    _ = Real.exp (6 * A + 4 * A * Real.log (52 * (P : ℝ)) - (P : ℝ) * Real.log 2) *
          (1 / 2) ^ k := exp_sub_mul_log_two _ k

/-- `log x ≤ t x - 1 - log t` for `x, t > 0`. -/
theorem log_le_mul_sub (x t : ℝ) (hx : 0 < x) (ht : 0 < t) :
    Real.log x ≤ t * x - 1 - Real.log t := by
  have h := Real.log_le_sub_one_of_pos (mul_pos ht hx)
  rw [Real.log_mul ht.ne' hx.ne'] at h
  linarith

end Tail

theorem tail_sum_le (A : ℝ) (hA : 0 < A) (P d : ℕ) (hP : 2 ≤ P) (hPA : 4 * A + 1 ≤ (P : ℝ))
    (_hd : 1 ≤ d) (hdexp : (d : ℝ) ≤ Real.exp (33 * (P : ℝ)))
    (s : Finset ℕ) (n : ℕ → ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 1 ≤ n p ∧ p ∣ 2 ^ (d * n p) - 1)
    (hMert : ∀ (S : Finset ℕ) (K : ℕ), (∀ p ∈ S, p.Prime) → S.card ≤ 2 ^ K → 1 ≤ K →
      ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ 6 + 4 * Real.log (K : ℝ))
    (hcard : ∀ (N : ℕ) (S : Finset ℕ),
      (∀ p ∈ S, p.Prime ∧ ∃ h, 1 ≤ h ∧ h ≤ N ∧ p ∣ 2 ^ (d * h) - 1) → S.card ≤ d * N ^ 2)
    (K : ℕ) :
    ∑ k ∈ Finset.range K,
        (∏ p ∈ s.filter (fun p => n p ≤ 2 ^ (P * 2 ^ (k + 1))), (1 + A / (p : ℝ))) /
          ((2 ^ (P * 2 ^ k) : ℕ) : ℝ)
      ≤ 2 * Real.exp (6 * A + 4 * A * Real.log (52 * (P : ℝ)) - (P : ℝ) * Real.log 2) := by
  have hd48 : d ≤ 2 ^ (48 * P) := Tail.d_le P d hdexp
  have hP1 : 1 ≤ P := le_trans (by norm_num) hP
  have hterm : ∀ k ∈ Finset.range K,
      (∏ p ∈ s.filter (fun p => n p ≤ 2 ^ (P * 2 ^ (k + 1))), (1 + A / (p : ℝ))) /
          ((2 ^ (P * 2 ^ k) : ℕ) : ℝ) ≤
        Real.exp (6 * A + 4 * A * Real.log (52 * (P : ℝ)) - (P : ℝ) * Real.log 2) *
          (1 / 2) ^ k := by
    intro k _
    apply Tail.term_le A hA P hPA k
    have hc1 := hcard (2 ^ (P * 2 ^ (k + 1))) (s.filter (fun p => n p ≤ 2 ^ (P * 2 ^ (k + 1))))
      (by
        intro p hp
        rw [Finset.mem_filter] at hp
        obtain ⟨hpr, hn1, hdvd⟩ := hs p hp.1
        exact ⟨hpr, n p, hn1, hp.2, hdvd⟩)
    have hc2 := Tail.card_le P d k _ hd48 hc1
    have hK1 : 1 ≤ 52 * P * 2 ^ k := by
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      calc 1 ≤ 52 * 1 * 1 := by norm_num
        _ ≤ 52 * P * 2 ^ k := by gcongr
    have hm := hMert _ (52 * P * 2 ^ k)
      (fun p hp => (hs p (Finset.mem_filter.mp hp).1).1) hc2 hK1
    rw [Tail.log_K P k hP1] at hm
    exact hm
  calc _ ≤ ∑ k ∈ Finset.range K,
          Real.exp (6 * A + 4 * A * Real.log (52 * (P : ℝ)) - (P : ℝ) * Real.log 2) *
            (1 / 2) ^ k := Finset.sum_le_sum hterm
    _ = Real.exp (6 * A + 4 * A * Real.log (52 * (P : ℝ)) - (P : ℝ) * Real.log 2) *
          ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (6 * A + 4 * A * Real.log (52 * (P : ℝ)) - (P : ℝ) * Real.log 2) * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le K) (Real.exp_pos _).le
    _ = 2 * Real.exp (6 * A + 4 * A * Real.log (52 * (P : ℝ)) - (P : ℝ) * Real.log 2) :=
        mul_comm _ _

theorem eventually_small (A ε c : ℝ) (hA : 0 < A) (hε : 0 < ε) :
    ∃ P₀ : ℕ, ∀ P : ℕ, P₀ ≤ P →
      38 * A / (P : ℝ) + c / Real.log (P : ℝ) ≤ ε ∧
      2 * Real.exp (6 * A + 4 * A * Real.log (52 * (P : ℝ)) - (P : ℝ) * Real.log 2) ≤ ε := by
  have h1 : Filter.Tendsto (fun P : ℕ => 38 * A / (P : ℝ) + c / Real.log (P : ℝ))
      Filter.atTop (nhds 0) := by
    have ha : Filter.Tendsto (fun P : ℕ => 38 * A / (P : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (38 * A)
    have hb : Filter.Tendsto (fun P : ℕ => c / Real.log (P : ℝ)) Filter.atTop (nhds 0) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop c
    simpa only [add_zero] using ha.add hb
  obtain ⟨P₂, hP₂⟩ := Filter.eventually_atTop.mp (h1.eventually_le_const hε)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA416 : (416 : ℝ) * A ≠ 0 := (mul_pos (by norm_num) hA).ne'
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = Real.log 2 / (416 * A) := ⟨_, rfl⟩
  have htpos : 0 < t := by
    rw [htdef]
    exact div_pos hl2 (mul_pos (by norm_num) hA)
  have ht : t * (416 * A) = Real.log 2 := by
    rw [htdef]
    exact div_mul_cancel₀ _ hA416
  obtain ⟨P₁, hP₁⟩ := exists_nat_ge
    (2 * (6 * A - 4 * A - 4 * A * Real.log t - Real.log (ε / 2)) / Real.log 2)
  refine ⟨P₁ + P₂ + 1, fun P hP => ⟨hP₂ P (by omega), ?_⟩⟩
  have hPpos : (0 : ℝ) < P := Nat.cast_pos.mpr (by omega)
  have hlog := Tail.log_le_mul_sub (52 * (P : ℝ)) t (by linarith) htpos
  have hkey : 4 * A * (t * (52 * (P : ℝ))) = (P : ℝ) * Real.log 2 / 2 := by
    rw [← ht]
    ring
  have hPge : 2 * (6 * A - 4 * A - 4 * A * Real.log t - Real.log (ε / 2)) ≤
      (P : ℝ) * Real.log 2 := by
    rw [div_le_iff₀ hl2] at hP₁
    have hPP : (P₁ : ℝ) ≤ P := Nat.cast_le.mpr (by omega)
    linarith [mul_le_mul_of_nonneg_right hPP hl2.le]
  have hexp : 6 * A + 4 * A * Real.log (52 * (P : ℝ)) - (P : ℝ) * Real.log 2 ≤
      Real.log (ε / 2) := by
    have h4 := mul_le_mul_of_nonneg_left hlog (by linarith : (0 : ℝ) ≤ 4 * A)
    linarith
  have h5 := Real.exp_le_exp.mpr hexp
  rw [Real.exp_log (by linarith : (0 : ℝ) < ε / 2)] at h5
  linarith

end OrderTail

end

/- OrderTailCore -/
section

/-!
# Abstract assembly of the weighted reciprocal-order bound

This module proves `OrderTail.core`, the final assembly step for the bound
`GBLin.TupleOrder d M A (1 + ε)`.  All algebraic, combinatorial and analytic
inputs enter as hypotheses; the proof only chooses the parameters and chains
the estimates.

Given `A, ε > 0` and `Pmin`, put `ε' = min ε 1`, `Z = 16 / ε'`, choose a natural
number `cQ ≥ 37 A Z`, and take `P` large: at least `Pmin`, `2`, `4 A + 1` and the
threshold supplied by `hsmall`.  With `d = dpar P` and `M = Mpar d`, every prime
`p` coprime to `M` is odd and does not divide `2 ^ d - 1`.  The sum over subsets
is split at `T = 2 ^ P` (`hsplit`).  The head is bounded by `hhead` and `hrhs`,
the tail by `htail` with the doubling scales `T k = 2 ^ (P * 2 ^ k)` and
`htailsum`.  Finally `exp x ≤ 1 + 2 x` for `0 ≤ x ≤ 1` closes the numerics.

The argument is streamlined from `$d/scouts/round29/torus/alias.md`, §2 and
§3.1, estimate (A').
-/

namespace OrderTail

namespace Core

theorem exp_le_one_add_two_mul {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    Real.exp y ≤ 1 + 2 * y := by
  have h := Real.abs_exp_sub_one_le (x := y) (by rw [abs_of_nonneg h0]; exact h1)
  rw [abs_of_nonneg h0] at h
  have h2 := le_abs_self (Real.exp y - 1)
  linarith

theorem final_numeric {ε ε' H Tl u v : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1) (hε'ε : ε' ≤ ε)
    (hH : H ≤ Real.exp (u + v)) (hu : u ≤ ε' / 16) (hv : v ≤ ε' / 8) (hTl : Tl ≤ ε' / 16) :
    H + Tl ≤ 1 + ε := by
  have h1 : Real.exp (u + v) ≤ Real.exp (3 * ε' / 16) := Real.exp_le_exp.2 (by linarith)
  have h2 := exp_le_one_add_two_mul (y := 3 * ε' / 16) (by linarith) (by linarith)
  linarith

theorem exists_Z {ε' : ℝ} (h0 : 0 < ε') (h1 : ε' ≤ 1) :
    ∃ Z : ℝ, 1 ≤ Z ∧ 2 / Z ≤ ε' / 8 := by
  refine ⟨16 / ε', ?_, ?_⟩
  · rw [one_le_div₀ h0]
    linarith
  · rw [div_div_eq_mul_div]
    linarith

theorem exists_P (P₀ Pmin : ℕ) (A : ℝ) :
    ∃ P : ℕ, P₀ ≤ P ∧ Pmin ≤ P ∧ 2 ≤ P ∧ 4 * A + 1 ≤ (P : ℝ) := by
  refine ⟨max (max P₀ Pmin) (max 2 ⌈4 * A + 1⌉₊), le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _), le_trans (le_max_left _ _) (le_max_right _ _),
    ?_⟩
  have h1 : ⌈4 * A + 1⌉₊ ≤ max (max P₀ Pmin) (max 2 ⌈4 * A + 1⌉₊) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  exact le_trans (Nat.le_ceil _) (Nat.cast_le.2 h1)

/-- The estimate for one admissible set `s`, with the orders `n`, `N` kept abstract. -/
theorem main_le (A ε ε' Z : ℝ) (hA : 0 < A) (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1)
    (hε'ε : ε' ≤ ε) (hZ1 : 1 ≤ Z) (hZ2 : 2 / Z ≤ ε' / 8) (cQ : ℕ)
    (hcQ : 37 * A * Z ≤ (cQ : ℝ)) (P d : ℕ) (hP2 : 2 ≤ P) (hPA : 4 * A + 1 ≤ (P : ℝ))
    (hd1 : 1 ≤ d) (hdexp : (d : ℝ) ≤ Real.exp (33 * (P : ℝ)))
    (hbig : ∀ ℓ, ℓ.Prime → ℓ ≤ P → P ^ 3 ≤ ℓ ^ (d.factorization ℓ + 1))
    (hsm1 : 38 * A / (P : ℝ) + Real.exp (37 * A) * Real.log 4 * (cQ : ℝ) / Real.log (P : ℝ)
      ≤ ε' / 16)
    (hsm2 : 2 * Real.exp (6 * A + 4 * A * Real.log (52 * (P : ℝ)) - (P : ℝ) * Real.log 2)
      ≤ ε' / 16)
    (s : Finset ℕ) (n : ℕ → ℕ) (N : Finset ℕ → ℕ)
    (hNpos : ∀ t ⊆ s, 0 < N t) (hNdvd : ∀ t ⊆ s, ∀ p ∈ t, n p ∣ N t)
    (hn : ∀ p ∈ s, p.Prime ∧ 2 ≤ n p ∧ p ∣ 2 ^ (d * n p) - 1 ∧
      ∀ ℓ, ℓ.Prime → ℓ ∣ n p → ℓ ^ (d.factorization ℓ + 1) ∣ p - 1)
    (hhead : ∀ (s F : Finset ℕ) (a : ℕ → ℝ) (f n : ℕ → ℕ) (N : Finset ℕ → ℕ),
      (∀ p ∈ s, 0 ≤ a p) → F ⊆ s → (∀ p ∈ s \ F, (f p).Prime ∧ f p ∣ n p) →
      (∀ t ⊆ s, 0 < N t) → (∀ t ⊆ s, ∀ p ∈ t, n p ∣ N t) →
      ∑ t ∈ s.powerset, (∏ p ∈ t, a p) / (N t : ℝ) ≤
        (∏ p ∈ F, (1 + a p)) *
          ∏ ℓ ∈ (s \ F).image f,
            (1 + ((∏ p ∈ (s \ F).filter (fun p => f p = ℓ), (1 + a p)) - 1) / (ℓ : ℝ)))
    (htail : ∀ (s : Finset ℕ) (a : ℕ → ℝ) (n : ℕ → ℕ) (N : Finset ℕ → ℕ) (T : ℕ → ℕ) (K : ℕ),
      (∀ p ∈ s, 0 ≤ a p) → (∀ t ⊆ s, 0 < N t) → (∀ t ⊆ s, ∀ p ∈ t, n p ∣ N t) →
      Monotone T → 0 < T 0 → (∀ t ⊆ s, N t ≤ T K) →
      ∑ t ∈ s.powerset.filter (fun t => T 0 < N t), (∏ p ∈ t, a p) / (N t : ℝ) ≤
        ∑ k ∈ Finset.range K,
          (∏ p ∈ s.filter (fun p => n p ≤ T (k + 1)), (1 + a p)) / (T k : ℝ))
    (hsplit : ∀ (s : Finset ℕ) (g : Finset ℕ → ℝ) (n : ℕ → ℕ) (N : Finset ℕ → ℕ) (T : ℕ),
      (∀ t ⊆ s, 0 ≤ g t) → (∀ t ⊆ s, 0 < N t) → (∀ t ⊆ s, ∀ p ∈ t, n p ∣ N t) →
      ∑ t ∈ s.powerset, g t ≤
        ∑ t ∈ (s.filter (fun p => n p ≤ T)).powerset, g t +
          ∑ t ∈ s.powerset.filter (fun t => T < N t), g t)
    (wit : ℕ → ℕ → ℕ) (headF : ℕ → ℕ → ℕ → Finset ℕ → (ℕ → ℕ) → Finset ℕ)
    (hheadF : ∀ (P d T : ℕ) (s : Finset ℕ) (n : ℕ → ℕ), headF P d T s n ⊆ s)
    (hwit : ∀ (P d T : ℕ) (s : Finset ℕ) (n : ℕ → ℕ) (p : ℕ), p ∈ s \ headF P d T s n →
      (wit P (n p)).Prime ∧ P < wit P (n p) ∧ wit P (n p) ∣ n p)
    (hrhs : ∀ (A : ℝ), 0 < A → ∀ (P d T : ℕ), 2 ≤ P → 1 ≤ d →
      (d : ℝ) ≤ Real.exp (33 * (P : ℝ)) → T = 2 ^ P →
      ∀ (s : Finset ℕ) (n : ℕ → ℕ), (∀ p ∈ s, p.Prime ∧ 2 ≤ n p) → s.card ≤ d * T ^ 2 →
      (∀ p ∈ s, ∀ ℓ, ℓ.Prime → ℓ ∣ n p → ℓ ^ (d.factorization ℓ + 1) ∣ p - 1) →
      (∀ ℓ, ℓ.Prime → ℓ ≤ P → P ^ 3 ≤ ℓ ^ (d.factorization ℓ + 1)) →
      ∀ (Z : ℝ), 1 ≤ Z → ∀ (cQ : ℕ), 37 * A * Z ≤ (cQ : ℝ) →
      (∏ p ∈ headF P d T s n, (1 + A / (p : ℝ))) *
        ∏ ℓ ∈ (s \ headF P d T s n).image (fun p => wit P (n p)),
          (1 + ((∏ p ∈ (s \ headF P d T s n).filter (fun p => wit P (n p) = ℓ),
            (1 + A / (p : ℝ))) - 1) / (ℓ : ℝ))
        ≤ Real.exp (38 * A / (P : ℝ) + Real.exp (37 * A) * Real.log 4 * (cQ : ℝ) / Real.log (P : ℝ)
            + 2 / Z))
    (hcard : ∀ (N : ℕ) (S : Finset ℕ),
      (∀ p ∈ S, p.Prime ∧ ∃ h, 1 ≤ h ∧ h ≤ N ∧ p ∣ 2 ^ (d * h) - 1) → S.card ≤ d * N ^ 2)
    (htailsum : ∀ (A : ℝ), 0 < A → ∀ (P d : ℕ), 2 ≤ P → 4 * A + 1 ≤ (P : ℝ) → 1 ≤ d →
      (d : ℝ) ≤ Real.exp (33 * (P : ℝ)) →
      ∀ (s : Finset ℕ) (n : ℕ → ℕ), (∀ p ∈ s, p.Prime ∧ 1 ≤ n p ∧ p ∣ 2 ^ (d * n p) - 1) →
      (∀ (N : ℕ) (S : Finset ℕ),
        (∀ p ∈ S, p.Prime ∧ ∃ h, 1 ≤ h ∧ h ≤ N ∧ p ∣ 2 ^ (d * h) - 1) → S.card ≤ d * N ^ 2) →
      ∀ K : ℕ, ∑ k ∈ Finset.range K,
          (∏ p ∈ s.filter (fun p => n p ≤ 2 ^ (P * 2 ^ (k + 1))), (1 + A / (p : ℝ))) /
            ((2 ^ (P * 2 ^ k) : ℕ) : ℝ)
        ≤ 2 * Real.exp (6 * A + 4 * A * Real.log (52 * (P : ℝ)) - (P : ℝ) * Real.log 2)) :
    ∑ t ∈ s.powerset, (∏ p ∈ t, A / (p : ℝ)) / (N t : ℝ) ≤ 1 + ε := by
  have ha : ∀ p ∈ s, 0 ≤ A / (p : ℝ) := fun p _ => div_nonneg hA.le (Nat.cast_nonneg p)
  have hg : ∀ t ⊆ s, 0 ≤ (∏ p ∈ t, A / (p : ℝ)) / (N t : ℝ) := fun _ _ =>
    div_nonneg (Finset.prod_nonneg fun p _ => div_nonneg hA.le (Nat.cast_nonneg p))
      (Nat.cast_nonneg _)
  have hsT : s.filter (fun p => n p ≤ 2 ^ (P * 2 ^ 0)) ⊆ s := Finset.filter_subset _ _
  have hsT' : ∀ p ∈ s.filter (fun p => n p ≤ 2 ^ (P * 2 ^ 0)), n p ≤ 2 ^ P := by
    intro p hp
    have h := (Finset.mem_filter.1 hp).2
    simpa using h
  have h1 := hsplit s (fun t => (∏ p ∈ t, A / (p : ℝ)) / (N t : ℝ)) n N (2 ^ (P * 2 ^ 0))
    hg hNpos hNdvd
  have h2 := hhead (s.filter (fun p => n p ≤ 2 ^ (P * 2 ^ 0)))
    (headF P d (2 ^ P) (s.filter (fun p => n p ≤ 2 ^ (P * 2 ^ 0))) n)
    (fun p => A / (p : ℝ)) (fun p => wit P (n p)) n N
    (fun p hp => ha p (hsT hp)) (hheadF _ _ _ _ _)
    (fun p hp => ⟨(hwit P d (2 ^ P) _ n p hp).1, (hwit P d (2 ^ P) _ n p hp).2.2⟩)
    (fun t ht => hNpos t (ht.trans hsT)) (fun t ht => hNdvd t (ht.trans hsT))
  have hcT : (s.filter (fun p => n p ≤ 2 ^ (P * 2 ^ 0))).card ≤ d * (2 ^ P) ^ 2 :=
    hcard _ _ fun p hp => ⟨(hn p (hsT hp)).1, n p, le_trans (by norm_num) (hn p (hsT hp)).2.1,
      hsT' p hp, (hn p (hsT hp)).2.2.1⟩
  have h3 := hrhs A hA P d (2 ^ P) hP2 hd1 hdexp rfl
    (s.filter (fun p => n p ≤ 2 ^ (P * 2 ^ 0))) n
    (fun p hp => ⟨(hn p (hsT hp)).1, (hn p (hsT hp)).2.1⟩) hcT
    (fun p hp => (hn p (hsT hp)).2.2.2) hbig Z hZ1 cQ hcQ
  have hmono : Monotone (fun k : ℕ => 2 ^ (P * 2 ^ k)) := fun i j hij =>
    Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_left P (Nat.pow_le_pow_right (by norm_num) hij))
  have hK : ∀ t ⊆ s, N t ≤ 2 ^ (P * 2 ^ (∑ u ∈ s.powerset, N u)) := by
    intro t ht
    have e1 : N t ≤ ∑ u ∈ s.powerset, N u :=
      Finset.single_le_sum (fun u _ => Nat.zero_le (N u)) (Finset.mem_powerset.2 ht)
    have e2 : ∑ u ∈ s.powerset, N u < 2 ^ (∑ u ∈ s.powerset, N u) := Nat.lt_two_pow_self
    have e3 : 2 ^ (∑ u ∈ s.powerset, N u) ≤ P * 2 ^ (∑ u ∈ s.powerset, N u) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have e4 : P * 2 ^ (∑ u ∈ s.powerset, N u) < 2 ^ (P * 2 ^ (∑ u ∈ s.powerset, N u)) :=
      Nat.lt_two_pow_self
    exact e1.trans (e2.le.trans (e3.trans e4.le))
  have h4 := htail s (fun p => A / (p : ℝ)) n N (fun k => 2 ^ (P * 2 ^ k))
    (∑ u ∈ s.powerset, N u) ha hNpos hNdvd hmono (pow_pos (by norm_num) _) hK
  have h5 := htailsum A hA P d hP2 hPA hd1 hdexp s n
    (fun p hp => ⟨(hn p hp).1, le_trans (by norm_num) (hn p hp).2.1, (hn p hp).2.2.1⟩) hcard
    (∑ u ∈ s.powerset, N u)
  exact le_trans h1 (final_numeric hε'0 hε'1 hε'ε (le_trans h2 h3) hsm1 hZ2
    (le_trans (le_trans h4 h5) hsm2))

end Core

theorem core
    -- OrderTailAlg
    (hpos : ∀ (d : ℕ) (t : Finset ℕ), (∀ p ∈ t, p.Prime ∧ p ≠ 2) →
      0 < orderOf ((2 : ZMod (∏ p ∈ t, p)) ^ d))
    (hdvdN : ∀ (d : ℕ) (t : Finset ℕ), (∀ p ∈ t, p.Prime ∧ p ≠ 2) → ∀ p ∈ t,
      orderOf ((2 : ZMod p) ^ d) ∣ orderOf ((2 : ZMod (∏ q ∈ t, q)) ^ d))
    (hdvd2 : ∀ (d p : ℕ), p.Prime → p ≠ 2 → p ∣ 2 ^ (d * orderOf ((2 : ZMod p) ^ d)) - 1)
    (htwo : ∀ (d p : ℕ), p.Prime → p ≠ 2 → ¬ p ∣ 2 ^ d - 1 → 2 ≤ orderOf ((2 : ZMod p) ^ d))
    (hfac : ∀ (d p ℓ : ℕ), 0 < d → p.Prime → p ≠ 2 → ℓ.Prime →
      ℓ ∣ orderOf ((2 : ZMod p) ^ d) → ℓ ^ (d.factorization ℓ + 1) ∣ p - 1)
    -- OrderTailComb
    (hhead : ∀ (s F : Finset ℕ) (a : ℕ → ℝ) (f n : ℕ → ℕ) (N : Finset ℕ → ℕ),
      (∀ p ∈ s, 0 ≤ a p) → F ⊆ s → (∀ p ∈ s \ F, (f p).Prime ∧ f p ∣ n p) →
      (∀ t ⊆ s, 0 < N t) → (∀ t ⊆ s, ∀ p ∈ t, n p ∣ N t) →
      ∑ t ∈ s.powerset, (∏ p ∈ t, a p) / (N t : ℝ) ≤
        (∏ p ∈ F, (1 + a p)) *
          ∏ ℓ ∈ (s \ F).image f,
            (1 + ((∏ p ∈ (s \ F).filter (fun p => f p = ℓ), (1 + a p)) - 1) / (ℓ : ℝ)))
    (htail : ∀ (s : Finset ℕ) (a : ℕ → ℝ) (n : ℕ → ℕ) (N : Finset ℕ → ℕ) (T : ℕ → ℕ) (K : ℕ),
      (∀ p ∈ s, 0 ≤ a p) → (∀ t ⊆ s, 0 < N t) → (∀ t ⊆ s, ∀ p ∈ t, n p ∣ N t) →
      Monotone T → 0 < T 0 → (∀ t ⊆ s, N t ≤ T K) →
      ∑ t ∈ s.powerset.filter (fun t => T 0 < N t), (∏ p ∈ t, a p) / (N t : ℝ) ≤
        ∑ k ∈ Finset.range K,
          (∏ p ∈ s.filter (fun p => n p ≤ T (k + 1)), (1 + a p)) / (T k : ℝ))
    (hsplit : ∀ (s : Finset ℕ) (g : Finset ℕ → ℝ) (n : ℕ → ℕ) (N : Finset ℕ → ℕ) (T : ℕ),
      (∀ t ⊆ s, 0 ≤ g t) → (∀ t ⊆ s, 0 < N t) → (∀ t ⊆ s, ∀ p ∈ t, n p ∣ N t) →
      ∑ t ∈ s.powerset, g t ≤
        ∑ t ∈ (s.filter (fun p => n p ≤ T)).powerset, g t +
          ∑ t ∈ s.powerset.filter (fun t => T < N t), g t)
    -- OrderTailHead (wit, headF abstract here)
    (wit : ℕ → ℕ → ℕ) (headF : ℕ → ℕ → ℕ → Finset ℕ → (ℕ → ℕ) → Finset ℕ)
    (hheadF : ∀ (P d T : ℕ) (s : Finset ℕ) (n : ℕ → ℕ), headF P d T s n ⊆ s)
    (hwit : ∀ (P d T : ℕ) (s : Finset ℕ) (n : ℕ → ℕ) (p : ℕ), p ∈ s \ headF P d T s n →
      (wit P (n p)).Prime ∧ P < wit P (n p) ∧ wit P (n p) ∣ n p)
    (hrhs : ∀ (A : ℝ), 0 < A → ∀ (P d T : ℕ), 2 ≤ P → 1 ≤ d →
      (d : ℝ) ≤ Real.exp (33 * (P : ℝ)) → T = 2 ^ P →
      ∀ (s : Finset ℕ) (n : ℕ → ℕ), (∀ p ∈ s, p.Prime ∧ 2 ≤ n p) → s.card ≤ d * T ^ 2 →
      (∀ p ∈ s, ∀ ℓ, ℓ.Prime → ℓ ∣ n p → ℓ ^ (d.factorization ℓ + 1) ∣ p - 1) →
      (∀ ℓ, ℓ.Prime → ℓ ≤ P → P ^ 3 ≤ ℓ ^ (d.factorization ℓ + 1)) →
      ∀ (Z : ℝ), 1 ≤ Z → ∀ (cQ : ℕ), 37 * A * Z ≤ (cQ : ℝ) →
      (∏ p ∈ headF P d T s n, (1 + A / (p : ℝ))) *
        ∏ ℓ ∈ (s \ headF P d T s n).image (fun p => wit P (n p)),
          (1 + ((∏ p ∈ (s \ headF P d T s n).filter (fun p => wit P (n p) = ℓ),
            (1 + A / (p : ℝ))) - 1) / (ℓ : ℝ))
        ≤ Real.exp (38 * A / (P : ℝ) + Real.exp (37 * A) * Real.log 4 * (cQ : ℝ) / Real.log (P : ℝ)
            + 2 / Z))
    -- OrderTailParam
    (dpar Mpar : ℕ → ℕ)
    (hdpos : ∀ P, 0 < dpar P)
    (hdbig : ∀ P ℓ, ℓ.Prime → ℓ ≤ P → P ^ 3 ≤ ℓ ^ ((dpar P).factorization ℓ + 1))
    (hdexp : ∀ P, (dpar P : ℝ) ≤ Real.exp (33 * (P : ℝ)))
    (hdferm : ∀ P p, p.Prime → p ≤ P → p ≠ 2 → p ∣ 2 ^ dpar P - 1)
    (hMpos : ∀ d, 0 < Mpar d)
    (hMsq : ∀ d, 1 ≤ d → Squarefree (Mpar d))
    (hM2 : ∀ d, 2 ∣ Mpar d)
    (hdvdM : ∀ d p, 1 ≤ d → p.Prime → p ∣ 2 ^ d - 1 → p ∣ Mpar d)
    (hMdvd : ∀ d p, p.Prime → p ∣ Mpar d → p ≠ 2 → p ∣ 2 ^ d - 1)
    (hcard : ∀ (d N : ℕ) (S : Finset ℕ), 1 ≤ d →
      (∀ p ∈ S, p.Prime ∧ ∃ h, 1 ≤ h ∧ h ≤ N ∧ p ∣ 2 ^ (d * h) - 1) → S.card ≤ d * N ^ 2)
    -- OrderTailTail
    (htailsum : ∀ (A : ℝ), 0 < A → ∀ (P d : ℕ), 2 ≤ P → 4 * A + 1 ≤ (P : ℝ) → 1 ≤ d →
      (d : ℝ) ≤ Real.exp (33 * (P : ℝ)) →
      ∀ (s : Finset ℕ) (n : ℕ → ℕ), (∀ p ∈ s, p.Prime ∧ 1 ≤ n p ∧ p ∣ 2 ^ (d * n p) - 1) →
      (∀ (N : ℕ) (S : Finset ℕ),
        (∀ p ∈ S, p.Prime ∧ ∃ h, 1 ≤ h ∧ h ≤ N ∧ p ∣ 2 ^ (d * h) - 1) → S.card ≤ d * N ^ 2) →
      ∀ K : ℕ, ∑ k ∈ Finset.range K,
          (∏ p ∈ s.filter (fun p => n p ≤ 2 ^ (P * 2 ^ (k + 1))), (1 + A / (p : ℝ))) /
            ((2 ^ (P * 2 ^ k) : ℕ) : ℝ)
        ≤ 2 * Real.exp (6 * A + 4 * A * Real.log (52 * (P : ℝ)) - (P : ℝ) * Real.log 2))
    (hsmall : ∀ (A ε c : ℝ), 0 < A → 0 < ε → ∃ P₀ : ℕ, ∀ P : ℕ, P₀ ≤ P →
      38 * A / (P : ℝ) + c / Real.log (P : ℝ) ≤ ε ∧
      2 * Real.exp (6 * A + 4 * A * Real.log (52 * (P : ℝ)) - (P : ℝ) * Real.log 2) ≤ ε) :
    ∀ (A ε : ℝ), 0 < A → 0 < ε → ∀ (Pmin : ℕ),
      ∃ d M : ℕ, 0 < d ∧ 0 < M ∧ Squarefree M ∧ 2 ∣ M ∧
        (∀ p : ℕ, p.Prime → p ≤ Pmin → p ∣ M) ∧
        (∀ p : ℕ, p.Prime → p ∣ M → p ≠ 2 → p ∣ 2 ^ d - 1) ∧
        GBLin.TupleOrder d M A (1 + ε) := by
  intro A ε hA hε Pmin
  obtain ⟨ε', hε'0, hε'1, hε'ε⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ 1 ∧ ε' ≤ ε :=
    ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, min_le_left _ _⟩
  obtain ⟨Z, hZ1, hZ2⟩ := Core.exists_Z hε'0 hε'1
  obtain ⟨cQ, hcQ⟩ : ∃ cQ : ℕ, 37 * A * Z ≤ (cQ : ℝ) := ⟨⌈37 * A * Z⌉₊, Nat.le_ceil _⟩
  obtain ⟨P₀, hP₀⟩ := hsmall A (ε' / 16) (Real.exp (37 * A) * Real.log 4 * (cQ : ℝ)) hA
    (div_pos hε'0 (by norm_num))
  obtain ⟨P, hP₀P, hPmin, hP2, hPA⟩ := Core.exists_P P₀ Pmin A
  obtain ⟨hsm1, hsm2⟩ := hP₀ P hP₀P
  have hd1 : 1 ≤ dpar P := hdpos P
  refine ⟨dpar P, Mpar (dpar P), hdpos P, hMpos _, hMsq _ hd1, hM2 _, ?_,
    fun p hp hpM hp2 => hMdvd _ p hp hpM hp2, ?_⟩
  · intro p hp hpP
    by_cases h2 : p = 2
    · subst h2
      exact hM2 _
    · exact hdvdM _ _ hd1 hp (hdferm P p hp (le_trans hpP hPmin) h2)
  · intro s hs
    have hs' : ∀ p ∈ s, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ 2 ^ dpar P - 1 := by
      intro p hp
      obtain ⟨hpp, hpM⟩ := hs p hp
      refine ⟨hpp, ?_, fun h => hpM (hdvdM _ _ hd1 hpp h)⟩
      rintro rfl
      exact hpM (hM2 _)
    have hsub : ∀ t ⊆ s, ∀ p ∈ t, p.Prime ∧ p ≠ 2 := fun t ht p hp =>
      ⟨(hs' p (ht hp)).1, (hs' p (ht hp)).2.1⟩
    exact Core.main_le A ε ε' Z hA hε'0 hε'1 hε'ε hZ1 hZ2 cQ hcQ P (dpar P) hP2 hPA hd1
      (hdexp P) (hdbig P) hsm1 hsm2 s (fun p => orderOf ((2 : ZMod p) ^ dpar P))
      (fun t => orderOf ((2 : ZMod (∏ p ∈ t, p)) ^ dpar P))
      (fun t ht => hpos (dpar P) t (hsub t ht)) (fun t ht => hdvdN (dpar P) t (hsub t ht))
      (fun p hp => ⟨(hs' p hp).1,
        htwo (dpar P) p (hs' p hp).1 (hs' p hp).2.1 (hs' p hp).2.2,
        hdvd2 (dpar P) p (hs' p hp).1 (hs' p hp).2.1,
        fun ℓ hℓ hℓn => hfac (dpar P) p ℓ (hdpos P) (hs' p hp).1 (hs' p hp).2.1 hℓ hℓn⟩)
      hhead htail hsplit wit headF hheadF hwit hrhs
      (fun N S hS => hcard (dpar P) N S hd1 hS) htailsum

end OrderTail

end

/- OrderTailMain -/
section

/-!
# Vanishing weighted reciprocal-order tail (estimate (A'))

`GBLin.exists_tuple_order`: for every `A > 0`, `ε > 0` and `Pmin` there are `d` and a squarefree
even modulus `M` (all odd prime factors divide `2^d - 1`, all primes `≤ Pmin` divide `M`) such
that the weighted reciprocal-order sums `GBLin.TupleOrder d M A (1 + ε)` hold.

Adapted source: the local derivation `scouts/round29/torus/alias.md` §2 and §3.1, estimate (A'),
streamlined for formalization (team c19).  Here `d = lcm(1..P)^6`, `M = 2 * rad(2^d - 1)`; the
order sum is split at `2^P`.  The head uses witnesses of prime factors `> P` of the orders and the
Chebyshev bound `θ(x) ≤ x log 4` of Mathlib; the tail uses a dyadic Mertens-type bound.
This file only instantiates `OrderTail.core` (OrderTailCore) with the sibling modules
OrderTailAlg, OrderTailMertens, OrderTailRecip, OrderTailComb, OrderTailHead, OrderTailParam,
OrderTailTail.  Mathlib (Chebyshev, ZMod, orderOf) is the only library used.
-/

namespace GBLin

theorem exists_tuple_order (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) (Pmin : ℕ) :
    ∃ d M : ℕ, 0 < d ∧ 0 < M ∧ Squarefree M ∧ 2 ∣ M ∧
      (∀ p : ℕ, p.Prime → p ≤ Pmin → p ∣ M) ∧
      (∀ p : ℕ, p.Prime → p ∣ M → p ≠ 2 → p ∣ 2^d - 1) ∧
      GBLin.TupleOrder d M A (1+ε) :=
  OrderTail.core
    (fun d t ht => OrderTail.orderOf_prod_pos d t ht)
    (fun d t ht _p hp => OrderTail.orderOf_dvd_orderOf_prod d t ht hp)
    (fun d _p hp hp2 => OrderTail.dvd_two_pow_mul_orderOf_sub_one d hp hp2)
    (fun d _p hp hp2 hpd => OrderTail.two_le_orderOf d hp hp2 hpd)
    (fun _d _p _ℓ hd hp hp2 hℓ hℓn => OrderTail.pow_factorization_succ_dvd_sub_one hd hp hp2 hℓ hℓn)
    (fun s F a f n N ha hF hf hN hdvd => OrderTail.head_bound s F a f n N ha hF hf hN hdvd)
    (fun s a n N T K ha hN hdvd hT hT0 hK =>
      OrderTail.tail_bound s a n N T K ha hN hdvd hT hT0 hK)
    (fun s g n N T hg hN hdvd => OrderTail.split_bound s g n N T hg hN hdvd)
    OrderTail.wit OrderTail.headF
    (fun P d T s n => OrderTail.headF_subset P d T s n)
    (fun P d T s n _p hp => OrderTail.wit_spec_of_mem P d T s n hp)
    (fun A hA P d T hP hd hdexp hT s n hs hcard hfac hbig Z hZ cQ hcQ =>
      OrderTail.head_rhs_le A hA P d T hP hd hdexp hT s n hs hcard hfac hbig Z hZ cQ hcQ
        OrderTail.sum_inv_ap_le OrderTail.sum_inv_prime_window_le OrderTail.sum_inv_sq_tail_le)
    OrderTail.dpar OrderTail.Mpar
    OrderTail.dpar_pos
    (fun P ℓ hℓ hℓP => OrderTail.dpar_big P ℓ hℓ hℓP)
    OrderTail.dpar_le_exp
    (fun _P _p hp hpP hp2 => OrderTail.dvd_two_pow_dpar_sub_one hp hpP hp2)
    OrderTail.Mpar_pos
    (fun _d hd => OrderTail.Mpar_squarefree hd)
    OrderTail.two_dvd_Mpar
    (fun _d _p hd hp hpd => OrderTail.dvd_Mpar hd hp hpd)
    (fun _d _p hp hpM hp2 => OrderTail.dvd_of_dvd_Mpar hp hpM hp2)
    (fun d N S hd hS => OrderTail.card_le_of_dvd_two_pow d N S hd hS)
    (fun A hA P d hP hPA hd hdexp s n hs hcard K =>
      OrderTail.tail_sum_le A hA P d hP hPA hd hdexp s n hs
        OrderTail.sum_inv_prime_le_of_card_le hcard K)
    (fun A ε c hA hε => OrderTail.eventually_small A ε c hA hε)
    A ε hA hε Pmin

end GBLin

end
