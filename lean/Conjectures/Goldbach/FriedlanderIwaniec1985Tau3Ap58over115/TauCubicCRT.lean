import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauCRT
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauCoef

/-!
From the prime power estimates to the three complete-sum estimates at
arbitrary moduli. We keep the sharper bound at zero frequency separate.
-/

noncomputable section

open Finset

namespace Dwork.Tau

variable {m n q : ℕ} [NeZero m] [NeZero n] [NeZero q] {C D : ℝ}

theorem CubicBounds.mono (h : CubicBounds q C) (hCD : C ≤ D) : CubicBounds q D where
  point z hz := (h.point z hz).trans (mul_le_mul_of_nonneg_right hCD (Nat.cast_nonneg _))
  zero t u ht hu := by
    exact (h.zero t u ht hu).trans (by gcongr)
  nonzero k t u hk ht hu := by
    exact (h.nonzero k t u hk ht hu).trans (by gcongr)

theorem CubicBounds.all (h : CubicBounds q C) (hC : 0 ≤ C)
    (k t u : ZMod q) (ht : IsUnit t) (hu : IsUnit u) :
    ‖S k t u‖ ≤ C * (q : ℝ) ^ (5 / 2 : ℝ) * (k.val.gcd q : ℝ) *
      ((t - u).val.gcd q : ℝ) := by
  by_cases hk : k = 0
  · subst k
    refine (h.zero t u ht hu).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
    rw [ZMod.val_zero, Nat.gcd_zero_left]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hq)
    apply mul_le_mul_of_nonneg_left _ hC
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
  · exact h.nonzero k t u hk ht hu

open CRT in
theorem CubicBounds.crt (h : m.Coprime n) (hu : CubicBounds m C) (hv : CubicBounds n D)
    (hC : 0 ≤ C) (hD : 0 ≤ D) : CubicBounds (m * n) (C * D) := by
  obtain ⟨a,b,ha,hb,hr⟩ := rotation h
  have gd (t u : ZMod (m * n)) : ((t - u).val.gcd (m * n) : ℝ) =
      ((a ^ 3 * L h t - a ^ 3 * L h u).val.gcd m : ℝ) *
      ((b ^ 3 * R h t - b ^ 3 * R h u).val.gcd n : ℝ) := by
    rw [← mul_sub, ← mul_sub, gcd_unit (ha.pow _), gcd_unit (hb.pow _),
      ← map_sub, ← map_sub, gcd_split h, Nat.cast_mul]
  constructor
  · intro z hz
    rw [K3_crt hr ha hb, norm_mul, Nat.cast_mul, mul_mul_mul_comm]
    exact mul_le_mul (hu.point _ ((ha.pow _).mul (hz.map _)))
      (hv.point _ ((hb.pow _).mul (hz.map _))) (norm_nonneg _) (by positivity)
  · intro t u ht ht'
    rw [S_crt hr ha hb, map_zero, map_zero, mul_zero, mul_zero, norm_mul, gd,
      Nat.cast_mul, mul_pow, mul_mul_mul_comm C D, mul_mul_mul_comm (C * (m : ℝ) ^ 2)]
    exact mul_le_mul
      (hu.zero _ _ ((ha.pow _).mul (ht.map _)) ((ha.pow _).mul (ht'.map _)))
      (hv.zero _ _ ((hb.pow _).mul (ht.map _)) ((hb.pow _).mul (ht'.map _)))
      (norm_nonneg _) (by positivity)
  · intro k t u _ ht ht'
    have gk : (k.val.gcd (m * n) : ℝ) = ((a * L h k).val.gcd m : ℝ) *
        ((b * R h k).val.gcd n : ℝ) := by
      rw [gcd_unit ha, gcd_unit hb, gcd_split h, Nat.cast_mul]
    rw [S_crt hr ha hb, norm_mul, gd, gk, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_mul_mul_comm C D,
      mul_mul_mul_comm (C * (m : ℝ) ^ (5 / 2 : ℝ)),
      mul_mul_mul_comm (C * (m : ℝ) ^ (5 / 2 : ℝ) * _)]
    exact mul_le_mul
      (hu.all hC _ _ _ ((ha.pow _).mul (ht.map _)) ((ha.pow _).mul (ht'.map _)))
      (hv.all hD _ _ _ ((hb.pow _).mul (ht.map _)) ((hb.pow _).mul (ht'.map _)))
      (norm_nonneg _) (by positivity)

theorem cubicBounds_divisors (h : PrimeCubicEstimate) :
    ∃ k : ℕ, 0 < k ∧ ∀ q : ℕ, ∀ [NeZero q], 2 ≤ q →
      CubicBounds q ((q.divisors.card : ℝ) ^ k) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  refine ⟨k, Nat.pos_of_ne_zero (fun e => ?_), ?_⟩
  · rw [e,pow_zero] at hk
    exact hk.not_ge hC
  intro q
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero | one => intro _ hq; omega
  | prime_pow p f hp hf =>
    intro _ _
    let : Fact p.Prime := ⟨hp⟩
    have hpf : (p ^ f).divisors.card = f + 1 := by
      rw [Nat.card_divisors (pow_ne_zero _ hp.ne_zero),
        Nat.primeFactors_prime_pow hf.ne' hp, prod_singleton, Nat.factorization_pow_self hp]
    apply (h p f hf).mono
    rw [hpf]
    exact hk.le.trans (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by omega : 2 ≤ f + 1)) _)
  | coprime m n hm hn hc ih jh =>
    intro _ _
    let : NeZero m := ⟨by omega⟩
    let : NeZero n := ⟨by omega⟩
    rw [hc.card_divisors_mul, Nat.cast_mul, mul_pow]
    exact CubicBounds.crt hc (ih hm) (jh hn) (by positivity) (by positivity)

theorem cubicEstimate_of_prime (h : PrimeCubicEstimate) : CubicEstimate := by
  obtain ⟨k,hk,hk'⟩ := cubicBounds_divisors h
  intro ε hε
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨C,hC,hτ⟩ := InverseCompletion.farey_divisors_card_le_rpow (ε / (k : ℝ))
    (div_pos hε hk0)
  refine ⟨C ^ k, one_le_pow₀ hC, ?_⟩
  intro q _ hq
  apply (hk' q hq).mono
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (hτ q (by omega)) k).trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ (ε / k)), ← Real.rpow_mul (Nat.cast_nonneg q), div_mul_cancel₀ _ hk0.ne']

end Dwork.Tau
