import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.Residues
import Conjectures.Goldbach.Fkm2014KloostermanSumOverPrimesCancellation

/- Convert the prime kernel to a sum over units. Separate prime powers,
the prime equal to the modulus, and the strict real upper endpoint. -/

open Finset
noncomputable section
namespace KmsFkm

def doubleKl (p : ℕ) (u : ℤ) : ℂ :=
  ((-1 : ℂ) / ((Real.sqrt (p : ℝ)) : ℂ)) *
    ∑ x ∈ Icc 1 (p - 1),
      ∑ y ∈ (Icc 1 (p - 1)).filter
        (fun y : ℕ => ((p : ℤ) ∣ ((x : ℤ) * (y : ℤ) - u))),
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (((x + y : ℕ) : ℂ) / (p : ℂ)))

variable {p : ℕ} [Fact p.Prime]

def inverseKl (p : ℕ) [Fact p.Prime] (v : ZMod p) : ℂ :=
  ((Real.sqrt (p : ℝ)) : ℂ)⁻¹ *
    ∑ z ∈ (univ : Finset (ZMod p)).filter (fun z => z ≠ 0),
      ZMod.stdAddChar (v * z + z⁻¹)

lemma pair_cast_iff (p : ℕ) (x y : ℕ) (u : ℤ) :
    ((p : ℤ) ∣ ((x : ℤ) * (y : ℤ) - u)) ↔
     (x : ZMod p) * (y : ZMod p) = (u : ZMod p) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast, Int.cast_natCast, sub_eq_zero]

lemma doubleKl_zero {u : ℤ} (hu : (u : ZMod p) = 0) : doubleKl p u = 0 := by
  unfold doubleKl
  refine mul_eq_zero_of_right _ (sum_eq_zero (fun x hx => ?_))
  have hempty : (Icc 1 (p - 1)).filter
      (fun y : ℕ => ((p : ℤ) ∣ ((x : ℤ) * (y : ℤ) - u))) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨hy, hd⟩ := mem_filter.mp hy
    exact mul_ne_zero (cast_ne_of_mem hx) (cast_ne_of_mem hy)
      (((pair_cast_iff p x y u).mp hd).trans hu)
  rw [hempty, sum_empty]

lemma pair_fiber {u : ℤ} (hu : (u : ZMod p) ≠ 0) {z : ZMod p} (hz : z ≠ 0) :
    (Icc 1 (p - 1)).filter (fun y : ℕ =>
      ((p : ℤ) ∣ (((u : ZMod p) * z).val : ℤ) * (y : ℤ) - u)) = {z⁻¹.val} := by
  ext y
  rw [mem_filter, mem_singleton, pair_cast_iff, ZMod.natCast_zmod_val]
  constructor
  · rintro ⟨hy, h⟩
    have he : (y : ZMod p) = z⁻¹ := by
      apply mul_left_cancel₀ (mul_ne_zero hu hz)
      rw [h, mul_assoc, mul_inv_cancel₀ hz, mul_one]
    have hy' := mem_Icc.mp hy
    simpa only [ZMod.val_natCast_of_lt (show y < p by omega)] using congrArg ZMod.val he
  · rintro rfl
    exact ⟨val_mem (inv_ne_zero hz), by
      rw [ZMod.natCast_zmod_val, mul_assoc, mul_inv_cancel₀ hz, mul_one]⟩

lemma doubleKl_eq_neg {u : ℤ} (hu : (u : ZMod p) ≠ 0) :
    doubleKl p u = - inverseKl p (u : ZMod p) := by
  unfold doubleKl inverseKl
  rw [neg_div, one_div, neg_mul]
  congr 2
  symm
  refine sum_bij (fun (z : ZMod p) _ => ((u : ZMod p) * z).val) ?_ ?_ ?_ ?_
  · intro z hz
    exact val_mem (mul_ne_zero hu (mem_filter.mp hz).2)
  · intro z _ w _ h
    exact mul_left_cancel₀ hu (ZMod.val_injective p h)
  · intro x hx
    have hx' := mem_Icc.mp hx
    refine ⟨(u : ZMod p)⁻¹ * (x : ZMod p),
      mem_filter.mpr ⟨mem_univ _, mul_ne_zero (inv_ne_zero hu) (cast_ne_of_mem hx)⟩, ?_⟩
    rw [mul_inv_cancel_left₀ hu, ZMod.val_natCast_of_lt (by omega)]
  · intro z hz
    rw [pair_fiber hu (mem_filter.mp hz).2, sum_singleton, ← char_nat,
      Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

lemma doubleKl_eq (p : ℕ) [Fact p.Prime] (u : ℤ) :
    doubleKl p u = if (u : ZMod p) = 0 then 0 else - inverseKl p (u : ZMod p) := by
  split_ifs with h
  · exact doubleKl_zero h
  · exact doubleKl_eq_neg h

def lastBelow (X : ℝ) : ℕ := ⌈X⌉₊ - 1

lemma lastBelow_bounds {X : ℝ} (hX : 2 ≤ X) :
    1 ≤ lastBelow X ∧ (lastBelow X : ℝ) < X ∧ X ≤ (lastBelow X : ℝ) + 1 := by
  have hc : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
  have ht : 2 ≤ ⌈X⌉₊ := by exact_mod_cast hX.trans hc
  have hr : (lastBelow X : ℝ) + 1 = (⌈X⌉₊ : ℝ) := by
    exact_mod_cast (show lastBelow X + 1 = ⌈X⌉₊ by unfold lastBelow; omega)
  have hl := Nat.ceil_lt_add_one (show 0 ≤ X by linarith)
  exact ⟨by unfold lastBelow; omega, by linarith, by linarith⟩

lemma primes_below {X : ℝ} (hX : 2 ≤ X) :
    (Icc 1 ⌊X⌋₊).filter (fun r : ℕ => r.Prime ∧ (r : ℝ) < X) =
    (Icc 1 (lastBelow X)).filter Nat.Prime := by
  have hh := lastBelow_bounds hX
  ext r
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨hr, _⟩, hp, hrX⟩
    have hc : r < ⌈X⌉₊ := by exact_mod_cast hrX.trans_le (Nat.le_ceil X)
    exact ⟨⟨hr, by unfold lastBelow; omega⟩, hp⟩
  · rintro ⟨⟨hr, hu⟩, hp⟩
    have hl : (r : ℝ) < X := lt_of_le_of_lt (by exact_mod_cast hu) hh.2.1
    exact ⟨⟨hr, Nat.le_floor hl.le⟩, hp, hl⟩

end KmsFkm

end

open Finset
noncomputable section
namespace KmsFkm

def primeScale (p η X : ℝ) : ℝ :=
  X * ((1 + p / X) ^ ((1 : ℝ) / 12)) * p ^ (-η)

lemma primeScale_pos {p X : ℝ} (hp : 0 < p) (hX : 0 < X) (η : ℝ) :
    0 < primeScale p η X := by
  unfold primeScale
  positivity

lemma base_scale {p X : ℝ} (hp : 0 < p) (hX : 0 < X) (η : ℝ) :
    X * p ^ (-η) ≤ primeScale p η X := by
  unfold primeScale
  have hb : 1 ≤ (1 + p / X) ^ ((1 : ℝ) / 12) :=
    Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by norm_num)
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hX.le hb) (by positivity)

lemma sqrt_le_primeScale {p η X : ℝ} (hp : 1 ≤ p) (he : η ≤ (1 : ℝ) / 12)
    (hX : 1 ≤ X) : Real.sqrt X ≤ primeScale p η X := by
  have hp0 : 0 < p := by linarith
  have hX0 : 0 < X := by linarith
  have hb : 1 ≤ p ^ ((1 : ℝ) / 12 - η) := Real.one_le_rpow hp (by linarith)
  calc
    Real.sqrt X ≤ X ^ ((1 : ℝ) - 1 / 12) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
    _ ≤ X ^ ((1 : ℝ) - 1 / 12) * p ^ ((1 : ℝ) / 12 - η) :=
      le_mul_of_one_le_right (by positivity) hb
    _ = X * ((p / X) ^ ((1 : ℝ) / 12)) * p ^ (-η) := by
      rw [Real.rpow_sub hX0, Real.rpow_one, Real.rpow_sub hp0, Real.div_rpow hp0.le hX0.le,
        Real.rpow_neg hp0.le]
      ring
    _ ≤ primeScale p η X := by
      unfold primeScale
      gcongr
      linarith

lemma last_scale {p X : ℝ} (hp : 0 < p) (hX : 2 ≤ X) (η : ℝ) :
    primeScale p η (lastBelow X) ≤ 2 * primeScale p η X := by
  obtain ⟨hy, hyX, hXy⟩ := lastBelow_bounds hX
  have hy1 : 1 ≤ (lastBelow X : ℝ) := by exact_mod_cast hy
  have hy0 : 0 < (lastBelow X : ℝ) := by linarith
  have hx0 : 0 < X := by linarith
  have hrat : 1 + p / (lastBelow X : ℝ) ≤ 2 * (1 + p / X) := by
    have hd : p / (lastBelow X : ℝ) ≤ (2 * p) / X := by
      rw [div_le_div_iff₀ hy0 hx0]
      nlinarith [mul_le_mul_of_nonneg_left
        (show X ≤ 2 * (lastBelow X : ℝ) by linarith) hp.le]
    rw [mul_add, mul_one, ← mul_div_assoc]
    linarith
  have hr : (1 + p / (lastBelow X : ℝ)) ^ ((1 : ℝ) / 12) ≤
      2 * (1 + p / X) ^ ((1 : ℝ) / 12) := by
    refine (Real.rpow_le_rpow (by positivity) hrat (by norm_num : (0 : ℝ) ≤ 1 / 12)).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 : ℝ) / 12 ≤ 1)
    rw [Real.rpow_one] at h2
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  unfold primeScale
  calc
    _ ≤ X * (2 * (1 + p / X) ^ ((1 : ℝ) / 12)) * p ^ (-η) := by gcongr
    _ = _ := by ring

lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h
  linarith

end KmsFkm

end

open Finset
noncomputable section
namespace KmsFkm

def primeSum (p : ℕ) (X : ℝ) (a : ℤ) : ℂ :=
  ∑ r ∈ (Icc 1 ⌊X⌋₊).filter (fun r : ℕ => r.Prime ∧ (r : ℝ) < X),
    doubleKl p (a * (r : ℤ)) * ((Real.log (r : ℝ)) : ℂ)

variable {p : ℕ} [Fact p.Prime]

def mangTerm (p : ℕ) [Fact p.Prime] (a : ℤ) (r : ℕ) : ℂ :=
  ((ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
    inverseKl p ((a : ZMod p) * (r : ZMod p))

def mangSum (p : ℕ) [Fact p.Prime] (Y : ℕ) (a : ℤ) : ℂ :=
  ∑ r ∈ Icc 1 Y, mangTerm p a r

lemma coprime_unit {a : ℤ} (ha : a.natAbs.Coprime p) : (a : ZMod p) ≠ 0 := by
  intro h
  exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mp ha.symm)
    (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h))

lemma prime_match {a : ℤ} (ha : a.natAbs.Coprime p) {r : ℕ} (hr : r.Prime) :
    doubleKl p (a * (r : ℤ)) * ((Real.log (r : ℝ)) : ℂ) + mangTerm p a r =
      if r = p then mangTerm p a r else 0 := by
  rw [doubleKl_eq, Int.cast_mul, Int.cast_natCast]
  by_cases h : r = p
  · subst r
    rw [ite_eq_left rfl, ZMod.natCast_self, mul_zero, ite_eq_left rfl, zero_mul, zero_add]
  · have hr' : (r : ZMod p) ≠ 0 := by
      intro hz
      exact h ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hr).mp
        ((ZMod.natCast_eq_zero_iff r p).mp hz)).symm
    rw [ite_eq_right (mul_ne_zero (coprime_unit ha) hr'), ite_eq_right h, mangTerm,
      ArithmeticFunction.vonMangoldt_apply_prime hr]
    ring

lemma mangTerm_le (hK : ∀ z, ‖inverseKl p z‖ ≤ 2) (a : ℤ) (r : ℕ) :
    ‖mangTerm p a r‖ ≤ 2 * ArithmeticFunction.vonMangoldt r := by
  rw [mangTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, mul_comm]
  exact mul_le_mul_of_nonneg_right (hK _) ArithmeticFunction.vonMangoldt_nonneg

lemma defect_eq {a : ℤ} (ha : a.natAbs.Coprime p) {X : ℝ} (hX : 2 ≤ X) :
    primeSum p X a + mangSum p (lastBelow X) a =
      (if p ≤ lastBelow X then mangTerm p a p else 0) +
      ∑ r ∈ (Icc 1 (lastBelow X)).filter (fun t => ¬t.Prime), mangTerm p a r := by
  have hp : p.Prime := Fact.out
  rw [primeSum, primes_below hX, mangSum,
    ← sum_filter_add_sum_filter_not (Icc 1 (lastBelow X)) Nat.Prime (mangTerm p a),
    ← add_assoc, ← sum_add_distrib]
  congr 1
  rw [sum_congr rfl (fun r hr => prime_match ha (mem_filter.mp hr).2), sum_ite_eq']
  simp only [mem_filter, mem_Icc, hp.one_le, hp, true_and, and_true]

lemma nonprime_bound (hK : ∀ z, ‖inverseKl p z‖ ≤ 2) (Y : ℕ) (a : ℤ) :
    ‖∑ r ∈ (Icc 1 Y).filter (fun t => ¬t.Prime), mangTerm p a r‖ ≤
      2 * (Chebyshev.psi Y - Chebyshev.theta Y) := by
  have he : Ioc 0 Y = Icc 1 Y := by ext i; simp only [mem_Icc, mem_Ioc]; omega
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, he, mul_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum (fun r _ => mangTerm_le hK a r))

lemma exceptional_bound (hK : ∀ z, ‖inverseKl p z‖ ≤ 2) (Y : ℕ) (a : ℤ) :
    ‖if p ≤ Y then mangTerm p a p else 0‖ ≤ 4 * Real.sqrt Y := by
  split_ifs with h
  · have hp : p.Prime := Fact.out
    refine (mangTerm_le hK a p).trans ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    have he := log_le_two_sqrt (show 0 < (p : ℝ) by exact_mod_cast hp.pos)
    have hs : Real.sqrt p ≤ Real.sqrt Y := Real.sqrt_le_sqrt (by exact_mod_cast h)
    linarith
  · rw [norm_zero]
    positivity

lemma prime_comparison :
    ∃ D : ℝ, 0 < D ∧ ∀ (p : ℕ) [Fact p.Prime], (∀ z, ‖inverseKl p z‖ ≤ 2) →
      ∀ (X : ℝ) (a : ℤ), 2 ≤ X → a.natAbs.Coprime p →
        ‖primeSum p X a + mangSum p (lastBelow X) a‖ ≤ D * Real.sqrt X := by
  obtain ⟨C, hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨4 + 2 * |C|, by positivity, ?_⟩
  intro p _ hK X a hX ha
  let Y := lastBelow X
  have hY : (Y : ℝ) < X := (lastBelow_bounds hX).2.1
  rw [defect_eq ha hX]
  refine (norm_add_le _ _).trans ((add_le_add (exceptional_bound hK Y a)
    (nonprime_bound hK Y a)).trans ?_)
  have he := (hc Y).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _))
  calc
    _ ≤ (4 + 2 * |C|) * Real.sqrt Y := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hY.le) (by positivity)

lemma primeSum_trivial (hK : ∀ z, ‖inverseKl p z‖ ≤ 2) (X : ℝ) (a : ℤ) (hX : 2 ≤ X) :
    ‖primeSum p X a‖ ≤ 2 * Real.log 4 * X := by
  have hk (u : ℤ) : ‖doubleKl p u‖ ≤ 2 := by
    rw [doubleKl_eq]
    split_ifs
    · simp
    · rw [norm_neg]
      exact hK _
  have hx0 : 0 ≤ X := by linarith
  have hθ := Chebyshev.theta_le_log4_mul_x hx0
  rw [Chebyshev.theta_eq_sum_primesLE] at hθ
  unfold primeSum
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ r ∈ (Icc 1 ⌊X⌋₊).filter (fun r : ℕ => r.Prime ∧ (r : ℝ) < X),
        2 * Real.log (r : ℝ) := by
      refine sum_le_sum (fun r hr => ?_)
      have hlog := Real.log_nonneg (show (1 : ℝ) ≤ r by
        exact_mod_cast (mem_Icc.mp (mem_filter.mp hr).1).1)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog]
      exact mul_le_mul_of_nonneg_right (hk _) hlog
    _ ≤ ∑ r ∈ ⌊X⌋₊.primesLE, 2 * Real.log (r : ℝ) := by
      refine sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro r hr
        obtain ⟨hi, hp, _⟩ := mem_filter.mp hr
        exact Nat.mem_primesLE.mpr ⟨(mem_Icc.mp hi).2, hp⟩
      · intro r hr _
        exact mul_nonneg (by norm_num) (Real.log_nonneg
          (by exact_mod_cast (Nat.mem_primesLE.mp hr).2.one_le))
    _ ≤ _ := by rw [← mul_sum]; linarith

end KmsFkm

end

open Finset
noncomputable section
namespace KmsFkm

def primesRange (R : ℕ → ℕ → Prop) (η : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ), p.Prime → ∀ (X : ℝ), 2 ≤ X →
    ∀ (a : ℤ), a.natAbs.Coprime p → R p (lastBelow X) →
      ‖primeSum p X a‖ ≤ C * X * ((1 + (p : ℝ) / X) ^ ((1 : ℝ) / 12)) * (p : ℝ) ^ (-η)

def mangRange (R : ℕ → ℕ → Prop) (η : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p →
    ∀ (Y : ℕ), 1 ≤ Y → R p Y → ∀ (a : ℤ), a.natAbs.Coprime p →
      ‖mangSum p Y a‖ ≤ C * primeScale p η Y

lemma prime_transfer {R : ℕ → ℕ → Prop} {η : ℝ} (he : η < (1 : ℝ) / 48)
    (hK : ∀ (p : ℕ) [Fact p.Prime] (z : ZMod p), ‖inverseKl p z‖ ≤ 2)
    (h : mangRange R η) : primesRange R η := by
  obtain ⟨C, hc, h⟩ := h
  obtain ⟨D, hd, hd'⟩ := prime_comparison
  let H := max (4 * Real.log 4) (D + 2 * C)
  have hH : D + 2 * C ≤ H := le_max_right _ _
  refine ⟨H, by linarith, ?_⟩
  intro p hp X hX a ha hR
  let : Fact p.Prime := ⟨hp⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hp0 : (0 : ℝ) < p := by positivity
  have hx0 : 0 < X := by linarith
  have hs := primeScale_pos hp0 hx0 η
  have heq : H * X * ((1 + (p : ℝ) / X) ^ ((1 : ℝ) / 12)) * (p : ℝ) ^ (-η) =
      H * primeScale p η X := by unfold primeScale; ring
  rw [heq]
  rcases eq_or_lt_of_le hp.two_le with h2 | h3
  · have hp2 : (p : ℝ) = 2 := by exact_mod_cast h2.symm
    have hb : (p : ℝ) ^ η ≤ 2 := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hp1 (show η ≤ 1 by linarith)
      rw [Real.rpow_one] at h1
      exact h1.trans_eq hp2
    have hX' : X ≤ 2 * primeScale p η X := by
      calc
        X = (p : ℝ) ^ η * (X * (p : ℝ) ^ (-η)) := by
          rw [Real.rpow_neg hp0.le]
          have hne : (p : ℝ) ^ η ≠ 0 := by positivity
          field_simp
        _ ≤ 2 * primeScale p η X :=
          mul_le_mul hb (base_scale hp0 hx0 η) (by positivity) (by norm_num)
    refine (primeSum_trivial (hK p) X a hX).trans ?_
    calc
      _ ≤ 2 * Real.log 4 * (2 * primeScale p η X) := mul_le_mul_of_nonneg_left hX'
        (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
      _ = (4 * Real.log 4) * primeScale p η X := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le
  · have hm := h p h3 _ (lastBelow_bounds hX).1 hR a ha
    have hdiff := hd' p (hK p) X a hX ha
    have hsq := sqrt_le_primeScale hp1 (show η ≤ (1 : ℝ) / 12 by linarith)
      (show 1 ≤ X by linarith)
    calc
      _ = ‖(primeSum p X a + mangSum p (lastBelow X) a) - mangSum p (lastBelow X) a‖ :=
        by rw [add_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
      _ ≤ D * primeScale p η X + C * (2 * primeScale p η X) := by
        exact add_le_add (hdiff.trans (mul_le_mul_of_nonneg_left hsq hd.le))
          (hm.trans (mul_le_mul_of_nonneg_left (last_scale hp0 hX η) hc.le))
      _ = (D + 2 * C) * primeScale p η X := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hH hs.le

lemma combine_mang {R S : ℕ → ℕ → Prop} {η : ℝ}
    (hR : mangRange R η) (hS : mangRange S η) :
    mangRange (fun p Y => R p Y ∨ S p Y) η := by
  obtain ⟨C, hc, hR⟩ := hR
  obtain ⟨D, hd, hS⟩ := hS
  refine ⟨max C D, lt_of_lt_of_le hc (le_max_left _ _), ?_⟩
  intro p _ hp Y hY h a ha
  have hpos := primeScale_pos (show 0 < (p : ℝ) by positivity)
    (show 0 < (Y : ℝ) by positivity) η
  rcases h with hr | hs
  · exact (hR p hp Y hY hr a ha).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le)
  · exact (hS p hp Y hY hs a ha).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le)

end KmsFkm

end

open Finset
noncomputable section
namespace KmsFkm

lemma inverseKl_bound (p : ℕ) [Fact p.Prime] (z : ZMod p) : ‖inverseKl p z‖ ≤ 2 :=
  Fkm2014Kl.norm_normKl_le p z

lemma mang_eq (p : ℕ) [Fact p.Prime] (Y : ℕ) (a : ℤ) :
    mangSum p Y a = ∑ n ∈ Icc 1 Y,
      ((ArithmeticFunction.vonMangoldt n / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
        (∑ x ∈ Icc 1 (p - 1),
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (((a * (n : ℤ) * (x : ℤ) + ((x : ZMod p)⁻¹.val : ℤ)) : ℤ) : ℂ) / (p : ℂ))) := by
  exact sum_congr rfl fun n _ => (Fkm2014Kl.target_term_eq_normKl p a n).symm

theorem mang_short {η : ℝ} (hη : 0 < η) (he : η < (1 : ℝ) / 48) :
    mangRange (fun p Y => p = 2 ∨ Y ≤ p) η := by
  obtain ⟨C, hc, h⟩ := Conjectures.Goldbach.Fkm2014KloostermanSumOverPrimesCancellation
    (2 * η) (by positivity) (by linarith)
  refine ⟨C, hc, ?_⟩
  intro p _ hp Y hY hR a ha
  have hYp : Y ≤ p := hR.resolve_left (by omega)
  have ht := h p Y a (Fact.out : p.Prime) hp ha hY hYp
  rw [show (2 * η) / 2 = η by ring] at ht
  rw [mang_eq, primeScale]
  exact ht.trans_eq (by ring)

theorem primes_of_tail {η : ℝ} (hη : 0 < η) (he : η < (1 : ℝ) / 48)
    (tail : mangRange (fun p Y => p < Y) η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ), p.Prime → ∀ X : ℝ, 2 ≤ X →
      ∀ a : ℤ, a.natAbs.Coprime p →
        ‖primeSum p X a‖ ≤ C * X * ((1 + (p : ℝ) / X) ^ ((1 : ℝ) / 12)) * (p : ℝ) ^ (-η) := by
  obtain ⟨C, hc, h⟩ := prime_transfer he inverseKl_bound
    (combine_mang (mang_short hη he) tail)
  exact ⟨C, hc, fun p hp X hX a ha => h p hp X hX a ha (by dsimp; omega)⟩

end KmsFkm

end
