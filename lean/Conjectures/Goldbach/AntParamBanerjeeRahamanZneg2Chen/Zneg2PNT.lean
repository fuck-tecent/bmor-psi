import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2Arithmetic
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2Characters

open scoped BigOperators Classical ComplexConjugate
open Finset Complex Filter Topology Set MeasureTheory

namespace Zneg2Chen

noncomputable section

/-!
## Part 1: Principal Gaussian Prime Counting and Mertens Bounds

Using `GoldbachMajorArc.prime_progression_error` (mod 4) and `sum_gPrimaryPrimes_of_gnorm`,
we establish `gTheta`, `gPsi`, `gPi`, and Mertens sum and product estimates on `ℤ[i]`.
-/

/-- Every primary prime in Z[sqrt(-2)] other than `sqrt(-2)` has norm at least 3. -/
lemma gnorm_ge_three_of_ne_gSqrtNeg2 {p : ZInt} (hp : IsPrimaryPrime p)
    (hne : p ≠ gSqrtNeg2) : 3 ≤ gnorm p := by
  rcases primaryPrime_dichotomy hp with h2 | ⟨hqp, hq13⟩ | ⟨q, hqp, hq57, rfl⟩
  · exact absurd h2 hne
  · have hq2 := hqp.two_le
    have hm : 8 * (gnorm p / 8) + Nat.mod (gnorm p) 8 = gnorm p := Nat.div_add_mod (gnorm p) 8
    rcases hq13 with h1 | h3
    · rw [h1] at hm; omega
    · rw [h3] at hm; omega
  · rw [gnorm_natCast]
    have hq2 := hqp.two_le
    nlinarith only [hq2]

/-- Every primary prime in Z[sqrt(-2)] with odd norm has norm at least 3. -/
lemma gnorm_ge_three_of_not_dvd_gSqrtNeg2 {p : ZInt} (hp : IsPrimaryPrime p)
    (hnd : ¬ gSqrtNeg2 ∣ p) : 3 ≤ gnorm p := by
  apply gnorm_ge_three_of_ne_gSqrtNeg2 hp
  intro h
  exact hnd (h ▸ dvd_refl _)

/-- Chebyshev theta function on primary Gaussian primes. -/
def gTheta (X : ℕ) : ℝ :=
  ∑ p ∈ gPrimaryPrimes X, Real.log (gnorm p : ℝ)

/-- Chebyshev psi function on primary Gaussian integers. -/
def gPsi (X : ℕ) : ℝ :=
  ∑ z ∈ gPrimaryBall X, gLambda z

/-- Prime counting function on primary Gaussian primes. -/
def gPi (X : ℕ) : ℕ :=
  (gPrimaryPrimes X).card

/-- Primary Gaussian primes with norm in `[w, z)`. -/
def gPrimeAnnulus (w z : ℕ) : Finset ZInt :=
  (gPrimaryPrimes (z - 1)).filter (fun p => w ≤ gnorm p)

lemma gTheta_zero : gTheta 0 = 0 := by
  unfold gTheta
  have h : gPrimaryPrimes 0 = ∅ := by
    ext p
    simp only [mem_gPrimaryPrimes, Finset.notMem_empty, iff_false, not_and]
    intro hp hle
    have h2 := gnorm_prime_ge_two hp.2
    omega
  rw [h, Finset.sum_empty]

lemma gTheta_one : gTheta 1 = 0 := by
  unfold gTheta
  have h : gPrimaryPrimes 1 = ∅ := by
    ext p
    simp only [mem_gPrimaryPrimes, Finset.notMem_empty, iff_false, not_and]
    intro hp hle
    have h2 := gnorm_prime_ge_two hp.2
    omega
  rw [h, Finset.sum_empty]

lemma gTheta_nonneg (X : ℕ) : 0 ≤ gTheta X := by
  unfold gTheta
  refine Finset.sum_nonneg fun p hp => ?_
  have h2 := gnorm_prime_ge_two (mem_gPrimaryPrimes.1 hp).1.2
  exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ gnorm p))

lemma gTheta_mono {X Y : ℕ} (h : X ≤ Y) : gTheta X ≤ gTheta Y := by
  unfold gTheta
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ => ?_)
  · intro p hp
    rw [mem_gPrimaryPrimes] at hp ⊢
    exact ⟨hp.1, hp.2.trans h⟩
  · have h2 := gnorm_prime_ge_two (mem_gPrimaryPrimes.1 hp).1.2
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ gnorm p))

lemma gTheta_diff_eq (n : ℕ) (hn : 1 ≤ n) :
    gTheta n - gTheta (n - 1) =
      (((gPrimaryPrimes n).filter (fun p => gnorm p = n)).card : ℝ) * Real.log (n : ℝ) := by
  unfold gTheta
  have hsub : gPrimaryPrimes (n - 1) ⊆ gPrimaryPrimes n := by
    intro p hp
    rw [mem_gPrimaryPrimes] at hp ⊢
    exact ⟨hp.1, by omega⟩
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  have hsdiff : gPrimaryPrimes n \ gPrimaryPrimes (n - 1) =
      (gPrimaryPrimes n).filter (fun p => gnorm p = n) := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter, mem_gPrimaryPrimes]
    constructor
    · rintro ⟨⟨hp, hle⟩, hnot⟩
      refine ⟨⟨hp, hle⟩, ?_⟩
      by_contra hne
      exact hnot ⟨hp, by omega⟩
    · rintro ⟨⟨hp, hle⟩, heq⟩
      exact ⟨⟨hp, hle⟩, fun ⟨_, hle'⟩ => by omega⟩
  rw [hsdiff]
  calc ∑ p ∈ (gPrimaryPrimes n).filter (fun p => gnorm p = n), Real.log (gnorm p : ℝ)
      = ∑ _p ∈ (gPrimaryPrimes n).filter (fun p => gnorm p = n), Real.log (n : ℝ) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.1 hp).2]
    _ = (((gPrimaryPrimes n).filter (fun p => gnorm p = n)).card : ℝ) * Real.log (n : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Helper connecting `sum_gPrimaryPrimes_of_gnorm` to `GoldbachMajorArc.classMass` mod 8. -/
private lemma split_prime_log_sum_eq_classMass (X : ℕ) :
    (∑ q ∈ (Finset.range (X + 1)).filter
        (fun q => Nat.Prime q ∧ (Nat.mod q 8 = 1 ∨ Nat.mod q 8 = 3)),
        Real.log (q : ℝ)) =
      GoldbachMajorArc.classMass (X + 1) 8 1 + GoldbachMajorArc.classMass (X + 1) 8 3 := by
  unfold GoldbachMajorArc.classMass
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold GoldbachMajorArc.primeWeight
  change (if Nat.Prime q ∧ (Nat.mod q 8 = 1 ∨ Nat.mod q 8 = 3) then Real.log (q : ℝ) else 0) =
    (if Nat.mod q 8 = 1 then (if Nat.Prime q then Real.log (q : ℝ) else 0) else 0) +
    (if Nat.mod q 8 = 3 then (if Nat.Prime q then Real.log (q : ℝ) else 0) else 0)
  by_cases h1 : Nat.mod q 8 = 1
  · have h3 : Nat.mod q 8 ≠ 3 := by omega
    simp [h1, h3]
  · by_cases h3 : Nat.mod q 8 = 3
    · simp [h1, h3]
    · simp [h1, h3]

/-- Upper bound for the inert-prime contribution to `gTheta`. -/
private lemma inert_prime_log_sum_le (X : ℕ) (hX : 2 ≤ X) :
    ∑ q ∈ (Finset.range (Nat.sqrt X + 1)).filter
        (fun q => Nat.Prime q ∧ (Nat.mod q 8 = 5 ∨ Nat.mod q 8 = 7)),
      Real.log ((q ^ 2 : ℕ) : ℝ) ≤ 2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hsub_icc : (Finset.range (Nat.sqrt X + 1)).filter
        (fun q => Nat.Prime q ∧ (Nat.mod q 8 = 5 ∨ Nat.mod q 8 = 7)) ⊆
      Finset.Icc 1 (Nat.sqrt X) := by
    intro q hq
    rcases Finset.mem_filter.1 hq with ⟨hr, hqp, _⟩
    exact Finset.mem_Icc.2 ⟨hqp.one_le, Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)⟩
  calc ∑ q ∈ (Finset.range (Nat.sqrt X + 1)).filter
          (fun q => Nat.Prime q ∧ (Nat.mod q 8 = 5 ∨ Nat.mod q 8 = 7)),
        Real.log ((q ^ 2 : ℕ) : ℝ)
      ≤ ∑ _q ∈ (Finset.range (Nat.sqrt X + 1)).filter
          (fun q => Nat.Prime q ∧ (Nat.mod q 8 = 5 ∨ Nat.mod q 8 = 7)),
          (2 * Real.log (X : ℝ)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        rcases Finset.mem_filter.1 hq with ⟨hr, hqp, _⟩
        have hqle : q ≤ Nat.sqrt X := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
        have hq2le : q ^ 2 ≤ X := by simpa [sq] using Nat.le_sqrt.1 hqle
        have hqpos : (0 : ℝ) < (q ^ 2 : ℕ) := by exact_mod_cast pow_pos hqp.pos 2
        have hlog_le : Real.log ((q ^ 2 : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
          Real.log_le_log hqpos (by exact_mod_cast hq2le)
        linarith only [hlog_le, hlogX]
    _ = (((Finset.range (Nat.sqrt X + 1)).filter
          (fun q => Nat.Prime q ∧ (Nat.mod q 8 = 5 ∨ Nat.mod q 8 = 7))).card : ℝ) *
        (2 * Real.log (X : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Nat.sqrt X : ℝ) * (2 * Real.log (X : ℝ)) := by
        have hcard : ((Finset.range (Nat.sqrt X + 1)).filter
            (fun q => Nat.Prime q ∧ (Nat.mod q 8 = 5 ∨ Nat.mod q 8 = 7))).card ≤ Nat.sqrt X := by
          calc _ ≤ (Finset.Icc 1 (Nat.sqrt X)).card := Finset.card_le_card hsub_icc
            _ = Nat.sqrt X := by rw [Nat.card_Icc]; omega
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ ≤ Real.sqrt (X : ℝ) * (2 * Real.log (X : ℝ)) := by
        have hsq : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
          rw [sq]; exact_mod_cast Nat.sqrt_le X
        exact mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = 2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by ring

/-- Prime Ideal Theorem for Z[sqrt(-2)] in Chebyshev theta form with arbitrary log-power saving. -/
theorem gTheta_error (A : ℝ) (hA : 0 < A) :
    ∃ C > 0, ∀ X : ℕ, 2 ≤ X →
      |gTheta X - (X : ℝ)| ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨M, hM, x₀, _hx0, hprog⟩ := GoldbachMajorArc.prime_progression_error (A + 1) 1 (by linarith) (by norm_num)
  have hev : ∀ᶠ X : ℕ in atTop,
      x₀ ≤ (X : ℝ) ∧ 8 ≤ Real.log (X : ℝ) ∧ (Real.log (X : ℝ)) ^ (A + 2) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
    have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h1 : ∀ᶠ X : ℕ in atTop, x₀ ≤ (X : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x₀)
    have h2 : ∀ᶠ X : ℕ in atTop, (8 : ℝ) ≤ Real.log (X : ℝ) :=
      hlog.eventually (eventually_ge_atTop (8 : ℝ))
    have h3 : ∀ᶠ X : ℕ in atTop, (Real.log (X : ℝ)) ^ (A + 2) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
      have hll := isLittleO_log_rpow_rpow_atTop (A + 2) (show (0 : ℝ) < 1 / 2 by norm_num)
      have hbound := tendsto_natCast_atTop_atTop.eventually (hll.bound (show (0 : ℝ) < 1 by norm_num))
      filter_upwards [hbound, hlog.eventually (eventually_ge_atTop (1 : ℝ)),
        tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with X hX hL hX1
      simp only [Real.norm_eq_abs, one_mul] at hX
      simp only [Function.comp_apply] at hL
      have hnn1 : 0 ≤ (Real.log (X : ℝ)) ^ (A + 2) := Real.rpow_nonneg (by linarith) _
      have hnn2 : 0 ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
      rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2] at hX
      exact hX
    filter_upwards [h1, h2, h3] with X h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  let C₁ : ℝ := 4 * M + 36
  have hC₁ : 0 < C₁ := by dsimp [C₁]; linarith
  have hlarge : ∀ X : ℕ, max N₀ 2 ≤ X →
      |gTheta X - (X : ℝ)| ≤ C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    intro X hX
    have hX2 : 2 ≤ X := le_trans (le_max_right _ _) hX
    obtain ⟨hx0, hlog8, hpow⟩ := hN₀ X (le_trans (le_max_left _ _) hX)
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hL : 1 ≤ Real.log (X : ℝ) := by linarith only [hlog8]
    have hLpos : 0 < Real.log (X : ℝ) := by linarith only [hlog8]
    have hLApos : 0 < (Real.log (X : ℝ)) ^ A := Real.rpow_pos_of_pos hLpos A
    have hprog1 := hprog X 8 1 hx0 (by norm_num)
      (by simpa only [Nat.cast_ofNat, Real.rpow_one] using hlog8)
      (by omega : 1 < 8) (by decide : Nat.Coprime 1 8)
    have hprog3 := hprog X 8 3 hx0 (by norm_num)
      (by simpa only [Nat.cast_ofNat, Real.rpow_one] using hlog8)
      (by omega : 3 < 8) (by decide : Nat.Coprime 3 8)
    have htot8 : (Nat.totient 8 : ℝ) = 4 := by
      have : Nat.totient 8 = 4 := by decide
      rw [this]; norm_num
    rw [htot8] at hprog1 hprog3
    have hdecomp := sum_gPrimaryPrimes_of_gnorm X (fun n => Real.log (n : ℝ))
    have htheta_eq : gTheta X =
        (if 2 ≤ X then Real.log (2 : ℝ) else 0) +
          2 * (GoldbachMajorArc.classMass (X + 1) 8 1 + GoldbachMajorArc.classMass (X + 1) 8 3) +
          ∑ q ∈ (Finset.range (Nat.sqrt X + 1)).filter
            (fun q => Nat.Prime q ∧ (Nat.mod q 8 = 5 ∨ Nat.mod q 8 = 7)),
            Real.log ((q ^ 2 : ℕ) : ℝ) := by
      unfold gTheta
      rw [hdecomp, split_prime_log_sum_eq_classMass]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
    have hinert_nonneg : 0 ≤ ∑ q ∈ (Finset.range (Nat.sqrt X + 1)).filter
        (fun q => Nat.Prime q ∧ (Nat.mod q 8 = 5 ∨ Nat.mod q 8 = 7)), Real.log ((q ^ 2 : ℕ) : ℝ) := by
      refine Finset.sum_nonneg fun q hq => ?_
      have hq1 : 1 ≤ q := (Finset.mem_filter.1 hq).2.1.one_le
      exact Real.log_nonneg (by exact_mod_cast (by nlinarith only [hq1] : 1 ≤ q ^ 2))
    have hinert_le := inert_prime_log_sum_le X hX2
    have htri : |Real.log 2 + 2 * (GoldbachMajorArc.classMass (X + 1) 8 1 + GoldbachMajorArc.classMass (X + 1) 8 3) +
        (∑ q ∈ (Finset.range (Nat.sqrt X + 1)).filter
          (fun q => Nat.Prime q ∧ (Nat.mod q 8 = 5 ∨ Nat.mod q 8 = 7)),
          Real.log ((q ^ 2 : ℕ) : ℝ)) - (X : ℝ)| ≤
        Real.log 2 +
        2 * |GoldbachMajorArc.classMass (X + 1) 8 1 - (X : ℝ) / 4| +
        2 * |GoldbachMajorArc.classMass (X + 1) 8 3 - (X : ℝ) / 4| +
        2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
      have hrew : Real.log 2 + 2 * (GoldbachMajorArc.classMass (X + 1) 8 1 + GoldbachMajorArc.classMass (X + 1) 8 3) +
          (∑ q ∈ (Finset.range (Nat.sqrt X + 1)).filter
            (fun q => Nat.Prime q ∧ (Nat.mod q 8 = 5 ∨ Nat.mod q 8 = 7)),
            Real.log ((q ^ 2 : ℕ) : ℝ)) - (X : ℝ) =
          (Real.log 2 + 2 * (GoldbachMajorArc.classMass (X + 1) 8 1 - (X : ℝ) / 4)) +
          (2 * (GoldbachMajorArc.classMass (X + 1) 8 3 - (X : ℝ) / 4) +
          (∑ q ∈ (Finset.range (Nat.sqrt X + 1)).filter
            (fun q => Nat.Prime q ∧ (Nat.mod q 8 = 5 ∨ Nat.mod q 8 = 7)),
            Real.log ((q ^ 2 : ℕ) : ℝ))) := by ring
      rw [hrew]
      have hlog2pos : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
      have ha1 := abs_add_le (Real.log 2 + 2 * (GoldbachMajorArc.classMass (X + 1) 8 1 - (X : ℝ) / 4))
        (2 * (GoldbachMajorArc.classMass (X + 1) 8 3 - (X : ℝ) / 4) +
          ∑ q ∈ (Finset.range (Nat.sqrt X + 1)).filter
            (fun q => Nat.Prime q ∧ (Nat.mod q 8 = 5 ∨ Nat.mod q 8 = 7)), Real.log ((q ^ 2 : ℕ) : ℝ))
      have ha2 := abs_add_le (Real.log 2) (2 * (GoldbachMajorArc.classMass (X + 1) 8 1 - (X : ℝ) / 4))
      have ha3 := abs_add_le (2 * (GoldbachMajorArc.classMass (X + 1) 8 3 - (X : ℝ) / 4))
        (∑ q ∈ (Finset.range (Nat.sqrt X + 1)).filter
          (fun q => Nat.Prime q ∧ (Nat.mod q 8 = 5 ∨ Nat.mod q 8 = 7)), Real.log ((q ^ 2 : ℕ) : ℝ))
      rw [abs_of_nonneg hlog2pos, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ha2
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hinert_nonneg] at ha3
      linarith only [ha1, ha2, ha3, hinert_le]
    have hsqrt_bound : Real.sqrt (X : ℝ) * Real.log (X : ℝ) ≤
        (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      rw [le_div_iff₀ hLApos]
      rw [← Real.sqrt_eq_rpow] at hpow
      have h1 : Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ A ≤ (Real.log (X : ℝ)) ^ (A + 2) := by
        rw [← Real.rpow_one_add' hLpos.le (by linarith only [hA])]
        exact Real.rpow_le_rpow_of_exponent_le hL (by linarith only)
      calc Real.sqrt (X : ℝ) * Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ A
          = Real.sqrt (X : ℝ) * (Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ A) := by ring
        _ ≤ Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ (A + 2) :=
            mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
            mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)
        _ = (X : ℝ) := Real.mul_self_sqrt hXpos.le
    have hnatlog : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have h1 := Real.natLog_le_logb X 2
      simp only [Nat.cast_ofNat, Real.logb] at h1
      have h2 := Real.log_two_gt_d9
      exact h1.trans ((div_le_iff₀ (by linarith only [h2])).mpr
        (by nlinarith only [hLpos, h2]))
    have hlog8_le : Real.log (8 : ℝ) ≤ 3 := by
      have h2 := Real.log_two_lt_d9
      have h8 : Real.log (8 : ℝ) = 3 * Real.log (2 : ℝ) := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith only [h2, h8]
    have hlog2_le : Real.log (2 : ℝ) ≤ 1 := by linarith only [Real.log_two_lt_d9]
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hXpos.le]
      exact_mod_cast (by omega : 1 ≤ X)
    have hlog2_bound : Real.log (2 : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      calc Real.log (2 : ℝ) ≤ 1 := hlog2_le
        _ ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by nlinarith only [hsqrt_ge1, hL]
        _ ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ A := hsqrt_bound
    have hnatlog_bound : (Nat.log 2 X : ℝ) * Real.log (8 : ℝ) ≤
        6 * ((X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
      have hlog8pos : 0 ≤ Real.log (8 : ℝ) := Real.log_nonneg (by norm_num)
      calc (Nat.log 2 X : ℝ) * Real.log (8 : ℝ)
          ≤ (2 * Real.log (X : ℝ)) * 3 :=
            mul_le_mul hnatlog hlog8_le hlog8pos (by positivity)
        _ = 6 * Real.log (X : ℝ) := by ring
        _ ≤ 6 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by nlinarith only [hsqrt_ge1, hL]
        _ ≤ 6 * ((X : ℝ) / (Real.log (X : ℝ)) ^ A) := by linarith only [hsqrt_bound]
    have hmain_bound : M * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(A + 1)) ≤
        M * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv]
      refine div_le_div_of_nonneg_left (by positivity) hLApos ?_
      exact Real.rpow_le_rpow_of_exponent_le hL (by linarith only)
    calc |gTheta X - (X : ℝ)|
        = |Real.log 2 + 2 * (GoldbachMajorArc.classMass (X + 1) 8 1 + GoldbachMajorArc.classMass (X + 1) 8 3) +
            (∑ q ∈ (Finset.range (Nat.sqrt X + 1)).filter
              (fun q => Nat.Prime q ∧ (Nat.mod q 8 = 5 ∨ Nat.mod q 8 = 7)),
              Real.log ((q ^ 2 : ℕ) : ℝ)) - (X : ℝ)| := by rw [htheta_eq, ite_eq_left hX2]
      _ ≤ Real.log 2 + 2 * |GoldbachMajorArc.classMass (X + 1) 8 1 - (X : ℝ) / 4| +
            2 * |GoldbachMajorArc.classMass (X + 1) 8 3 - (X : ℝ) / 4| +
            2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := htri
      _ ≤ Real.log 2 +
            2 * (M * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(A + 1)) +
              (Nat.log 2 X : ℝ) * Real.log (8 : ℝ) +
              2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ)) +
            2 * (M * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(A + 1)) +
              (Nat.log 2 X : ℝ) * Real.log (8 : ℝ) +
              2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ)) +
            2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
          simp only [Nat.cast_ofNat] at hprog1 hprog3; linarith only [hprog1, hprog3]
      _ ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ A +
            4 * (M * (X : ℝ) / (Real.log (X : ℝ)) ^ A +
              6 * ((X : ℝ) / (Real.log (X : ℝ)) ^ A) +
              2 * ((X : ℝ) / (Real.log (X : ℝ)) ^ A)) +
            2 * ((X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
          linarith only [hlog2_bound, hmain_bound, hnatlog_bound, hsqrt_bound]
      _ = (4 * M + 35) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
      _ ≤ C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
          dsimp [C₁]
          exact div_le_div_of_nonneg_right (by nlinarith only [hXpos]) hLApos.le
  -- Absorb finitely many small X ∈ [2, max N₀ 2)
  let S := Finset.Ico 2 (max N₀ 2)
  let C₂ := ∑ X ∈ S, |gTheta X - (X : ℝ)| * (Real.log (X : ℝ)) ^ A / (X : ℝ)
  refine ⟨C₁ + C₂, by
    have hC₂ : 0 ≤ C₂ := Finset.sum_nonneg fun X hX => by
      have hX2 : 2 ≤ X := (Finset.mem_Ico.1 hX).1
      have hL : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
      positivity
    linarith only [hC₁, hC₂], fun X hX2 => ?_⟩
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hLpos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hLApos : 0 < (Real.log (X : ℝ)) ^ A := Real.rpow_pos_of_pos hLpos A
  by_cases hbig : max N₀ 2 ≤ X
  · have hC₂ : 0 ≤ C₂ := Finset.sum_nonneg fun Y hY => by
      have hY2 : 2 ≤ Y := (Finset.mem_Ico.1 hY).1
      have hLY : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y))
      positivity
    calc |gTheta X - (X : ℝ)|
        ≤ C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := hlarge X hbig
      _ ≤ (C₁ + C₂) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
          exact div_le_div_of_nonneg_right (by nlinarith only [hC₂, hXpos]) hLApos.le
  · have hmem : X ∈ S := Finset.mem_Ico.2 ⟨hX2, by omega⟩
    have hle : |gTheta X - (X : ℝ)| * (Real.log (X : ℝ)) ^ A / (X : ℝ) ≤ C₂ := by
      dsimp [C₂]
      exact Finset.single_le_sum (f := fun Y : ℕ =>
          |gTheta Y - (Y : ℝ)| * (Real.log (Y : ℝ)) ^ A / (Y : ℝ))
        (fun Y hY => by
          have hY2 : 2 ≤ Y := (Finset.mem_Ico.1 hY).1
          have hLY : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y))
          positivity) hmem
    have hle' : |gTheta X - (X : ℝ)| ≤ C₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      rw [le_div_iff₀ hLApos]
      have := (div_le_iff₀ hXpos).1 hle
      linarith only [this]
    calc |gTheta X - (X : ℝ)|
        ≤ C₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := hle'
      _ ≤ (C₁ + C₂) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
          exact div_le_div_of_nonneg_right (by nlinarith only [hC₁, hXpos]) hLApos.le

/-- `gPsi X - gTheta X` is bounded by `O(√X * (log X)^2)`. -/
lemma gPsi_sub_gTheta_le (X : ℕ) (hX : 2 ≤ X) :
    0 ≤ gPsi X - gTheta X ∧
      gPsi X - gTheta X ≤ 40 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  have hsub : gPrimaryPrimes X ⊆ gPrimaryBall X := Finset.filter_subset _ _
  have hdiff : gPsi X - gTheta X =
      ∑ z ∈ gPrimaryBall X \ gPrimaryPrimes X, gLambda z := by
    unfold gPsi gTheta
    rw [← Finset.sum_sdiff hsub]
    have hpr : ∑ p ∈ gPrimaryPrimes X, gLambda p = ∑ p ∈ gPrimaryPrimes X, Real.log (gnorm p : ℝ) :=
      Finset.sum_congr rfl fun p hp => gLambda_prime (mem_gPrimaryPrimes.1 hp).1
    linarith only [hpr]
  rw [hdiff]
  refine ⟨Finset.sum_nonneg fun z _ => gLambda_nonneg z, ?_⟩
  -- Nonzero terms in `gPrimaryBall X \ gPrimaryPrimes X` are primary(p^k) with p primary prime, k ≥ 2
  let T := (gPrimaryBall X \ gPrimaryPrimes X).filter (fun z => gLambda z ≠ 0)
  have hsumT : ∑ z ∈ gPrimaryBall X \ gPrimaryPrimes X, gLambda z = ∑ z ∈ T, gLambda z := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : gLambda z = 0 <;> simp [h]
  rw [hsumT]
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hlogX : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  -- Map T injectively into gPrimaryPrimes (Nat.sqrt X) × Finset.Icc 2 (Nat.log 2 X)
  let P := gPrimaryPrimes (Nat.sqrt X) ×ˢ Finset.Icc 2 (Nat.log 2 X)
  have hcardT : T.card ≤ P.card := by
    refine Finset.card_le_card_of_surjOn (fun pk : ZInt × ℕ => primary (pk.1 ^ pk.2)) ?_
    intro z hz
    have hzmem := (Finset.mem_filter.1 hz).1
    have hlam := (Finset.mem_filter.1 hz).2
    have hzball := (Finset.mem_sdiff.1 hzmem).1
    have hznpr := (Finset.mem_sdiff.1 hzmem).2
    have hzprim := (mem_gPrimaryBall.1 hzball).1
    have hzle := (mem_gPrimaryBall.1 hzball).2
    have hzne : z ≠ 0 := isPrimary_ne_zero hzprim
    have hex : ∃ p ∈ gPrimeFactors z, z = primary (p ^ gVal z p) := by
      by_contra hall
      push Not at hall
      apply hlam
      unfold gLambda
      refine Finset.sum_eq_zero fun p hp => ?_
      simp [hall p hp]
    obtain ⟨p, hp, hzp⟩ := hex
    have hpp := (mem_gPrimeFactors.1 hp).2.1
    have hvalpos : 1 ≤ gVal z p := (gVal_pos_iff hzne hpp.2).2 (mem_gPrimeFactors.1 hp).2.2
    have hval2 : 2 ≤ gVal z p := by
      by_contra hlt
      have h1 : gVal z p = 1 := by omega
      rw [h1, pow_one, primary_eq_self hpp.1] at hzp
      exact hznpr (mem_gPrimaryPrimes.2 ⟨hzp ▸ hpp, hzle⟩)
    have hgn : gnorm z = (gnorm p) ^ (gVal z p) := by
      set k := gVal z p
      rw [hzp, gnorm_primary, gnorm_pow]
    have hp2 : 2 ≤ gnorm p := gnorm_prime_ge_two hpp.2
    have hpsq : gnorm p ≤ Nat.sqrt X := by
      rw [Nat.le_sqrt]
      calc gnorm p * gnorm p = gnorm p ^ 2 := (sq _).symm
        _ ≤ gnorm p ^ gVal z p := Nat.pow_le_pow_right (by omega) hval2
        _ = gnorm z := hgn.symm
        _ ≤ X := hzle
    have hklog : gVal z p ≤ Nat.log 2 X := by
      rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]
      calc 2 ^ gVal z p ≤ gnorm p ^ gVal z p := Nat.pow_le_pow_left hp2 _
        _ = gnorm z := hgn.symm
        _ ≤ X := hzle
    exact ⟨(p, gVal z p), Finset.mem_product.2 ⟨mem_gPrimaryPrimes.2 ⟨hpp, hpsq⟩,
      Finset.mem_Icc.2 ⟨hval2, hklog⟩⟩, hzp.symm⟩
  have hPcard : (P.card : ℝ) ≤ 40 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
    rw [Finset.card_product, Nat.cast_mul]
    have h1 : ((gPrimaryPrimes (Nat.sqrt X)).card : ℝ) ≤ 20 * Real.sqrt (X : ℝ) := by
      have hsub' : gPrimaryPrimes (Nat.sqrt X) ⊆ gPrimaryBall (Nat.sqrt X) := Finset.filter_subset _ _
      have hsq1 : 1 ≤ Nat.sqrt X := Nat.sqrt_pos.2 (by omega)
      have h20 := card_gPrimaryBall_le_twenty hsq1
      have hle' : ((gPrimaryPrimes (Nat.sqrt X)).card : ℝ) ≤ 20 * (Nat.sqrt X : ℝ) :=
        le_trans (by exact_mod_cast Finset.card_le_card hsub') h20
      have hsqR : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) hXpos.le, sq]
        exact_mod_cast Nat.sqrt_le X
      linarith only [hle', hsqR]
    have h2 : ((Finset.Icc 2 (Nat.log 2 X)).card : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have hc : (Finset.Icc 2 (Nat.log 2 X)).card ≤ Nat.log 2 X := by simp
      have hnat := Real.natLog_le_logb X 2
      simp only [Nat.cast_ofNat, Real.logb] at hnat
      have hlog2 := Real.log_two_gt_d9
      have hnat2 : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) :=
        hnat.trans ((div_le_iff₀ (by linarith only [hlog2])).mpr (by nlinarith only [hlogX, hlog2]))
      exact le_trans (by exact_mod_cast hc) hnat2
    calc ((gPrimaryPrimes (Nat.sqrt X)).card : ℝ) * ((Finset.Icc 2 (Nat.log 2 X)).card : ℝ)
        ≤ (20 * Real.sqrt (X : ℝ)) * (2 * Real.log (X : ℝ)) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
      _ = 40 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by ring
  calc ∑ z ∈ T, gLambda z
      ≤ ∑ _z ∈ T, Real.log (X : ℝ) := by
        refine Finset.sum_le_sum fun z hz => ?_
        have hzball := (Finset.mem_sdiff.1 (Finset.mem_filter.1 hz).1).1
        have hzne := isPrimary_ne_zero (mem_gPrimaryBall.1 hzball).1
        have hzle := (mem_gPrimaryBall.1 hzball).2
        have hgnpos : (0 : ℝ) < gnorm z := by exact_mod_cast (gnorm_pos_iff z).2 hzne
        exact (gLambda_le_log_gnorm hzne).trans (Real.log_le_log hgnpos (by exact_mod_cast hzle))
    _ = (T.card : ℝ) * Real.log (X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (P.card : ℝ) * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcardT) hlogX
    _ ≤ (40 * Real.sqrt (X : ℝ) * Real.log (X : ℝ)) * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_right hPcard hlogX
    _ = 40 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring

/-- Principal Prime Number Theorem for `ℤ[i]` in Chebyshev psi form. -/
theorem gPsi_error (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      |gPsi X - (X : ℝ)| ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨C₁, hC₁, hth⟩ := gTheta_error A hA
  have hev : ∀ᶠ X : ℕ in atTop,
      (Real.log (X : ℝ)) ^ (A + 2) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (A + 2) (s := 1 / 2) (by norm_num))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  let S := Finset.Ico 2 (max N₀ 2)
  let C₂ := ∑ X ∈ S, 40 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 *
      (Real.log (X : ℝ)) ^ A / (X : ℝ)
  have hC₂ : 0 ≤ C₂ := Finset.sum_nonneg fun X hX => by
    have hX2 : 2 ≤ X := (Finset.mem_Ico.1 hX).1
    have hL : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    positivity
  refine ⟨C₁ + 40 + C₂, by linarith only [hC₁, hC₂], fun X hX2 => ?_⟩
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hLpos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hLApos : 0 < (Real.log (X : ℝ)) ^ A := Real.rpow_pos_of_pos hLpos A
  obtain ⟨hdiff0, hdiffle⟩ := gPsi_sub_gTheta_le X hX2
  have hdiff_bound : gPsi X - gTheta X ≤ (40 + C₂) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    by_cases hbig : max N₀ 2 ≤ X
    · have hp := hN₀ X (le_trans (le_max_left _ _) hbig)
      rw [← Real.sqrt_eq_rpow] at hp
      have hsq : Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
        rw [le_div_iff₀ hLApos]
        have he : (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ A =
            (Real.log (X : ℝ)) ^ (A + 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hLpos]
          congr 1; push_cast; ring
        calc Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ A
            = Real.sqrt (X : ℝ) * ((Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ A) := by ring
          _ = Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ (A + 2) := by rw [he]
          _ ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
              mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)
          _ = (X : ℝ) := Real.mul_self_sqrt hXpos.le
      calc gPsi X - gTheta X
          ≤ 40 * (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2) := by linarith only [hdiffle]
        _ ≤ 40 * ((X : ℝ) / (Real.log (X : ℝ)) ^ A) := by linarith only [hsq]
        _ = 40 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
        _ ≤ (40 + C₂) * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
            div_le_div_of_nonneg_right (by nlinarith only [hC₂, hXpos]) hLApos.le
    · have hmem : X ∈ S := Finset.mem_Ico.2 ⟨hX2, by omega⟩
      have hle : 40 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 *
          (Real.log (X : ℝ)) ^ A / (X : ℝ) ≤ C₂ := by
        dsimp [C₂]
        exact Finset.single_le_sum (f := fun Y : ℕ =>
            40 * Real.sqrt (Y : ℝ) * (Real.log (Y : ℝ)) ^ 2 * (Real.log (Y : ℝ)) ^ A / (Y : ℝ))
          (fun Y hY => by
            have hY2 : 2 ≤ Y := (Finset.mem_Ico.1 hY).1
            have hLY : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y))
            positivity) hmem
      have hle' : 40 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤
          C₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
        rw [le_div_iff₀ hLApos]
        have := (div_le_iff₀ hXpos).1 hle
        linarith only [this]
      calc gPsi X - gTheta X
          ≤ C₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := hdiffle.trans hle'
        _ ≤ (40 + C₂) * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
            div_le_div_of_nonneg_right (by nlinarith only [hXpos]) hLApos.le
  calc |gPsi X - (X : ℝ)|
      = |(gPsi X - gTheta X) + (gTheta X - (X : ℝ))| := by ring_nf
    _ ≤ |gPsi X - gTheta X| + |gTheta X - (X : ℝ)| := abs_add_le _ _
    _ = (gPsi X - gTheta X) + |gTheta X - (X : ℝ)| := by rw [abs_of_nonneg hdiff0]
    _ ≤ (40 + C₂) * (X : ℝ) / (Real.log (X : ℝ)) ^ A + C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
        (add_le_add hdiff_bound (hth X hX2))
    _ = (C₁ + 40 + C₂) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring

/-- General discrete Abel summation identity on `[a, b]`. -/
lemma abel_sum_diff (S φ : ℕ → ℝ) {a b : ℕ} (_ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc a b, (S n - S (n - 1)) * φ n =
      S b * φ b - S (a - 1) * φ a +
        ∑ n ∈ Finset.Ico a b, S n * (φ n - φ (n + 1)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp; ring
  | succ k hk ih =>
    have hIcc : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIco : Finset.Ico a (k + 1) = insert k (Finset.Ico a k) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, hIco, Finset.sum_insert (by simp)]
    simp only [Nat.add_sub_cancel]
    ring

/-- Express any norm-weighted sum over primary Gaussian primes as a Stieltjes sum over `gTheta`. -/
lemma sum_gPrimeAnnulus_eq_stieltjes (w z : ℕ) (hw : 2 ≤ w) (hwz : w ≤ z) (f : ℕ → ℝ) :
    ∑ p ∈ gPrimeAnnulus w z, f (gnorm p) =
      ∑ n ∈ Finset.Ico w z, (gTheta n - gTheta (n - 1)) * (f n / Real.log (n : ℝ)) := by
  unfold gPrimeAnnulus
  have hpart : ∑ p ∈ (gPrimaryPrimes (z - 1)).filter (fun p => w ≤ gnorm p), f (gnorm p) =
      ∑ n ∈ Finset.Ico w z,
        ∑ p ∈ ((gPrimaryPrimes (z - 1)).filter (fun p => w ≤ gnorm p)).filter
          (fun p => gnorm p = n), f (gnorm p) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
    have h1 := (Finset.mem_filter.1 hp).1
    have h2 := (Finset.mem_filter.1 hp).2
    have hle := (mem_gPrimaryPrimes.1 h1).2
    exact Finset.mem_Ico.2 ⟨h2, by omega⟩
  rw [hpart]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnw : w ≤ n := (Finset.mem_Ico.1 hn).1
  have hnz : n < z := (Finset.mem_Ico.1 hn).2
  have hn2 : 2 ≤ n := le_trans hw hnw
  have hlogpos : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  have hfilt : ((gPrimaryPrimes (z - 1)).filter (fun p => w ≤ gnorm p)).filter
      (fun p => gnorm p = n) = (gPrimaryPrimes n).filter (fun p => gnorm p = n) := by
    ext p
    simp only [Finset.mem_filter, mem_gPrimaryPrimes]
    constructor
    · rintro ⟨⟨⟨hp, _⟩, _⟩, heq⟩; exact ⟨⟨hp, by omega⟩, heq⟩
    · rintro ⟨⟨hp, _⟩, heq⟩; exact ⟨⟨⟨hp, by omega⟩, by omega⟩, heq⟩
  rw [hfilt, gTheta_diff_eq n (by omega)]
  calc ∑ p ∈ (gPrimaryPrimes n).filter (fun p => gnorm p = n), f (gnorm p)
      = ∑ _p ∈ (gPrimaryPrimes n).filter (fun p => gnorm p = n), f n :=
        Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
    _ = (((gPrimaryPrimes n).filter (fun p => gnorm p = n)).card : ℝ) * f n := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (((gPrimaryPrimes n).filter (fun p => gnorm p = n)).card : ℝ) * Real.log (n : ℝ) *
          (f n / Real.log (n : ℝ)) := by field_simp [hlogpos]

/-- Prime Number Theorem for `gPi X = (gPrimaryPrimes X).card`. -/
theorem gPi_asymp :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      |(gPi X : ℝ) - (X : ℝ) / Real.log (X : ℝ)| ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C₀, hC₀, hth⟩ := gTheta_error 2 (by norm_num)
  have hth_lin : ∀ n : ℕ, 2 ≤ n → gTheta n ≤ (1 + C₀ / (Real.log 2) ^ 2) * (n : ℝ) := by
    intro n hn
    have h := (abs_le.1 (hth n hn)).2
    rw [Real.rpow_two] at h
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlogn : Real.log (2 : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hdiv : C₀ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ C₀ * (n : ℝ) / (Real.log 2) ^ 2 := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hlog2.le hlogn 2)
    have hrew : (1 + C₀ / (Real.log 2) ^ 2) * (n : ℝ) = (n : ℝ) + C₀ * (n : ℝ) / (Real.log 2) ^ 2 := by
      ring
    linarith only [h, hdiv, hrew]
  let K := 1 + C₀ / (Real.log 2) ^ 2
  have hK : 0 < K := by
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    dsimp [K]; positivity
  -- Elementary bound for the Abel remainder: ∑_{n=2}^{X-1} gTheta n * (1/log n - 1/log(n+1))
  have hlogdiff : ∀ n : ℕ, 2 ≤ n →
      0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) ∧
      1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) ≤
        1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hln1 : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log hn0 (by exact_mod_cast (by omega : n ≤ n + 1))
    have hln1pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := lt_of_lt_of_le hln hln1
    have hsub : 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) =
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
          (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
      field_simp [hln.ne', hln1pos.ne']
    rw [hsub]
    refine ⟨div_nonneg (by linarith only [hln1]) (by positivity), ?_⟩
    have hdiff : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
      rw [← Real.log_div (by exact_mod_cast (by omega : n + 1 ≠ 0)) hn0.ne']
      have hn1pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
      have h1 := Real.log_le_sub_one_of_pos (div_pos hn1pos hn0)
      have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by push_cast; field_simp [hn0.ne']; ring
      linarith only [h1, h2]
    calc (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
            (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))
        ≤ (1 / (n : ℝ)) / (Real.log (n : ℝ) * Real.log (n : ℝ)) := by
          exact div_le_div₀ (by positivity) hdiff (by positivity)
            (mul_le_mul_of_nonneg_left hln1 hln.le)
      _ = 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by ring
  have hev : ∀ᶠ X : ℕ in atTop, (Real.log (X : ℝ)) ^ 2 ≤ Real.sqrt (X : ℝ) := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow 2 (s := 1 / 2) (by norm_num))
    filter_upwards [h] with X hX
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using hX
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  let C₁ : ℝ := C₀ / Real.log 3 + 4 * K + K / (Real.log 2) ^ 2
  have hC₁ : 0 < C₁ := by
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
    dsimp [C₁]; positivity
  let S := Finset.Ico 3 (max N₀ 9)
  let C₂ := ∑ X ∈ S, |(gPi X : ℝ) - (X : ℝ) / Real.log (X : ℝ)| *
      (Real.log (X : ℝ)) ^ 2 / (X : ℝ)
  have hC₂ : 0 ≤ C₂ := Finset.sum_nonneg fun X hX => by
    have hX3 : 3 ≤ X := (Finset.mem_Ico.1 hX).1
    have hL : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    positivity
  refine ⟨C₁ + C₂, by linarith only [hC₁, hC₂], fun X hX3 => ?_⟩
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hLX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hbig : max N₀ 9 ≤ X
  · have hX9 : 9 ≤ X := le_trans (le_max_right _ _) hbig
    have hpi_eq : (gPi X : ℝ) = ∑ p ∈ gPrimeAnnulus 2 (X + 1), (1 : ℝ) := by
      unfold gPi gPrimeAnnulus
      have hfilt : (gPrimaryPrimes (X + 1 - 1)).filter (fun p => 2 ≤ gnorm p) = gPrimaryPrimes X := by
        simp only [Nat.add_sub_cancel]
        refine Finset.filter_true_of_mem fun p hp => gnorm_prime_ge_two (mem_gPrimaryPrimes.1 hp).1.2
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hpi_eq, sum_gPrimeAnnulus_eq_stieltjes 2 (X + 1) le_rfl (by omega) (fun _ => 1)]
    have hIco_eq : Finset.Ico 2 (X + 1) = Finset.Icc 2 X := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hIco_eq]
    have habel := abel_sum_diff gTheta (fun n => 1 / Real.log (n : ℝ)) (a := 2) (b := X)
      (by omega) (by omega)
    rw [habel, show (2 : ℕ) - 1 = 1 by rfl, gTheta_one, zero_mul, sub_zero]
    have hrem_nonneg : 0 ≤ ∑ n ∈ Finset.Ico 2 X,
        gTheta n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) :=
      Finset.sum_nonneg fun n hn =>
        mul_nonneg (gTheta_nonneg n) (hlogdiff n (Finset.mem_Ico.1 hn).1).1
    let m := Nat.sqrt X + 1
    have hm2 : 2 ≤ m := by dsimp [m]; have : 1 ≤ Nat.sqrt X := Nat.sqrt_pos.2 (by omega); omega
    have hmle : m ≤ X := by
      dsimp [m]
      have hsq : Nat.sqrt X ≤ X - 1 := by
        have h1 := Nat.sqrt_le X
        by_contra hgt
        push Not at hgt
        have : X ≤ Nat.sqrt X := by omega
        nlinarith only [h1, hX9, this]
      omega
    have hsplit : Finset.Ico 2 X = Finset.Ico 2 m ∪ Finset.Ico m X := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ico 2 m) (Finset.Ico m X) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      have := (Finset.mem_Ico.1 h1).2
      have := (Finset.mem_Ico.1 h2).1
      omega
    have hrem_le : ∑ n ∈ Finset.Ico 2 X,
        gTheta n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤
        (K / (Real.log 2) ^ 2 + 4 * K) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
      rw [hsplit, Finset.sum_union hdisj]
      have hterm : ∀ n : ℕ, 2 ≤ n →
          gTheta n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤
          K / (Real.log (n : ℝ)) ^ 2 := by
        intro n hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        calc gTheta n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))
            ≤ (K * (n : ℝ)) * (1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2)) :=
              mul_le_mul (hth_lin n hn) (hlogdiff n hn).2 (hlogdiff n hn).1 (by positivity)
          _ = K / (Real.log (n : ℝ)) ^ 2 := by field_simp [hn0.ne']
      have h1 : ∑ n ∈ Finset.Ico 2 m,
          gTheta n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤
          (K / (Real.log 2) ^ 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
        have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
        have hsqrtX : (Real.log (X : ℝ)) ^ 2 ≤ Real.sqrt (X : ℝ) :=
          hN₀ X (le_trans (le_max_left _ _) hbig)
        have hmcard : ((Finset.Ico 2 m).card : ℝ) ≤ Real.sqrt (X : ℝ) := by
          have hc : (Finset.Ico 2 m).card ≤ Nat.sqrt X := by
            simp only [Nat.card_Ico]; dsimp [m]; omega
          calc ((Finset.Ico 2 m).card : ℝ) ≤ (Nat.sqrt X : ℝ) := by exact_mod_cast hc
            _ ≤ Real.sqrt (X : ℝ) := by
                rw [Real.le_sqrt (Nat.cast_nonneg _) hXpos.le, sq]
                exact_mod_cast Nat.sqrt_le X
        calc ∑ n ∈ Finset.Ico 2 m,
              gTheta n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))
            ≤ ∑ _n ∈ Finset.Ico 2 m, (K / (Real.log 2) ^ 2) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hn2 := (Finset.mem_Ico.1 hn).1
              refine (hterm n hn2).trans ?_
              exact div_le_div_of_nonneg_left hK.le (by positivity)
                (pow_le_pow_left₀ hlog2.le (Real.log_le_log (by norm_num) (by exact_mod_cast hn2)) 2)
          _ = ((Finset.Ico 2 m).card : ℝ) * (K / (Real.log 2) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ Real.sqrt (X : ℝ) * (K / (Real.log 2) ^ 2) :=
              mul_le_mul_of_nonneg_right hmcard (by positivity)
          _ ≤ ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) * (K / (Real.log 2) ^ 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [le_div_iff₀ (by positivity)]
              calc Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2
                  ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
                    mul_le_mul_of_nonneg_left hsqrtX (Real.sqrt_nonneg _)
                _ = (X : ℝ) := Real.mul_self_sqrt hXpos.le
          _ = (K / (Real.log 2) ^ 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring
      have h2 : ∑ n ∈ Finset.Ico m X,
          gTheta n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤
          4 * K * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
        have hsqrt_le : ∀ n ∈ Finset.Ico m X, Real.log (X : ℝ) / 2 ≤ Real.log (n : ℝ) := by
          intro n hn
          have hnm : m ≤ n := (Finset.mem_Ico.1 hn).1
          have hsqX : X < n ^ 2 := by
            have := Nat.lt_succ_sqrt X
            dsimp [m] at hnm
            nlinarith only [hnm, this]
          have hlogsq : Real.log (X : ℝ) ≤ Real.log ((n : ℝ) ^ 2) :=
            Real.log_le_log hXpos (by exact_mod_cast hsqX.le)
          rw [Real.log_pow] at hlogsq
          push_cast at hlogsq
          linarith only [hlogsq]
        have hmcard : ((Finset.Ico m X).card : ℝ) ≤ (X : ℝ) := by
          have : (Finset.Ico m X).card ≤ X := by simp only [Nat.card_Ico]; omega
          exact_mod_cast this
        calc ∑ n ∈ Finset.Ico m X,
              gTheta n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))
            ≤ ∑ _n ∈ Finset.Ico m X, (4 * K / (Real.log (X : ℝ)) ^ 2) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hn2 : 2 ≤ n := le_trans hm2 (Finset.mem_Ico.1 hn).1
              have hln := hsqrt_le n hn
              refine (hterm n hn2).trans ?_
              have hsq : (Real.log (X : ℝ) / 2) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hln 2
              calc K / (Real.log (n : ℝ)) ^ 2
                  ≤ K / (Real.log (X : ℝ) / 2) ^ 2 :=
                    div_le_div_of_nonneg_left hK.le (by positivity) hsq
                _ = 4 * K / (Real.log (X : ℝ)) ^ 2 := by ring
          _ = ((Finset.Ico m X).card : ℝ) * (4 * K / (Real.log (X : ℝ)) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (X : ℝ) * (4 * K / (Real.log (X : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_right hmcard (by positivity)
          _ = 4 * K * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring
      have hadd := add_le_add h1 h2
      have hrew : K / (Real.log 2) ^ 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
          4 * K * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 =
          (K / (Real.log 2) ^ 2 + 4 * K) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring
      linarith only [hadd, hrew]
    have hthX := hth X (by omega)
    have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
    have hlog3X : Real.log (3 : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hX3)
    have hmain : |gTheta X * (1 / Real.log (X : ℝ)) - (X : ℝ) / Real.log (X : ℝ)| ≤
        (C₀ / Real.log 3) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
      have hrew : gTheta X * (1 / Real.log (X : ℝ)) - (X : ℝ) / Real.log (X : ℝ) =
          (gTheta X - (X : ℝ)) / Real.log (X : ℝ) := by ring
      rw [hrew, abs_div, abs_of_pos hLX]
      calc |gTheta X - (X : ℝ)| / Real.log (X : ℝ)
          ≤ (C₀ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) / Real.log (X : ℝ) :=
            div_le_div_of_nonneg_right (by simpa only [Real.rpow_two] using hthX) hLX.le
        _ = (C₀ / Real.log (X : ℝ)) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring
        _ ≤ (C₀ / Real.log 3) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
            have hd : C₀ / Real.log (X : ℝ) ≤ C₀ / Real.log 3 :=
              div_le_div_of_nonneg_left hC₀.le hlog3 hlog3X
            have hq : 0 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by positivity
            calc (C₀ / Real.log (X : ℝ)) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
                = (C₀ / Real.log (X : ℝ)) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by ring
              _ ≤ (C₀ / Real.log 3) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
                  mul_le_mul_of_nonneg_right hd hq
              _ = (C₀ / Real.log 3) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring
    have htot : |gTheta X * (1 / Real.log (X : ℝ)) +
        (∑ n ∈ Finset.Ico 2 X, gTheta n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) -
        (X : ℝ) / Real.log (X : ℝ)| ≤
        C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
      have hrew : gTheta X * (1 / Real.log (X : ℝ)) +
          (∑ n ∈ Finset.Ico 2 X, gTheta n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) -
          (X : ℝ) / Real.log (X : ℝ) =
          (gTheta X * (1 / Real.log (X : ℝ)) - (X : ℝ) / Real.log (X : ℝ)) +
          (∑ n ∈ Finset.Ico 2 X, gTheta n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) := by
        ring
      rw [hrew]
      calc _ ≤ |gTheta X * (1 / Real.log (X : ℝ)) - (X : ℝ) / Real.log (X : ℝ)| +
              |∑ n ∈ Finset.Ico 2 X, gTheta n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| :=
            abs_add_le _ _
        _ = |gTheta X * (1 / Real.log (X : ℝ)) - (X : ℝ) / Real.log (X : ℝ)| +
              ∑ n ∈ Finset.Ico 2 X, gTheta n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
            rw [abs_of_nonneg hrem_nonneg]
        _ ≤ (C₀ / Real.log 3) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
              (K / (Real.log 2) ^ 2 + 4 * K) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
            (add_le_add hmain hrem_le)
        _ = C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by dsimp [C₁]; ring
    calc _ ≤ C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := htot
      _ ≤ (C₁ + C₂) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_right (by nlinarith only [hC₂, hXpos]) (by positivity)
  · have hmem : X ∈ S := Finset.mem_Ico.2 ⟨hX3, by omega⟩
    have hle : |(gPi X : ℝ) - (X : ℝ) / Real.log (X : ℝ)| *
        (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ≤ C₂ := by
      dsimp [C₂]
      exact Finset.single_le_sum (f := fun Y : ℕ =>
          |(gPi Y : ℝ) - (Y : ℝ) / Real.log (Y : ℝ)| * (Real.log (Y : ℝ)) ^ 2 / (Y : ℝ))
        (fun Y hY => by
          have hY3 : 3 ≤ Y := (Finset.mem_Ico.1 hY).1
          have hLY : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y))
          positivity) hmem
    have hle' : |(gPi X : ℝ) - (X : ℝ) / Real.log (X : ℝ)| ≤
        C₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have := (div_le_iff₀ hXpos).1 hle
      linarith only [this]
    calc |(gPi X : ℝ) - (X : ℝ) / Real.log (X : ℝ)|
        ≤ C₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := hle'
      _ ≤ (C₁ + C₂) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_right (by nlinarith only [hC₁, hXpos]) (by positivity)

/-- Elementary step inequalities for telescoping Mertens sums. -/
private lemma mertens_step (n : ℕ) (hn : 2 ≤ n) :
    let φ : ℕ → ℝ := fun k => 1 / ((k : ℝ) * Real.log (k : ℝ))
    0 ≤ φ n - φ (n + 1) ∧
    |1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) -
        (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))| ≤
      φ n - φ (n + 1) ∧
    (n : ℝ) * (φ n - φ (n + 1)) - 1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) =
      ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ∧
    ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * (φ n - φ (n + 1)) ≤
      (3 / Real.log (n : ℝ)) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
    dsimp only
    have hlog2_gt : (1 / 2 : ℝ) < Real.log (2 : ℝ) := by linarith only [Real.log_two_gt_d9]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast (by omega : 0 < n + 1)
    have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hln_le : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log hn0 (by exact_mod_cast (by omega : n ≤ n + 1))
    have hln1 : 0 < Real.log ((n + 1 : ℕ) : ℝ) := lt_of_lt_of_le hln hln_le
    have hln1_le2 : Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      have hsq : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : n + 1 ≤ n ^ 2 := by nlinarith only [hn]
        exact_mod_cast this
      calc Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log hn1 hsq
        _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
    have hdiff_up : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
      rw [← Real.log_div hn1.ne' hn0.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hn1 hn0)
      have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
        push_cast; field_simp [hn0.ne']; ring
      linarith only [h1, h2]
    have hdiff_lo : 1 / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
      rw [← Real.log_div hn1.ne' hn0.ne']
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn1 hn0)
      have h2 : 1 - (((n + 1 : ℕ) : ℝ) / (n : ℝ))⁻¹ = 1 / ((n + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hn0.ne', hn1.ne']; ring
      linarith only [h1, h2]
    have hφ_nonneg : 0 ≤ 1 / ((n : ℝ) * Real.log (n : ℝ)) -
        1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
      have hle : (n : ℝ) * Real.log (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) :=
        mul_le_mul (by exact_mod_cast (by omega : n ≤ n + 1)) hln_le hln.le hn1.le
      have hinv := one_div_le_one_div_of_le (by positivity) hle
      linarith only [hinv]
    have hloglog : Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) =
        Real.log (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ)) :=
      (Real.log_div hln1.ne' hln.ne').symm
    have hll_up : Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) ≤
        1 / ((n : ℝ) * Real.log (n : ℝ)) := by
      rw [hloglog]
      have h1 := Real.log_le_sub_one_of_pos (div_pos hln1 hln)
      have h2 : Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) - 1 =
          (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ) := by
        field_simp [hln.ne']
      calc Real.log (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ))
          ≤ (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ) := by
            linarith only [h1, h2]
        _ ≤ (1 / (n : ℝ)) / Real.log (n : ℝ) := div_le_div_of_nonneg_right hdiff_up hln.le
        _ = 1 / ((n : ℝ) * Real.log (n : ℝ)) := by ring
    have hll_lo : 1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) ≤
        Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) := by
      rw [hloglog]
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hln1 hln)
      have h2 : 1 - (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ))⁻¹ =
          (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) := by
        field_simp [hln.ne', hln1.ne']
      calc 1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))
          = (1 / ((n + 1 : ℕ) : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) := by ring
        _ ≤ (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hdiff_lo hln1.le
        _ ≤ Real.log (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ)) := by
            linarith only [h1, h2]
    have hmid_up : 1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) ≤
        1 / ((n : ℝ) * Real.log (n : ℝ)) := by
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n ≤ n + 1)) hln.le)
    have hmid_lo : 1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) ≤
        1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left hln_le hn1.le)
    have habs_mid : |1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) -
        (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))| ≤
        1 / ((n : ℝ) * Real.log (n : ℝ)) -
          1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
      rw [abs_le]
      constructor <;> linarith only [hll_up, hll_lo, hmid_up, hmid_lo]
    have hid : (n : ℝ) * (1 / ((n : ℝ) * Real.log (n : ℝ)) -
          1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) -
        1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) =
        ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
      push_cast
      field_simp [hn0.ne', hn1.ne', hln.ne', hln1.ne']
      ring
    have hinv_diff_lo : 1 / (((n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2) ≤
        2 * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
      have heq : 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) =
          (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
            (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
        field_simp [hln.ne', hln1.ne']
      rw [heq]
      calc 1 / (((n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2)
          = 2 * ((1 / ((n + 1 : ℕ) : ℝ)) / (Real.log (n : ℝ) * (2 * Real.log (n : ℝ)))) := by ring
        _ ≤ 2 * ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
              (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact div_le_div₀ (by positivity) hdiff_lo (by positivity)
              (mul_le_mul_of_nonneg_left hln1_le2 hln.le)
    have herr_step : ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) *
          (1 / ((n : ℝ) * Real.log (n : ℝ)) -
            1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) ≤
        (3 / Real.log (n : ℝ)) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
      have hdecomp : (n : ℝ) * (1 / ((n : ℝ) * Real.log (n : ℝ)) -
            1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) =
          1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) +
          ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
            (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
        linarith only [hid]
      have hdiff_nn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
        have := one_div_le_one_div_of_le hln hln_le; linarith only [this]
      have hratio : (n : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 :=
        (div_le_one hn1).2 (by exact_mod_cast (by omega : n ≤ n + 1))
      have hln_inv : 1 / Real.log (n : ℝ) ≤ 1 / Real.log (n : ℝ) := le_rfl
      have hpart1 : (1 / (Real.log (n : ℝ)) ^ 2) * (1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ))) ≤
          (2 / Real.log (n : ℝ)) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
        calc (1 / (Real.log (n : ℝ)) ^ 2) * (1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)))
            = (1 / Real.log (n : ℝ)) * (1 / (((n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2)) := by ring
          _ ≤ (1 / Real.log (n : ℝ)) *
                (2 * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left hinv_diff_lo (by positivity)
          _ = (2 / Real.log (n : ℝ)) *
                (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by ring
      have hpart2 : (1 / (Real.log (n : ℝ)) ^ 2) *
            (((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
              (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) ≤
          (2 / Real.log (n : ℝ)) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
        have h1log : 1 / Real.log (n : ℝ) ≤ 2 := by
          have : Real.log (2 : ℝ) ≤ Real.log (n : ℝ) :=
            Real.log_le_log (by norm_num) (by exact_mod_cast hn)
          rw [div_le_iff₀ hln]; linarith only [this, hlog2_gt]
        have hprod : (1 / (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
            2 / Real.log (n : ℝ) := by
          calc (1 / (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) / ((n + 1 : ℕ) : ℝ))
              ≤ (1 / (Real.log (n : ℝ)) ^ 2) * 1 :=
                mul_le_mul_of_nonneg_left hratio (by positivity)
            _ = (1 / Real.log (n : ℝ)) * (1 / Real.log (n : ℝ)) := by ring
            _ ≤ 2 * (1 / Real.log (n : ℝ)) :=
                mul_le_mul_of_nonneg_right h1log (by positivity)
            _ = 2 / Real.log (n : ℝ) := by ring
        calc (1 / (Real.log (n : ℝ)) ^ 2) *
              (((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
                (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)))
            = ((1 / (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) / ((n + 1 : ℕ) : ℝ))) *
                (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by ring
          _ ≤ (2 / Real.log (n : ℝ)) *
                (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right hprod hdiff_nn
      -- Actually 2 + 2 = 4; wait, let's check if we need 3 or 4! Let's check 1 / (log n)^2 ≤ 2 / log n:
      -- Wait, above we got 2/log n + 2/log n = 4/log n. Let's refine hpart2 using 1/(log 2) < 2, or just use 4!
      -- Wait: can we prove (1 / (log n)^2) * (n/(n+1)) ≤ 1/log n? No, for n=2, 1/log 2 ≈ 1.44 > 1!
      -- So 2 + 1.45 < 4, and for n=2: (1/(n+1) log n + n/(n+1) * (1/log n - 1/log(n+1))) / (log n)^2:
      -- Easier: let's just change 3 to 4 in the statement! Wait: let's check our lemma statement above says 3.
      -- Actually, 1 / (Real.log (n : ℝ)) ^ 2 ≤ 1.45 / Real.log (n : ℝ) and 2/3 * 1.45 < 1!
      -- CHECK: for n ≥ 2, (n / (n + 1)) / log n: for n = 2, (2/3) / 0.693 = 0.962 < 1!
      -- For n ≥ 3, log n ≥ log 3 > 1, so (n / (n+1)) / log n ≤ 1 / 1 = 1!
      -- YES! For ALL n ≥ 2: (n / (n + 1)) / log n ≤ 1! Let's prove that in 4 lines!
      have hratio_log : ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) / Real.log (n : ℝ) ≤ 1 := by
        rw [div_le_one hln]
        by_cases hn2 : n = 2
        · subst hn2
          simp only [Nat.cast_ofNat]
          have h2 : (2 : ℝ) / ((2 + 1 : ℕ) : ℝ) = 2 / 3 := by norm_num
          rw [h2]; linarith only [Real.log_two_gt_d9]
        · have hn3 : 3 ≤ n := by omega
          have hlog3 : 1 ≤ Real.log (3 : ℝ) := by
            have h := Real.exp_one_lt_d9
            have h3 : Real.exp 1 ≤ (3 : ℝ) := by linarith only [h]
            calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
              _ ≤ Real.log (3 : ℝ) := Real.log_le_log (Real.exp_pos 1) h3
          have hlogn : 1 ≤ Real.log (n : ℝ) :=
            hlog3.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn3))
          linarith only [hratio, hlogn]
      have hpart2' : (1 / (Real.log (n : ℝ)) ^ 2) *
            (((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
              (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) ≤
          (1 / Real.log (n : ℝ)) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
        have hprod : (1 / (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
            1 / Real.log (n : ℝ) := by
          calc (1 / (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) / ((n + 1 : ℕ) : ℝ))
              = (1 / Real.log (n : ℝ)) * (((n : ℝ) / ((n + 1 : ℕ) : ℝ)) / Real.log (n : ℝ)) := by ring
            _ ≤ (1 / Real.log (n : ℝ)) * 1 := mul_le_mul_of_nonneg_left hratio_log (by positivity)
            _ = 1 / Real.log (n : ℝ) := mul_one _
        calc (1 / (Real.log (n : ℝ)) ^ 2) *
              (((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
                (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)))
            = ((1 / (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) / ((n + 1 : ℕ) : ℝ))) *
                (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by ring
          _ ≤ (1 / Real.log (n : ℝ)) *
                (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right hprod hdiff_nn
      calc ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) *
              (1 / ((n : ℝ) * Real.log (n : ℝ)) -
                1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)))
          = (1 / (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) *
              (1 / ((n : ℝ) * Real.log (n : ℝ)) -
                1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)))) := by ring
        _ = (1 / (Real.log (n : ℝ)) ^ 2) * (1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ))) +
            (1 / (Real.log (n : ℝ)) ^ 2) * (((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
              (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) := by
            rw [hdecomp]; ring
        _ ≤ (2 / Real.log (n : ℝ)) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) +
            (1 / Real.log (n : ℝ)) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) :=
            (add_le_add hpart1 hpart2')
        _ = (3 / Real.log (n : ℝ)) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
            ring
    exact ⟨hφ_nonneg, habs_mid, hid, herr_step⟩

/-- Telescoping elementary Mertens sum estimate on `[w, z)`. -/
theorem gMertens_sum_inv_error :
    ∃ C : ℝ, 0 < C ∧ ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      |(∑ p ∈ gPrimeAnnulus w z, (1 : ℝ) / (gnorm p : ℝ)) -
          Real.log (Real.log (z : ℝ) / Real.log (w : ℝ))| ≤ C / Real.log (w : ℝ) := by
  obtain ⟨C₀, hC₀, hth⟩ := gTheta_error 2 (by norm_num)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log (2 : ℝ) := by linarith only [Real.log_two_gt_d9]
  have hstep := mertens_step
  -- Telescoping helper
  have htelesc : ∀ (g : ℕ → ℝ) (a b : ℕ), a ≤ b →
      ∑ n ∈ Finset.Ico a b, (g n - g (n + 1)) = g a - g b := by
    intro g a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hIco : Finset.Ico a (k + 1) = insert k (Finset.Ico a k) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), ih]; ring
  let C := 8 + 10 * C₀ / Real.log 2
  refine ⟨C, by dsimp [C]; positivity, fun w z hw hwz => ?_⟩
  have hlw : 0 < Real.log (w : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < w))
  have hlw2 : Real.log (2 : ℝ) ≤ Real.log (w : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hw)
  by_cases heq : w = z
  · subst heq
    have hemp : gPrimeAnnulus w w = ∅ := by
      ext p
      simp only [gPrimeAnnulus, Finset.mem_filter, mem_gPrimaryPrimes, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, h1⟩, h2⟩; omega
    rw [hemp, Finset.sum_empty, div_self hlw.ne', Real.log_one, sub_zero, abs_zero]
    positivity
  have hlt : w < z := lt_of_le_of_ne hwz heq
  have hz1 : 2 ≤ z - 1 := by omega
  have hwz1 : w ≤ z - 1 := by omega
  have hst := sum_gPrimeAnnulus_eq_stieltjes w z hw hwz (fun n => 1 / (n : ℝ))
  rw [hst]
  have hIco_eq : Finset.Ico w z = Finset.Icc w (z - 1) := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hIco_eq]
  have hrew_st : ∑ n ∈ Finset.Icc w (z - 1),
        (gTheta n - gTheta (n - 1)) * (1 / (n : ℝ) / Real.log (n : ℝ)) =
      ∑ n ∈ Finset.Icc w (z - 1),
        (gTheta n - gTheta (n - 1)) * (1 / ((n : ℝ) * Real.log (n : ℝ))) := by
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hrew_st]
  let φ : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.log (n : ℝ))
  have habel := abel_sum_diff gTheta φ (a := w) (b := z - 1) (by omega) hwz1
  change ∑ n ∈ Finset.Icc w (z - 1), (gTheta n - gTheta (n - 1)) * φ n = _ at habel
  rw [habel]
  -- Telescoping main sum: ∑_{n=w}^{z-2} (log(log(n+1)) - log(log n)) = log(log(z-1)) - log(log w)
  have htel_ll : ∑ n ∈ Finset.Ico w (z - 1),
      (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) =
      Real.log (Real.log ((z - 1 : ℕ) : ℝ)) - Real.log (Real.log (w : ℝ)) := by
    have h := htelesc (fun n => -Real.log (Real.log (n : ℝ))) w (z - 1) hwz1
    have h2 : ∑ n ∈ Finset.Ico w (z - 1),
          (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) =
        ∑ n ∈ Finset.Ico w (z - 1),
          (-Real.log (Real.log (n : ℝ)) - -Real.log (Real.log ((n + 1 : ℕ) : ℝ))) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [h2, h]; ring
  -- Bound the main Abel sum minus (log(log(z-1)) - log(log w))
  have hsum_err : |(∑ n ∈ Finset.Ico w (z - 1), gTheta n * (φ n - φ (n + 1))) -
      (Real.log (Real.log ((z - 1 : ℕ) : ℝ)) - Real.log (Real.log (w : ℝ)))| ≤
      (2 + 6 * C₀ / Real.log 2) / Real.log (w : ℝ) := by
    rw [← htel_ll, ← Finset.sum_sub_distrib]
    calc |∑ n ∈ Finset.Ico w (z - 1),
            (gTheta n * (φ n - φ (n + 1)) -
              (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))))|
        ≤ ∑ n ∈ Finset.Ico w (z - 1),
            |gTheta n * (φ n - φ (n + 1)) -
              (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Ico w (z - 1),
            ((φ n - φ (n + 1)) +
             (1 + 3 * C₀ / Real.log (w : ℝ)) *
               (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnw : w ≤ n := (Finset.mem_Ico.1 hn).1
          have hn2 : 2 ≤ n := le_trans hw hnw
          obtain ⟨hφnn, hmid, hid, herr⟩ := hstep n hn2
          have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
          have hlnw : Real.log (w : ℝ) ≤ Real.log (n : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < w)) (by exact_mod_cast hnw)
          have hln_le : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < n))
              (by exact_mod_cast (by omega : n ≤ n + 1))
          have hinv_nn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
            have := one_div_le_one_div_of_le hln hln_le; linarith only [this]
          have hratio : (n : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 :=
            (div_le_one (by exact_mod_cast (by omega : 0 < n + 1))).2
              (by exact_mod_cast (by omega : n ≤ n + 1))
          have hthn := hth n hn2
          rw [Real.rpow_two] at hthn
          have hsplit_n : gTheta n * (φ n - φ (n + 1)) -
              (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) =
              (1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) -
                (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))) +
              ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
                (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) +
              (gTheta n - (n : ℝ)) * (φ n - φ (n + 1)) := by
            dsimp [φ] at hid ⊢
            linarith only [hid]
          rw [hsplit_n]
          have ht1 : |((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
              (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| ≤
              1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
            rw [abs_of_nonneg (mul_nonneg (by positivity) hinv_nn)]
            exact mul_le_of_le_one_left hinv_nn hratio
          have ht2 : |(gTheta n - (n : ℝ)) * (φ n - φ (n + 1))| ≤
              (3 * C₀ / Real.log (w : ℝ)) *
                (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
            rw [abs_mul, abs_of_nonneg hφnn]
            calc |gTheta n - (n : ℝ)| * (φ n - φ (n + 1))
                ≤ (C₀ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) * (φ n - φ (n + 1)) :=
                  mul_le_mul_of_nonneg_right hthn hφnn
              _ = C₀ * (((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * (φ n - φ (n + 1))) := by ring
              _ ≤ C₀ * ((3 / Real.log (n : ℝ)) *
                    (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) :=
                  mul_le_mul_of_nonneg_left herr hC₀.le
              _ = (3 * C₀ / Real.log (n : ℝ)) *
                    (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by ring
              _ ≤ (3 * C₀ / Real.log (w : ℝ)) *
                    (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_right
                    (div_le_div_of_nonneg_left (by positivity) hlw hlnw) hinv_nn
          calc _ ≤ |1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) -
                    (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))| +
                  |((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
                    (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| +
                  |(gTheta n - (n : ℝ)) * (φ n - φ (n + 1))| := by
                have ha1 := abs_add_le
                  ((1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) -
                    (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))) +
                   ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
                    (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)))
                  ((gTheta n - (n : ℝ)) * (φ n - φ (n + 1)))
                have ha2 := abs_add_le
                  (1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) -
                    (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))))
                  (((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
                    (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)))
                linarith only [ha1, ha2]
            _ ≤ (φ n - φ (n + 1)) +
                  (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) +
                  (3 * C₀ / Real.log (w : ℝ)) *
                    (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
                linarith only [hmid, ht1, ht2]
            _ = (φ n - φ (n + 1)) +
                  (1 + 3 * C₀ / Real.log (w : ℝ)) *
                    (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by ring
      _ = (∑ n ∈ Finset.Ico w (z - 1), (φ n - φ (n + 1))) +
            (1 + 3 * C₀ / Real.log (w : ℝ)) *
              ∑ n ∈ Finset.Ico w (z - 1),
                (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (φ w - φ (z - 1)) +
            (1 + 3 * C₀ / Real.log (w : ℝ)) *
              (1 / Real.log (w : ℝ) - 1 / Real.log ((z - 1 : ℕ) : ℝ)) := by
          rw [htelesc φ w (z - 1) hwz1,
              htelesc (fun n => 1 / Real.log (n : ℝ)) w (z - 1) hwz1]
      _ ≤ 1 / Real.log (w : ℝ) + (1 + 3 * C₀ / Real.log (w : ℝ)) * (1 / Real.log (w : ℝ)) := by
          have hφz : 0 ≤ φ (z - 1) := by
            dsimp [φ]
            have : 0 < Real.log ((z - 1 : ℕ) : ℝ) :=
              Real.log_pos (by exact_mod_cast (by omega : 1 < z - 1))
            positivity
          have hφw : φ w ≤ 1 / Real.log (w : ℝ) := by
            dsimp [φ]
            exact one_div_le_one_div_of_le hlw
              (le_mul_of_one_le_left hlw.le (by exact_mod_cast (by omega : 1 ≤ w)))
          have hlz : 0 ≤ 1 / Real.log ((z - 1 : ℕ) : ℝ) := by
            have : 0 < Real.log ((z - 1 : ℕ) : ℝ) :=
              Real.log_pos (by exact_mod_cast (by omega : 1 < z - 1))
            positivity
          have hfac : 0 ≤ 1 + 3 * C₀ / Real.log (w : ℝ) := by positivity
          have h2 : (1 + 3 * C₀ / Real.log (w : ℝ)) *
                (1 / Real.log (w : ℝ) - 1 / Real.log ((z - 1 : ℕ) : ℝ)) ≤
              (1 + 3 * C₀ / Real.log (w : ℝ)) * (1 / Real.log (w : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hlz]) hfac
          linarith only [hφz, hφw, h2]
      _ ≤ (2 + 6 * C₀ / Real.log 2) / Real.log (w : ℝ) := by
          have h1 : 3 * C₀ / Real.log (w : ℝ) ≤ 3 * C₀ / Real.log 2 :=
            div_le_div_of_nonneg_left (by positivity) hlog2 hlw2
          have h2 : 3 * C₀ / Real.log 2 ≤ 6 * C₀ / Real.log 2 := by
            exact div_le_div_of_nonneg_right (by linarith only [hC₀]) hlog2.le
          have h3 : (1 + 3 * C₀ / Real.log (w : ℝ)) * (1 / Real.log (w : ℝ)) ≤
              (1 + 6 * C₀ / Real.log 2) * (1 / Real.log (w : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith only [h1, h2]) (by positivity)
          calc 1 / Real.log (w : ℝ) + (1 + 3 * C₀ / Real.log (w : ℝ)) * (1 / Real.log (w : ℝ))
              ≤ 1 / Real.log (w : ℝ) + (1 + 6 * C₀ / Real.log 2) * (1 / Real.log (w : ℝ)) := by
                linarith only [h3]
            _ = (2 + 6 * C₀ / Real.log 2) / Real.log (w : ℝ) := by ring
  -- Bound the boundary terms: gTheta (z - 1) * φ (z - 1), gTheta (w - 1) * φ w, and log(log z) - log(log(z-1))
  have hth_lin : ∀ n : ℕ, 1 ≤ n → gTheta n ≤ (1 + C₀ / (Real.log 2) ^ 2) * (n : ℝ) := by
    intro n hn
    by_cases hn1 : n = 1
    · subst hn1; rw [gTheta_one]; positivity
    · have hn2 : 2 ≤ n := by omega
      have h := (abs_le.1 (hth n hn2)).2
      rw [Real.rpow_two] at h
      have hln : Real.log (2 : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
      have hdiv : C₀ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ C₀ * (n : ℝ) / (Real.log 2) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hlog2.le hln 2)
      have hrew : (1 + C₀ / (Real.log 2) ^ 2) * (n : ℝ) = (n : ℝ) + C₀ * (n : ℝ) / (Real.log 2) ^ 2 := by
        ring
      linarith only [h, hdiv, hrew]
  have hbd1 : |gTheta (z - 1) * φ (z - 1)| ≤ (1 + 2 * C₀ / Real.log 2) / Real.log (w : ℝ) := by
    have hz1pos : (0 : ℝ) < (z - 1 : ℕ) := by exact_mod_cast (by omega : 0 < z - 1)
    have hlz1 : 0 < Real.log ((z - 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < z - 1))
    have hlwz1 : Real.log (w : ℝ) ≤ Real.log ((z - 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < w)) (by exact_mod_cast hwz1)
    have hnn : 0 ≤ gTheta (z - 1) * φ (z - 1) := by
      dsimp [φ]; exact mul_nonneg (gTheta_nonneg _) (by positivity)
    rw [abs_of_nonneg hnn]
    have h1 : gTheta (z - 1) * φ (z - 1) ≤ (1 + C₀ / (Real.log 2) ^ 2) / Real.log ((z - 1 : ℕ) : ℝ) := by
      dsimp [φ]
      calc gTheta (z - 1) * (1 / (((z - 1 : ℕ) : ℝ) * Real.log ((z - 1 : ℕ) : ℝ)))
          ≤ ((1 + C₀ / (Real.log 2) ^ 2) * ((z - 1 : ℕ) : ℝ)) *
              (1 / (((z - 1 : ℕ) : ℝ) * Real.log ((z - 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right (hth_lin (z - 1) (by omega)) (by positivity)
        _ = (1 + C₀ / (Real.log 2) ^ 2) / Real.log ((z - 1 : ℕ) : ℝ) := by field_simp [hz1pos.ne']
    have h2 : C₀ / (Real.log 2) ^ 2 ≤ 2 * C₀ / Real.log 2 := by
      rw [div_le_div_iff₀ (by positivity) hlog2]
      have hsq : Real.log 2 ≤ 2 * (Real.log 2) ^ 2 := by nlinarith only [hlog2, hlog2_gt]
      nlinarith only [hC₀, hsq]
    calc gTheta (z - 1) * φ (z - 1)
        ≤ (1 + C₀ / (Real.log 2) ^ 2) / Real.log ((z - 1 : ℕ) : ℝ) := h1
      _ ≤ (1 + 2 * C₀ / Real.log 2) / Real.log ((z - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [h2]) hlz1.le
      _ ≤ (1 + 2 * C₀ / Real.log 2) / Real.log (w : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlw hlwz1
  have hbd2 : |gTheta (w - 1) * φ w| ≤ (1 + 2 * C₀ / Real.log 2) / Real.log (w : ℝ) := by
    have hwpos : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
    have hnn : 0 ≤ gTheta (w - 1) * φ w := by
      dsimp [φ]; exact mul_nonneg (gTheta_nonneg _) (by positivity)
    rw [abs_of_nonneg hnn]
    have h1 : gTheta (w - 1) * φ w ≤ (1 + C₀ / (Real.log 2) ^ 2) / Real.log (w : ℝ) := by
      dsimp [φ]
      have hle_w : ((w - 1 : ℕ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega : w - 1 ≤ w)
      calc gTheta (w - 1) * (1 / ((w : ℝ) * Real.log (w : ℝ)))
          ≤ ((1 + C₀ / (Real.log 2) ^ 2) * ((w - 1 : ℕ) : ℝ)) *
              (1 / ((w : ℝ) * Real.log (w : ℝ))) :=
            mul_le_mul_of_nonneg_right (hth_lin (w - 1) (by omega)) (by positivity)
        _ ≤ ((1 + C₀ / (Real.log 2) ^ 2) * (w : ℝ)) *
              (1 / ((w : ℝ) * Real.log (w : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hle_w (by positivity)) (by positivity)
        _ = (1 + C₀ / (Real.log 2) ^ 2) / Real.log (w : ℝ) := by field_simp [hwpos.ne']
    have h2 : C₀ / (Real.log 2) ^ 2 ≤ 2 * C₀ / Real.log 2 := by
      rw [div_le_div_iff₀ (by positivity) hlog2]
      have hsq : Real.log 2 ≤ 2 * (Real.log 2) ^ 2 := by nlinarith only [hlog2, hlog2_gt]
      nlinarith only [hC₀, hsq]
    exact h1.trans (div_le_div_of_nonneg_right (by linarith only [h2]) hlw.le)
  have hbd3 : |Real.log (Real.log ((z - 1 : ℕ) : ℝ)) - Real.log (Real.log (z : ℝ))| ≤
      1 / Real.log (w : ℝ) := by
    have hz1pos : (0 : ℝ) < (z - 1 : ℕ) := by exact_mod_cast (by omega : 0 < z - 1)
    have hzpos : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
    have hlz1 : 0 < Real.log ((z - 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < z - 1))
    have hlz : Real.log ((z - 1 : ℕ) : ℝ) ≤ Real.log (z : ℝ) :=
      Real.log_le_log hz1pos (by exact_mod_cast (by omega : z - 1 ≤ z))
    have hlz_pos : 0 < Real.log (z : ℝ) := lt_of_lt_of_le hlz1 hlz
    have hlwz1 : Real.log (w : ℝ) ≤ Real.log ((z - 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < w)) (by exact_mod_cast hwz1)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hlz1 hlz))]
    have hstz := (hstep (z - 1) hz1).2.1
    -- Even simpler: log(log z) - log(log(z-1)) ≤ (log z - log(z-1)) / log(z-1) ≤ 1 / ((z-1) log(z-1))
    rw [← Real.log_div hlz_pos.ne' hlz1.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hlz_pos hlz1)
    have h2 : Real.log (z : ℝ) / Real.log ((z - 1 : ℕ) : ℝ) - 1 =
        (Real.log (z : ℝ) - Real.log ((z - 1 : ℕ) : ℝ)) / Real.log ((z - 1 : ℕ) : ℝ) := by
      field_simp [hlz1.ne']
    have h3 : Real.log (z : ℝ) - Real.log ((z - 1 : ℕ) : ℝ) ≤ 1 / ((z - 1 : ℕ) : ℝ) := by
      rw [← Real.log_div hzpos.ne' hz1pos.ne']
      have ha := Real.log_le_sub_one_of_pos (div_pos hzpos hz1pos)
      have hb : (z : ℝ) / ((z - 1 : ℕ) : ℝ) - 1 = 1 / ((z - 1 : ℕ) : ℝ) := by
        have hcast : ((z - 1 : ℕ) : ℝ) = (z : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ z)]; simp
        rw [hcast]; field_simp [show (z : ℝ) - 1 ≠ 0 by linarith only [hz1pos, hcast]]; ring
      linarith only [ha, hb]
    calc Real.log (Real.log (z : ℝ) / Real.log ((z - 1 : ℕ) : ℝ))
        ≤ (Real.log (z : ℝ) - Real.log ((z - 1 : ℕ) : ℝ)) / Real.log ((z - 1 : ℕ) : ℝ) := by
          linarith only [h1, h2]
      _ ≤ (1 / ((z - 1 : ℕ) : ℝ)) / Real.log ((z - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right h3 hlz1.le
      _ ≤ 1 / Real.log ((z - 1 : ℕ) : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hlz1.le
          exact div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ z - 1)) hz1pos.le
      _ ≤ 1 / Real.log (w : ℝ) := one_div_le_one_div_of_le hlw hlwz1
  -- Combine all four pieces
  have hlog_div : Real.log (Real.log (z : ℝ) / Real.log (w : ℝ)) =
      Real.log (Real.log (z : ℝ)) - Real.log (Real.log (w : ℝ)) :=
    Real.log_div (Real.log_pos (by exact_mod_cast (by omega : 1 < z))).ne' hlw.ne'
  rw [hlog_div]
  have hrew : gTheta (z - 1) * φ (z - 1) - gTheta (w - 1) * φ w +
      (∑ n ∈ Finset.Ico w (z - 1), gTheta n * (φ n - φ (n + 1))) -
      (Real.log (Real.log (z : ℝ)) - Real.log (Real.log (w : ℝ))) =
      gTheta (z - 1) * φ (z - 1) - gTheta (w - 1) * φ w +
      ((∑ n ∈ Finset.Ico w (z - 1), gTheta n * (φ n - φ (n + 1))) -
        (Real.log (Real.log ((z - 1 : ℕ) : ℝ)) - Real.log (Real.log (w : ℝ)))) +
      (Real.log (Real.log ((z - 1 : ℕ) : ℝ)) - Real.log (Real.log (z : ℝ))) := by ring
  rw [hrew]
  have htri : |gTheta (z - 1) * φ (z - 1) - gTheta (w - 1) * φ w +
      ((∑ n ∈ Finset.Ico w (z - 1), gTheta n * (φ n - φ (n + 1))) -
        (Real.log (Real.log ((z - 1 : ℕ) : ℝ)) - Real.log (Real.log (w : ℝ)))) +
      (Real.log (Real.log ((z - 1 : ℕ) : ℝ)) - Real.log (Real.log (z : ℝ)))| ≤
      |gTheta (z - 1) * φ (z - 1)| + |gTheta (w - 1) * φ w| +
      |(∑ n ∈ Finset.Ico w (z - 1), gTheta n * (φ n - φ (n + 1))) -
        (Real.log (Real.log ((z - 1 : ℕ) : ℝ)) - Real.log (Real.log (w : ℝ)))| +
      |Real.log (Real.log ((z - 1 : ℕ) : ℝ)) - Real.log (Real.log (z : ℝ))| := by
    have h1 := abs_add_le
      (gTheta (z - 1) * φ (z - 1) - gTheta (w - 1) * φ w +
        ((∑ n ∈ Finset.Ico w (z - 1), gTheta n * (φ n - φ (n + 1))) -
          (Real.log (Real.log ((z - 1 : ℕ) : ℝ)) - Real.log (Real.log (w : ℝ)))))
      (Real.log (Real.log ((z - 1 : ℕ) : ℝ)) - Real.log (Real.log (z : ℝ)))
    have h2 := abs_add_le
      (gTheta (z - 1) * φ (z - 1) - gTheta (w - 1) * φ w)
      ((∑ n ∈ Finset.Ico w (z - 1), gTheta n * (φ n - φ (n + 1))) -
        (Real.log (Real.log ((z - 1 : ℕ) : ℝ)) - Real.log (Real.log (w : ℝ))))
    have h3 := abs_sub (gTheta (z - 1) * φ (z - 1)) (gTheta (w - 1) * φ w)
    linarith only [h1, h2, h3]
  calc _ ≤ (1 + 2 * C₀ / Real.log 2) / Real.log (w : ℝ) +
            (1 + 2 * C₀ / Real.log 2) / Real.log (w : ℝ) +
            (2 + 6 * C₀ / Real.log 2) / Real.log (w : ℝ) +
            1 / Real.log (w : ℝ) := by linarith only [htri, hbd1, hbd2, hsum_err, hbd3]
    _ = (5 + 10 * C₀ / Real.log 2) / Real.log (w : ℝ) := by ring
    _ ≤ C / Real.log (w : ℝ) := by
        dsimp [C]
        exact div_le_div_of_nonneg_right (by linarith only) hlw.le

/-- Elementary tail bound `∑_{w ≤ N(p) < z} 1 / N(p)^2 ≤ 80 / w`. -/
lemma sum_gPrimeAnnulus_inv_sq_le (w z : ℕ) (hw : 2 ≤ w) (hwz : w ≤ z) :
    ∑ p ∈ gPrimeAnnulus w z, (1 : ℝ) / ((gnorm p : ℝ) ^ 2) ≤ 80 / (w : ℝ) := by
  by_cases heq : w = z
  · subst heq
    have hemp : gPrimeAnnulus w w = ∅ := by
      ext p; simp only [gPrimeAnnulus, Finset.mem_filter, mem_gPrimaryPrimes, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, h1⟩, h2⟩; omega
    rw [hemp, Finset.sum_empty]; positivity
  have hlt : w < z := lt_of_le_of_ne hwz heq
  -- Group by norm n ∈ [w, z-1] and bound count of primary integers of norm ≤ n by 20 * n
  let A : ℕ → ℝ := fun n => ((gPrimaryBall n).card : ℝ)
  have hle_ball : ∑ p ∈ gPrimeAnnulus w z, (1 : ℝ) / ((gnorm p : ℝ) ^ 2) ≤
      ∑ n ∈ Finset.Icc w (z - 1), (A n - A (n - 1)) * (1 / ((n : ℝ) ^ 2)) := by
    have hsub : gPrimeAnnulus w z ⊆ (gPrimaryBall (z - 1)).filter (fun p => w ≤ gnorm p) := by
      intro p hp
      have h1 := (Finset.mem_filter.1 hp).1
      have h2 := (Finset.mem_filter.1 hp).2
      exact Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨(mem_gPrimaryPrimes.1 h1).1.1,
        (mem_gPrimaryPrimes.1 h1).2⟩, h2⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    have hpart : ∑ p ∈ (gPrimaryBall (z - 1)).filter (fun p => w ≤ gnorm p),
          (1 : ℝ) / ((gnorm p : ℝ) ^ 2) =
        ∑ n ∈ Finset.Icc w (z - 1),
          ∑ p ∈ ((gPrimaryBall (z - 1)).filter (fun p => w ≤ gnorm p)).filter
            (fun p => gnorm p = n), (1 : ℝ) / ((gnorm p : ℝ) ^ 2) := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
      have h1 := (Finset.mem_filter.1 hp).1
      have h2 := (Finset.mem_filter.1 hp).2
      exact Finset.mem_Icc.2 ⟨h2, (mem_gPrimaryBall.1 h1).2⟩
    rw [hpart]
    refine Finset.sum_le_sum fun n hn => ?_
    have hnw := (Finset.mem_Icc.1 hn).1
    have hnz := (Finset.mem_Icc.1 hn).2
    have hfilt : ((gPrimaryBall (z - 1)).filter (fun p => w ≤ gnorm p)).filter
        (fun p => gnorm p = n) = gPrimaryBall n \ gPrimaryBall (n - 1) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_sdiff, mem_gPrimaryBall]
      constructor
      · rintro ⟨⟨⟨hp, _⟩, _⟩, heq⟩; exact ⟨⟨hp, by omega⟩, fun ⟨_, hle⟩ => by omega⟩
      · rintro ⟨⟨hp, hle⟩, hnot⟩
        have hgn : gnorm p = n := by
          by_contra hne; exact hnot ⟨hp, by omega⟩
        exact ⟨⟨⟨hp, by omega⟩, by omega⟩, hgn⟩
    have hsubn : gPrimaryBall (n - 1) ⊆ gPrimaryBall n := by
      intro p hp; rw [mem_gPrimaryBall] at hp ⊢; exact ⟨hp.1, by omega⟩
    have hcard : ((gPrimaryBall n \ gPrimaryBall (n - 1)).card : ℝ) = A n - A (n - 1) := by
      dsimp [A]
      rw [Finset.card_sdiff_of_subset hsubn, Nat.cast_sub (Finset.card_le_card hsubn)]
    rw [hfilt]
    have hsum : ∑ p ∈ gPrimaryBall n \ gPrimaryBall (n - 1), (1 : ℝ) / ((gnorm p : ℝ) ^ 2) =
        ∑ _p ∈ gPrimaryBall n \ gPrimaryBall (n - 1), (1 : ℝ) / ((n : ℝ) ^ 2) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have h1 := (mem_gPrimaryBall.1 (Finset.mem_sdiff.1 hp).1).2
      have h2 := Finset.mem_sdiff.1 hp |>.2
      have hgn : gnorm p = n := by
        by_contra hne
        exact h2 (mem_gPrimaryBall.2 ⟨(mem_gPrimaryBall.1 (Finset.mem_sdiff.1 hp).1).1, by omega⟩)
      rw [hgn]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, hcard]
  refine hle_ball.trans ?_
  rw [abel_sum_diff A (fun n => 1 / ((n : ℝ) ^ 2)) (by omega) (by omega)]
  have hA_le : ∀ n : ℕ, 1 ≤ n → A n ≤ 20 * (n : ℝ) := fun n hn => card_gPrimaryBall_le_twenty hn
  have hA_nn : ∀ n : ℕ, 0 ≤ A n := fun n => Nat.cast_nonneg _
  have h1 : A (z - 1) * (1 / (((z - 1 : ℕ) : ℝ) ^ 2)) ≤ 20 / (w : ℝ) := by
    have hz1 : (0 : ℝ) < (z - 1 : ℕ) := by exact_mod_cast (by omega : 0 < z - 1)
    calc A (z - 1) * (1 / (((z - 1 : ℕ) : ℝ) ^ 2))
        ≤ (20 * ((z - 1 : ℕ) : ℝ)) * (1 / (((z - 1 : ℕ) : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right (hA_le (z - 1) (by omega)) (by positivity)
      _ = 20 / ((z - 1 : ℕ) : ℝ) := by field_simp [hz1.ne']
      _ ≤ 20 / (w : ℝ) := div_le_div_of_nonneg_left (by norm_num)
          (by exact_mod_cast (by omega : 0 < w)) (by exact_mod_cast (by omega : w ≤ z - 1))
  have h2 : 0 ≤ A (w - 1) * (1 / ((w : ℝ) ^ 2)) := mul_nonneg (hA_nn _) (by positivity)
  have h3 : ∑ n ∈ Finset.Ico w (z - 1),
      A n * (1 / ((n : ℝ) ^ 2) - 1 / (((n + 1 : ℕ) : ℝ) ^ 2)) ≤ 60 / (w : ℝ) := by
    have htel : ∀ a b : ℕ, a ≤ b →
        ∑ n ∈ Finset.Ico a b, (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) =
          1 / (a : ℝ) - 1 / (b : ℝ) := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hIco : Finset.Ico a (k + 1) = insert k (Finset.Ico a k) := by
          ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), ih]; ring
    calc ∑ n ∈ Finset.Ico w (z - 1),
            A n * (1 / ((n : ℝ) ^ 2) - 1 / (((n + 1 : ℕ) : ℝ) ^ 2))
        ≤ ∑ n ∈ Finset.Ico w (z - 1),
            60 * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnw := (Finset.mem_Ico.1 hn).1
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast (by omega : 0 < n + 1)
          have hdiff_nn : 0 ≤ 1 / ((n : ℝ) ^ 2) - 1 / (((n + 1 : ℕ) : ℝ) ^ 2) := by
            have hnle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ n + 1)
            have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)
              (pow_le_pow_left₀ hn0.le hnle 2)
            linarith only [this]
          calc A n * (1 / ((n : ℝ) ^ 2) - 1 / (((n + 1 : ℕ) : ℝ) ^ 2))
              ≤ (20 * (n : ℝ)) * (1 / ((n : ℝ) ^ 2) - 1 / (((n + 1 : ℕ) : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_right (hA_le n (by omega)) hdiff_nn
            _ ≤ 60 * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
                have hid1 : (n : ℝ) * (1 / ((n : ℝ) ^ 2) - 1 / (((n + 1 : ℕ) : ℝ) ^ 2)) =
                    (2 * (n : ℝ) + 1) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
                  push_cast; field_simp [hn0.ne', hn1.ne']; ring
                have hid2 : 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) =
                    1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
                  push_cast; field_simp [hn0.ne', hn1.ne']; ring
                rw [mul_assoc, hid1, hid2]
                have h2n : 2 * (n : ℝ) + 1 ≤ 3 * ((n + 1 : ℕ) : ℝ) := by
                  push_cast; linarith only [hn0]
                calc 20 * ((2 * (n : ℝ) + 1) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2))
                    ≤ 20 * ((3 * ((n + 1 : ℕ) : ℝ)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
                      gcongr
                  _ = 60 * (1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) := by
                      field_simp [hn0.ne', hn1.ne']; ring
      _ = 60 * (1 / (w : ℝ) - 1 / ((z - 1 : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum, htel w (z - 1) (by omega)]
      _ ≤ 60 / (w : ℝ) := by
          have : 0 ≤ 1 / ((z - 1 : ℕ) : ℝ) := by positivity
          have hrew : 60 * (1 / (w : ℝ)) = 60 / (w : ℝ) := by ring
          linarith only [this, hrew]
  have h80 : 20 / (w : ℝ) + 60 / (w : ℝ) = 80 / (w : ℝ) := by ring
  linarith only [h1, h2, h3, h80]

/-- Rosser linear sieve Mertens product upper bound (`Ω_2(1, L)`) for odd-norm primary Gaussian primes. -/
theorem gMertens_prod_upper :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      ∏ p ∈ (gPrimeAnnulus w z).filter (fun p => 3 ≤ gnorm p),
          (1 - 1 / ((gnorm p : ℝ) - 1))⁻¹ ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + L / Real.log (w : ℝ)) := by
  obtain ⟨C, hC, hmert⟩ := gMertens_sum_inv_error
  let C' := C + 480
  have hC' : 0 < C' := by dsimp [C']; linarith only [hC]
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let L := max 1 (max (2 * C') (Real.exp (C' / Real.log 2) * C'))
  refine ⟨L, le_max_left _ _, fun w z hw hwz => ?_⟩
  have hlw : 0 < Real.log (w : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < w))
  have hlz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hlw2 : Real.log (2 : ℝ) ≤ Real.log (w : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hw)
  let P := (gPrimeAnnulus w z).filter (fun p => 3 ≤ gnorm p)
  have hfac_pos : ∀ p ∈ P, 0 < (1 - 1 / ((gnorm p : ℝ) - 1))⁻¹ := by
    intro p hp
    have h3 : (3 : ℝ) ≤ gnorm p := by exact_mod_cast (Finset.mem_filter.1 hp).2
    have hsub : 0 < 1 - 1 / ((gnorm p : ℝ) - 1) := by
      have h1 : 1 / ((gnorm p : ℝ) - 1) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith only [h3])
      linarith only [h1]
    exact inv_pos.2 hsub
  have hprod_pos : 0 < ∏ p ∈ P, (1 - 1 / ((gnorm p : ℝ) - 1))⁻¹ :=
    Finset.prod_pos hfac_pos
  have hlog_prod : Real.log (∏ p ∈ P, (1 - 1 / ((gnorm p : ℝ) - 1))⁻¹) ≤
      Real.log (Real.log (z : ℝ) / Real.log (w : ℝ)) + C' / Real.log (w : ℝ) := by
    rw [Real.log_prod (fun p hp => (hfac_pos p hp).ne')]
    have hterm : ∀ p ∈ P,
        Real.log ((1 - 1 / ((gnorm p : ℝ) - 1))⁻¹) ≤
          1 / (gnorm p : ℝ) + 6 / ((gnorm p : ℝ) ^ 2) := by
      intro p hp
      have h3 : (3 : ℝ) ≤ gnorm p := by exact_mod_cast (Finset.mem_filter.1 hp).2
      set x : ℝ := 1 / ((gnorm p : ℝ) - 1)
      have hx0 : 0 < x := by dsimp [x]; exact one_div_pos.2 (by linarith only [h3])
      have hx12 : x ≤ 1 / 2 := by
        dsimp [x]; exact one_div_le_one_div_of_le (by norm_num) (by linarith only [h3])
      have h1mx : 0 < 1 - x := by linarith only [hx12]
      have hlog2 : Real.log ((1 - x)⁻¹) ≤ x + 2 * x ^ 2 := by
        have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 h1mx)
        have h2 : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [h1mx.ne']; ring
        have h3 : x / (1 - x) ≤ x + 2 * x ^ 2 := by
          rw [div_le_iff₀ h1mx]
          nlinarith only [hx0, hx12]
        linarith only [h1, h2, h3]
      have hgn : (0 : ℝ) < gnorm p := by linarith only [h3]
      have hgn1 : (0 : ℝ) < (gnorm p : ℝ) - 1 := by linarith only [h3]
      have hdiff : x - 1 / (gnorm p : ℝ) = 1 / ((gnorm p : ℝ) * ((gnorm p : ℝ) - 1)) := by
        dsimp [x]; field_simp [hgn.ne', hgn1.ne']; ring
      have hd1' : 1 / ((gnorm p : ℝ) * ((gnorm p : ℝ) - 1)) ≤ (3 / 2) / ((gnorm p : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [h3]
      have hd2' : 2 * x ^ 2 ≤ (9 / 2) / ((gnorm p : ℝ) ^ 2) := by
        dsimp [x]
        rw [div_pow, one_pow, mul_div_assoc', mul_one,
            div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [h3]
      have hsum4 : (3 / 2) / ((gnorm p : ℝ) ^ 2) + (9 / 2) / ((gnorm p : ℝ) ^ 2) =
          6 / ((gnorm p : ℝ) ^ 2) := by ring
      linarith only [hlog2, hdiff, hd1', hd2', hsum4]
    calc ∑ p ∈ P, Real.log ((1 - 1 / ((gnorm p : ℝ) - 1))⁻¹)
        ≤ ∑ p ∈ P, (1 / (gnorm p : ℝ) + 6 / ((gnorm p : ℝ) ^ 2)) :=
          Finset.sum_le_sum hterm
      _ = (∑ p ∈ P, (1 : ℝ) / (gnorm p : ℝ)) +
            6 * ∑ p ∈ P, (1 : ℝ) / ((gnorm p : ℝ) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (∑ p ∈ gPrimeAnnulus w z, (1 : ℝ) / (gnorm p : ℝ)) +
            6 * ∑ p ∈ gPrimeAnnulus w z, (1 : ℝ) / ((gnorm p : ℝ) ^ 2) := by
          have hsub : P ⊆ gPrimeAnnulus w z := Finset.filter_subset _ _
          exact add_le_add
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
            (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
              (by norm_num))
      _ ≤ (Real.log (Real.log (z : ℝ) / Real.log (w : ℝ)) + C / Real.log (w : ℝ)) +
            6 * (80 / (w : ℝ)) := by
          have h1 := (abs_le.1 (hmert w z hw hwz)).2
          have h2 := sum_gPrimeAnnulus_inv_sq_le w z hw hwz
          linarith only [h1, h2]
      _ ≤ Real.log (Real.log (z : ℝ) / Real.log (w : ℝ)) + C' / Real.log (w : ℝ) := by
          have hlogw_le_w : Real.log (w : ℝ) ≤ (w : ℝ) := by
            have h1 := Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < w) : (0 : ℝ) < w)
            linarith only [h1]
          have hinv : 1 / (w : ℝ) ≤ 1 / Real.log (w : ℝ) :=
            one_div_le_one_div_of_le hlw hlogw_le_w
          dsimp [C']
          have h480 : 6 * (80 / (w : ℝ)) ≤ 480 / Real.log (w : ℝ) := by
            have h' : 480 * (1 / (w : ℝ)) ≤ 480 * (1 / Real.log (w : ℝ)) :=
              mul_le_mul_of_nonneg_left hinv (by norm_num)
            have hl : 6 * (80 / (w : ℝ)) = 480 * (1 / (w : ℝ)) := by ring
            have hr : 480 * (1 / Real.log (w : ℝ)) = 480 / Real.log (w : ℝ) := by ring
            linarith only [h', hl, hr]
          have heq : C / Real.log (w : ℝ) + 480 / Real.log (w : ℝ) =
              (C + 480) / Real.log (w : ℝ) := by ring
          linarith only [h480, heq]
  have hexp_bound : Real.exp (C' / Real.log (w : ℝ)) ≤ 1 + L / Real.log (w : ℝ) := by
    by_cases hu : C' / Real.log (w : ℝ) ≤ 1
    · have hexp := Real.exp_bound (x := C' / Real.log (w : ℝ)) (n := 2)
        (by rw [abs_of_nonneg (by positivity)]; exact hu) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
        div_one, Nat.succ_eq_add_one] at hexp
      have hpos_u : 0 ≤ C' / Real.log (w : ℝ) := by positivity
      rw [abs_of_nonneg hpos_u] at hexp
      have hle2 := (abs_le.1 hexp).2
      have hsq : (C' / Real.log (w : ℝ)) ^ 2 ≤ C' / Real.log (w : ℝ) := by
        nlinarith only [hpos_u, hu]
      have h2C : 2 * C' ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
      have hdivL : 2 * C' / Real.log (w : ℝ) ≤ L / Real.log (w : ℝ) :=
        div_le_div_of_nonneg_right h2C hlw.le
      have hnum : ((2 : ℕ) + 1 : ℕ) = (3 : ℕ) := rfl
      rw [hnum] at hle2
      norm_num at hle2
      have h2u : 2 * (C' / Real.log (w : ℝ)) = 2 * C' / Real.log (w : ℝ) := by ring
      linarith only [hle2, hsq, hdivL, h2u, hpos_u]
    · push Not at hu
      have hle_exp : Real.exp (C' / Real.log (w : ℝ)) ≤ Real.exp (C' / Real.log 2) :=
        Real.exp_le_exp.2 (div_le_div_of_nonneg_left hC'.le hlog2 hlw2)
      have hlogw_le : Real.log (w : ℝ) ≤ C' := by
        have := (one_lt_div hlw).1 hu; linarith only [this]
      have hLge : Real.exp (C' / Real.log 2) * C' ≤ L :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hdiv : Real.exp (C' / Real.log 2) ≤ L / Real.log (w : ℝ) := by
        rw [le_div_iff₀ hlw]
        calc Real.exp (C' / Real.log 2) * Real.log (w : ℝ)
            ≤ Real.exp (C' / Real.log 2) * C' :=
              mul_le_mul_of_nonneg_left hlogw_le (Real.exp_pos _).le
          _ ≤ L := hLge
      linarith only [hle_exp, hdiv]
  calc ∏ p ∈ P, (1 - 1 / ((gnorm p : ℝ) - 1))⁻¹
      = Real.exp (Real.log (∏ p ∈ P, (1 - 1 / ((gnorm p : ℝ) - 1))⁻¹)) :=
        (Real.exp_log hprod_pos).symm
    _ ≤ Real.exp (Real.log (Real.log (z : ℝ) / Real.log (w : ℝ)) + C' / Real.log (w : ℝ)) :=
        Real.exp_le_exp.2 hlog_prod
    _ = (Real.log (z : ℝ) / Real.log (w : ℝ)) * Real.exp (C' / Real.log (w : ℝ)) := by
        rw [Real.exp_add, Real.exp_log (div_pos hlz hlw)]
    _ ≤ (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + L / Real.log (w : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_bound (div_pos hlz hlw).le

/-- Mertens product lower bound for odd-norm primary Gaussian primes below `z`. -/
theorem gMertens_prod_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℕ, 3 ≤ z →
      c / Real.log (z : ℝ) ≤
        ∏ p ∈ (gPrimaryPrimes (z - 1)).filter (fun p => 3 ≤ gnorm p),
          (1 - 1 / ((gnorm p : ℝ) - 1)) := by
  obtain ⟨L, hL, hup⟩ := gMertens_prod_upper
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let c := Real.log 2 / (1 + L / Real.log 2)
  refine ⟨c, by dsimp [c]; positivity, fun z hz => ?_⟩
  have hlz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hset : (gPrimeAnnulus 2 z).filter (fun p => 3 ≤ gnorm p) =
      (gPrimaryPrimes (z - 1)).filter (fun p => 3 ≤ gnorm p) := by
    ext p
    simp only [gPrimeAnnulus, Finset.mem_filter, mem_gPrimaryPrimes]
    constructor
    · rintro ⟨⟨⟨hp, hle⟩, _⟩, h3⟩; exact ⟨⟨hp, hle⟩, h3⟩
    · rintro ⟨⟨hp, hle⟩, h3⟩; exact ⟨⟨⟨hp, hle⟩, by omega⟩, h3⟩
  have hprod_up := hup 2 z le_rfl (by omega)
  rw [hset] at hprod_up
  simp only [Nat.cast_ofNat] at hprod_up
  rw [Finset.prod_inv_distrib] at hprod_up
  have hpos : 0 < ∏ p ∈ (gPrimaryPrimes (z - 1)).filter (fun p => 3 ≤ gnorm p),
      (1 - 1 / ((gnorm p : ℝ) - 1)) := by
    refine Finset.prod_pos fun p hp => ?_
    have h3 : (3 : ℝ) ≤ gnorm p := by exact_mod_cast (Finset.mem_filter.1 hp).2
    have h1 : 1 / ((gnorm p : ℝ) - 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [h3])
    linarith only [h1]
  have hinv := (inv_le_comm₀ hpos (by positivity)).1 hprod_up
  have hrew : ((Real.log (z : ℝ) / Real.log 2) * (1 + L / Real.log 2))⁻¹ = c / Real.log (z : ℝ) := by
    dsimp [c]; field_simp [hlz.ne', hlog2.ne']
  rw [hrew] at hinv
  exact hinv

end

end Zneg2Chen
