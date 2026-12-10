import Mathlib
import Conjectures.Goldbach.Type2SixCellLossTail.LowBandIntegrals

/- Adapted from the project proof FrontierType2B3B4, including the mixed-band sieve of xuanyou-li, PR 2489 (Apache-2.0). The lower endpoint of the divisor band here is the Vaughan cutoff itself. -/

section

open SixCellLowScale DyadicMixedB4ArcGeometry SixCellLowEnergyTail
open SixCellLowPairIntegral SixCellLowTailScale

namespace SixCellLowNumericBudgets

noncomputable section

def finalScale (n : ℕ) (T : ℝ) : ℝ :=
  T ^ 5 * logBudget n ^ 7 * (n : ℝ) ^ (63 / 64 : ℝ)

def outsideScale (n : ℕ) : ℝ := (maximumStep n : ℝ) / Real.sqrt n

theorem maximumStep_real_positive (n : ℕ) (nPositive : 0 < n) : (0 : ℝ) < maximumStep n := by
  obtain ⟨rPositive, rB, bM, _⟩ := cutoffs_ordered n nPositive
  exact_mod_cast rPositive.trans (rB.trans bM)

theorem outsideScale_positive (n : ℕ) (nPositive : 0 < n) : 0 < outsideScale n :=
  div_pos (maximumStep_real_positive n nPositive) (Real.sqrt_pos_of_pos (by exact_mod_cast nPositive))

theorem outside_budget_le (n : ℕ) (nPositive : 0 < n) {T : ℝ} (TLower : 1 ≤ T) :
    let A := T ^ 2 * logBudget n
    let W := T * logBudget n
    (1 / 2) * (outsideScale n * (((n : ℝ) + 1) * A ^ 2) +
      (outsideScale n)⁻¹ * (128 * W ^ 2 * ((maximumStep n : ℝ) ^ 2 * logBudget n ^ 2 +
        (radius (maximumStep n))⁻¹ * (1 + Real.log (maximumStep n : ℝ)) ^ 3))) ≤ 600 * finalScale n T := by
  dsimp only
  let A := T ^ 2 * logBudget n
  let W := T * logBudget n
  let B := logBudget n
  let M := (maximumStep n : ℝ)
  let S := outsideScale n
  have mPositive : 0 < M := maximumStep_real_positive n nPositive
  have nLower : (1 : ℝ) ≤ n := by exact_mod_cast nPositive
  have nReal : (0 : ℝ) < n := by exact_mod_cast nPositive
  have root : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos_of_pos nReal
  have SPositive : 0 < S := outsideScale_positive n nPositive
  have BLower : 1 ≤ B := one_le_logBudget n
  have BNonnegative : 0 ≤ B := zero_le_one.trans BLower
  have TNonnegative : 0 ≤ T := zero_le_one.trans TLower
  have HNonnegative : 0 ≤ 1 + Real.log M := add_nonneg zero_le_one (Real.log_nonneg (by
    obtain ⟨rPositive, rB, bM, _⟩ := cutoffs_ordered n nPositive
    unfold M
    exact_mod_cast rPositive.trans (rB.trans bM)))
  have radiusInv : (radius (maximumStep n))⁻¹ = 8 * M ^ 2 := by unfold radius M; rw [one_div, inv_inv]
  have nDivSqrt : (n : ℝ) / Real.sqrt n = Real.sqrt n := by
    apply (div_eq_iff root.ne').mpr
    rw [← pow_two, Real.sq_sqrt nReal.le]
  have first : S * (((n : ℝ) + 1) * A ^ 2) ≤ 2 * Real.sqrt n * M * A ^ 2 := by
    calc
      _ ≤ S * ((2 * (n : ℝ)) * A ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [nLower]) (sq_nonneg _)) SPositive.le
      _ = _ := by
        change (M / Real.sqrt n) * ((2 * (n : ℝ)) * A ^ 2) = _
        calc
          _ = 2 * ((n : ℝ) / Real.sqrt n) * M * A ^ 2 := by ring
          _ = _ := by rw [nDivSqrt]
  have inner : M ^ 2 * B ^ 2 + (radius (maximumStep n))⁻¹ * (1 + Real.log M) ^ 3 ≤ 9 * M ^ 2 * B ^ 3 := by
    rw [radiusInv]
    calc
      _ ≤ M ^ 2 * B ^ 3 + (8 * M ^ 2) * B ^ 3 :=
        (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ BLower (by decide : 2 ≤ 3)) (sq_nonneg _))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ HNonnegative (one_add_log_step_le n nPositive) 3) (by positivity)))
      _ = _ := by ring
  have second : S⁻¹ * (128 * W ^ 2 * (M ^ 2 * B ^ 2 + (radius (maximumStep n))⁻¹ * (1 + Real.log M) ^ 3)) ≤
      1152 * Real.sqrt n * M * (W ^ 2 * B ^ 3) := by
    calc
      _ ≤ S⁻¹ * (128 * W ^ 2 * (9 * M ^ 2 * B ^ 3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left inner (by positivity)) (by positivity)
      _ = _ := by
        change (M / Real.sqrt n)⁻¹ * _ = _
        rw [inv_div]
        field_simp
        ring
  have aBound : A ^ 2 ≤ T ^ 5 * B ^ 7 := by
    unfold A
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul (pow_le_pow_right₀ TLower (by decide : 2 * 2 ≤ 5))
      (pow_le_pow_right₀ BLower (by decide : 2 ≤ 7)) (sq_nonneg _) (by positivity)
  have wBound : W ^ 2 * B ^ 3 ≤ T ^ 5 * B ^ 7 := by
    unfold W
    rw [mul_pow, mul_assoc, ← pow_add]
    exact mul_le_mul (pow_le_pow_right₀ TLower (by decide : 2 ≤ 5))
      (pow_le_pow_right₀ BLower (by decide : 2 + 3 ≤ 7)) (by positivity) (by positivity)
  change (1 / 2) * (S * (((n : ℝ) + 1) * A ^ 2) +
    S⁻¹ * (128 * W ^ 2 * (M ^ 2 * B ^ 2 + (radius (maximumStep n))⁻¹ * (1 + Real.log M) ^ 3))) ≤ _
  calc
    _ ≤ (1 / 2) * (2 * Real.sqrt n * M * A ^ 2 + 1152 * Real.sqrt n * M * (W ^ 2 * B ^ 3)) :=
      mul_le_mul_of_nonneg_left (add_le_add first second) (by norm_num)
    _ = (Real.sqrt n * M) * (A ^ 2 + 576 * (W ^ 2 * B ^ 3)) := by ring
    _ ≤ (n : ℝ) ^ (63 / 64 : ℝ) * (T ^ 5 * B ^ 7 + 576 * (T ^ 5 * B ^ 7)) :=
      mul_le_mul ((sqrt_mul_maximumStep_le n nPositive).trans (Real.rpow_le_rpow_of_exponent_le nLower (by norm_num : (31 / 32 : ℝ) ≤ 63 / 64)))
        (add_le_add aBound (mul_le_mul_of_nonneg_left wBound (by norm_num))) (by positivity) (by positivity)
    _ = 577 * finalScale n T := by unfold finalScale B; ring
    _ ≤ _ := by apply mul_le_mul_of_nonneg_right (by norm_num); unfold finalScale; positivity

theorem smoothing_budget_le (n : ℕ) (nPositive : 0 < n) {T : ℝ} (TLower : 1 ≤ T) :
    ((T ^ 2 * logBudget n) * (2 * Real.pi * (2 * radius (maximumStep n))) * T ^ 2 * (2 * (n : ℝ))) *
      ((maximumStep n : ℝ) * (T * logBudget n)) ≤ 16 * finalScale n T := by
  let M := (maximumStep n : ℝ)
  let B := logBudget n
  have nReal : (0 : ℝ) < n := by exact_mod_cast nPositive
  have nLower : (1 : ℝ) ≤ n := by exact_mod_cast nPositive
  have mPositive : 0 < M := maximumStep_real_positive n nPositive
  have TNonnegative : 0 ≤ T := zero_le_one.trans TLower
  have BLower : 1 ≤ B := one_le_logBudget n
  have BNonnegative : 0 ≤ B := zero_le_one.trans BLower
  have nDiv : (n : ℝ) / M ≤ 4 * (n : ℝ) ^ (63 / 64 : ℝ) := by
    have smaller : (n : ℝ) / M ≤ 4 * (n : ℝ) ^ (29 / 48 : ℝ) := by
      apply (div_le_iff₀ mPositive).mpr
      calc
        _ = (4 * (n : ℝ) ^ (29 / 48 : ℝ)) * ((n : ℝ) ^ (19 / 48 : ℝ) / 4) := by
          calc
            _ = (n : ℝ) ^ (29 / 48 : ℝ) * (n : ℝ) ^ (19 / 48 : ℝ) := by
              rw [← Real.rpow_add nReal]
              norm_num
            _ = _ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (maximumStep_divisor_lower n nPositive) (by positivity)
    exact smaller.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le nLower (by norm_num)) (by norm_num))
  calc
    _ = Real.pi * T ^ 5 * B ^ 2 * ((n : ℝ) / M) := by
      unfold radius
      change (T ^ 2 * B * (2 * Real.pi * (2 * (1 / (8 * M ^ 2)))) * T ^ 2 * (2 * (n : ℝ))) *
        (M * (T * B)) = _
      field_simp
      <;> ring
    _ ≤ (4 * T ^ 5 * B ^ 7) * (4 * (n : ℝ) ^ (63 / 64 : ℝ)) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right Real.pi_lt_four.le (by positivity))
        (pow_le_pow_right₀ BLower (by decide : 2 ≤ 7)) (by positivity) (by positivity)) nDiv (by positivity) (by positivity)
    _ = _ := by unfold finalScale B; ring

theorem primitive_replacement_budget_le (n : ℕ) (nLower : 2 ≤ n) {T : ℝ} (TLower : 1 ≤ T) :
    (16 * (lowCut n : ℝ) * T ^ 3 * (1 + T) * (Nat.log 2 n : ℝ) * Real.log n) *
      ((maximumStep n : ℝ) * (T * logBudget n)) ≤ 160 * finalScale n T := by
  let B := logBudget n
  have nPositive : 0 < n := by omega
  have nReal : (0 : ℝ) < n := by exact_mod_cast nPositive
  have nRealLower : (1 : ℝ) ≤ n := by exact_mod_cast nPositive
  have BLower : 1 ≤ B := one_le_logBudget n
  have BNonnegative : 0 ≤ B := zero_le_one.trans BLower
  have TNonnegative : 0 ≤ T := zero_le_one.trans TLower
  have logNonnegative : 0 ≤ Real.log n := Real.log_nonneg nRealLower
  have length : (lowCut n : ℝ) * (maximumStep n : ℝ) ≤ (n : ℝ) ^ (63 / 64 : ℝ) := by
    calc
      _ ≤ (n : ℝ) ^ (55 / 96 : ℝ) * (n : ℝ) ^ (19 / 48 : ℝ) :=
        mul_le_mul (Nat.floor_le (by positivity)) (maximumStep_le_power n nPositive) (Nat.cast_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add nReal]
        exact Real.rpow_le_rpow_of_exponent_le nRealLower (by norm_num)
  have tPow : T ^ 4 * (1 + T) ≤ 2 * T ^ 5 := by
    calc
      _ ≤ T ^ 4 * (2 * T) := mul_le_mul_of_nonneg_left (by linarith only [TLower]) (by positivity)
      _ = _ := by ring
  have lPow : (Nat.log 2 n : ℝ) * Real.log n * B ≤ 5 * B ^ 7 := by
    have h : (Nat.log 2 n : ℝ) ≤ 5 * B := by linarith only [natLog_succ_le nLower (le_refl n)]
    calc
      _ ≤ (5 * B) * B * B := mul_le_mul_of_nonneg_right
        (mul_le_mul h (log_le_logBudget nPositive le_rfl) logNonnegative (by positivity)) BNonnegative
      _ = 5 * B ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ BLower (by decide : 3 ≤ 7)) (by norm_num)
  calc
    _ = 16 * ((lowCut n : ℝ) * (maximumStep n : ℝ)) * (T ^ 4 * (1 + T)) *
        ((Nat.log 2 n : ℝ) * Real.log n * B) := by unfold B; ring
    _ ≤ 16 * (n : ℝ) ^ (63 / 64 : ℝ) * (2 * T ^ 5) * (5 * B ^ 7) := by
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left length (by norm_num)) tPow
        (by positivity) (by positivity)) lPow (by positivity) (by positivity)
    _ = _ := by unfold finalScale B; ring


end
end SixCellLowNumericBudgets

end

section

open Finset Filter

namespace SixCellLowDivisorGrowth

noncomputable section

/-- Adapted from goldbach-proofs PR #2468, revision
3d9be84b446f4e30f46b52e1c83dc7e49e4535d9 (Apache-2.0). -/
theorem divisorPower (K : ℕ) (hK : 0<K) :
    ∃ C : ℝ,1≤C ∧ ∀ n : ℕ, 0<n → (n.divisors.card:ℝ)^K ≤ C*n := by
  have hl := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) K (by norm_num : (1:ℝ)<2)).bound (by norm_num : (0:ℝ)<1)
  obtain ⟨E,hE⟩ := eventually_atTop.mp hl
  let c : ℝ := (2:ℝ)^K*((E:ℝ)+1)^K
  have hc : 1≤c := by
    dsimp [c]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E]))
  have small (e : ℕ) : ((e:ℝ)+1)^K ≤ c*(2:ℝ)^e := by
    by_cases he : e<E
    · have hle : ((e:ℝ)+1)^K ≤ ((E:ℝ)+1)^K := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show e+1≤E+1 by omega)) _
      have h2 : (1:ℝ)≤2^K := one_le_pow₀ (by norm_num)
      have h3 : (1:ℝ)≤2^e := one_le_pow₀ (by norm_num)
      exact hle.trans ((le_mul_of_one_le_left (by positivity) h2).trans (le_mul_of_one_le_right (by positivity) h3))
    · have hs := hE (e+1) (by omega)
      simp only [Function.comp_apply,Real.norm_eq_abs,Nat.cast_add,Nat.cast_one,abs_of_nonneg (pow_nonneg (by positivity : 0≤(e:ℝ)+1) K),abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) (e+1)),one_mul,pow_succ] at hs
      rw [abs_of_nonneg (by positivity)] at hs
      have hK1 : (2:ℝ)≤2^K := by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hK)
      have hE1 : (1:ℝ)≤((E:ℝ)+1)^K := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E])
      have hc2 : (2:ℝ)≤c := hK1.trans (le_mul_of_one_le_right (by positivity) hE1)
      exact hs.trans (by nlinarith [mul_le_mul_of_nonneg_right hc2 (by positivity : 0≤(2:ℝ)^e)])
  let P : ℕ := 2^K
  refine ⟨c^P,one_le_pow₀ hc,?_⟩
  intro n hn
  have hprod : (∏ p ∈ n.primeFactors,(p:ℝ)^(n.factorization p))=n := by
    exact_mod_cast (by simpa [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne' :
      (∏ p ∈ n.primeFactors,p^(n.factorization p))=n)
  have hlocal (p : ℕ) (hp : p∈n.primeFactors) :
      ((n.factorization p:ℝ)+1)^K ≤ (if p<P then c else 1)*(p:ℝ)^(n.factorization p) := by
    have h2 : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with h
    · exact (small _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h2 _) (by linarith))
    · rw [one_mul]
      have he : ∀ e : ℕ,(e:ℝ)+1 ≤ (2:ℝ)^e := by
        intro e; induction e with
        | zero => norm_num
        | succ e ih => push_cast; rw [pow_succ]; linarith [show (0:ℝ)≤e by positivity]
      calc
        _ ≤ ((2:ℝ)^n.factorization p)^K := pow_le_pow_left₀ (by positivity) (he _) _
        _ = ((2:ℝ)^K)^n.factorization p := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 2^K≤p by omega)) _
  have hcount : ((n.primeFactors.filter (·<P)).card)≤P := by
    have : n.primeFactors.filter (·<P)⊆range P := fun _ h => mem_range.mpr (mem_filter.mp h).2
    simpa using card_le_card this
  have hfactor : (∏ p ∈ n.primeFactors, if p<P then c else 1)≤c^P := by
    rw [←prod_filter,prod_const]; exact pow_le_pow_right₀ hc hcount
  rw [Nat.card_divisors hn.ne',Nat.cast_prod,←prod_pow]
  simp only [Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p<P then c else 1)*(p:ℝ)^(n.factorization p) :=
      prod_le_prod₀ (fun _ _ => by positivity) hlocal
    _ ≤ _ := by rw [prod_mul_distrib,hprod]; exact mul_le_mul_of_nonneg_right hfactor (by positivity)


end
end SixCellLowDivisorGrowth

end

section

open Filter Topology SixCellLowNumericBudgets SixCellLowDivisorGrowth SixCellLowEnergyTail

namespace SixCellLowFinalGrowth

noncomputable section

private theorem divisor_envelope : ∃ C : ℝ, 1 ≤ C ∧ ∀ n m : ℕ, m ≤ n →
    (m.divisors.card : ℝ) ≤ C * (n : ℝ) ^ (1 / 1024 : ℝ) := by
  obtain ⟨C, CLower, estimate⟩ := divisorPower 1024 (by decide)
  let p : ℝ := 1 / 1024
  have CNonnegative : 0 ≤ C := zero_le_one.trans CLower
  refine ⟨C ^ p, Real.one_le_rpow CLower (by norm_num [p]), fun n m upper => ?_⟩
  by_cases mPositive : 0 < m
  · have mReal : (m : ℝ) ≤ n := by exact_mod_cast upper
    have standard := (estimate m mPositive).trans (mul_le_mul_of_nonneg_left mReal CNonnegative)
    have powered := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg m.divisors.card) 1024) standard
      (show 0 ≤ p by norm_num [p])
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m.divisors.card),
      Real.mul_rpow CNonnegative (Nat.cast_nonneg n)] at powered
    norm_num [p] at powered ⊢
    exact powered
  · have mZero : m = 0 := by omega
    subst m
    simp only [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero]
    positivity

private theorem eventually_log_budget_le :
    ∀ᶠ n : ℕ in atTop, logBudget n ≤ (n : ℝ) ^ (1 / 1024 : ℝ) := by
  have limit : Tendsto (fun n : ℕ => Real.log n / (n : ℝ) ^ (1 / 1024 : ℝ)) atTop (𝓝 0) := by
    have realLimit := (isLittleO_log_rpow_rpow_atTop (1 : ℕ)
      (show (0 : ℝ) < 1 / 1024 by norm_num)).tendsto_div_nhds_zero
    simpa only [Real.rpow_one, Nat.cast_one, Function.comp_def] using
      realLimit.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2, limit.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)] with n hn small
  have nLower : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have nPositive : (0 : ℝ) < n := by linarith only [nLower]
  have logTwo := Real.log_le_log (by norm_num : (0 : ℝ) < 2) nLower
  have big : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith only [nLower])
      (show 0 ≤ (n : ℝ) + 1 by positivity)]
  have logSquare := Real.log_le_log (by positivity : 0 < (n : ℝ) + 2) big
  rw [Real.log_pow] at logSquare
  norm_num at logSquare
  have logBound : logBudget n ≤ 4 * Real.log n := by
    unfold logBudget
    linarith only [logSquare, logTwo, Real.log_two_gt_d9]
  have divided := (div_lt_iff₀ (Real.rpow_pos_of_pos nPositive _)).mp small
  exact logBound.trans (by linarith only [divided])

theorem eventually_finalScale_le {C e : ℝ} (CNonnegative : 0 ≤ C) (ePositive : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∃ T : ℝ, 1 ≤ T ∧ (∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) ∧
      C * finalScale n T ≤ e * (n : ℝ) := by
  obtain ⟨D, DLower, estimate⟩ := divisor_envelope
  let P := C * D ^ 5
  have DNonnegative : 0 ≤ D := zero_le_one.trans DLower
  have limit : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 256) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 256)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have scaledLimit : Tendsto (fun n : ℕ => P * (n : ℝ) ^ (-(1 / 256) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul limit
  filter_upwards [eventually_ge_atTop 1, eventually_log_budget_le, scaledLimit.eventually_lt_const ePositive]
    with n nLower logBound small
  let X := (n : ℝ) ^ (1 / 1024 : ℝ)
  let T := D * X
  have nOne : (1 : ℝ) ≤ n := by exact_mod_cast nLower
  have nPositive : (0 : ℝ) < n := zero_lt_one.trans_le nOne
  have XLower : 1 ≤ X := Real.one_le_rpow nOne (by norm_num)
  have TLower : 1 ≤ T := one_le_mul_of_one_le_of_one_le DLower XLower
  refine ⟨T, TLower, fun m upper => estimate n m upper, ?_⟩
  calc
    _ ≤ C * (T ^ 5 * X ^ 7 * (n : ℝ) ^ (63 / 64 : ℝ)) := by
      unfold finalScale
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (one_le_logBudget n)) logBound 7)
          (by positivity)) (by positivity)) CNonnegative
    _ = P * (X ^ 12 * (n : ℝ) ^ (63 / 64 : ℝ)) := by unfold T P; ring
    _ = P * (n : ℝ) ^ (255 / 256 : ℝ) := by
      unfold X
      rw [← Real.rpow_natCast, ← Real.rpow_mul nPositive.le, ← Real.rpow_add nPositive]
      norm_num
    _ = (P * (n : ℝ) ^ (-(1 / 256) : ℝ)) * (n : ℝ) := by
      calc
        _ = P * ((n : ℝ) ^ (-(1 / 256) : ℝ) * (n : ℝ) ^ (1 : ℝ)) := by
          rw [← Real.rpow_add nPositive]
          norm_num
        _ = _ := by rw [Real.rpow_one]; unfold P; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right small.le nPositive.le


end
end SixCellLowFinalGrowth

end

section

open Filter Finset SixCellLowScale SixCellLowHighAtoms SixCellLowLowBand
open SixCellLowPairIntegral SixCellLowNearPair SixCellLowPrimitiveNearPair SixCellLowNearMain
open SixCellLowEnergyTail SixCellLowTailScale SixCellLowGcdSeries
open SixCellLowNumericBudgets SixCellLowFinalGrowth

namespace SixCellLowFinish

noncomputable section

def totalConstant : ℝ := 776 + 12288000 * gcdSeriesConstant

theorem totalConstant_nonnegative : 0 ≤ totalConstant :=
  (add_nonneg (by norm_num) (mul_nonneg (by norm_num) gcdSeriesConstant_nonnegative))

theorem norm_deepPairIntegral_le (n : ℕ) (nLower : 2 ≤ n) (width : 4 * cutoffH n * maximumStep n ≤ n)
    {T : ℝ} (TLower : 1 ≤ T) (divisorBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    ‖deepPairIntegral n‖ ≤ totalConstant * finalScale n T := by
  let A := T ^ 2 * logBudget n
  let W := T * logBudget n
  have nPositive : 0 < n := by omega
  have TNonnegative : 0 ≤ T := zero_le_one.trans TLower
  have BNonnegative : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  have ANonnegative : 0 ≤ A := mul_nonneg (sq_nonneg _) BNonnegative
  have WNonnegative : 0 ≤ W := mul_nonneg TNonnegative BNonnegative
  have aBound (m : ℕ) (membership : m ∈ range (n + 1)) : ‖lowCoefficients n m‖ ≤ A := by
    have mBound : m ≤ n := Nat.le_of_lt_succ (mem_range.mp membership)
    unfold lowCoefficients A
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_lowBandCoefficient_le (cutoffU n) (lowCut n) m n mBound nPositive).trans
      (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (divisorBound m mBound) 2)
        (log_le_logBudget nPositive le_rfl) (Real.log_nonneg (by exact_mod_cast nPositive)) (sq_nonneg _))
  have wBound := atomWeight_bound n nPositive TNonnegative divisorBound
  have far := (norm_outsidePairIntegral_le n nPositive (outsideScale_positive n nPositive)
    ANonnegative WNonnegative aBound wBound).trans (outside_budget_le n nPositive TLower)
  have smooth := (norm_nearPair_replacement_le n nPositive ANonnegative TNonnegative aBound divisorBound wBound).trans
    (smoothing_budget_le n nPositive TLower)
  have primitive := (norm_smoothedNearPair_sub_primitive_le n nPositive TNonnegative divisorBound wBound).trans
    (primitive_replacement_budget_le n nLower TLower)
  have main : ‖primitiveNearPair n‖ ≤ (12288000 * gcdSeriesConstant) * finalScale n T :=
    (norm_primitiveNearPair_le n nLower TNonnegative divisorBound).trans_eq (by unfold finalScale; ring)
  have approxNorm (x y : ℂ) : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - y) y
  rw [deepPairIntegral_split n nPositive width]
  have triangle := norm_add_le (outsidePairIntegral n) (exactNearPair n)
  have first := approxNorm (exactNearPair n) (smoothedNearPair n)
  have second := approxNorm (smoothedNearPair n) (primitiveNearPair n)
  unfold totalConstant
  linarith only [triangle, first, second, far, smooth, primitive, main]

theorem deepPairIntegral_eventually (e : ℝ) (ePositive : 0 < e) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ‖deepPairIntegral n‖ ≤ e * (n : ℝ) := by
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 2, eventually_small_width, eventually_finalScale_le totalConstant_nonnegative ePositive]
    with n nLower width envelope
  obtain ⟨T, TLower, divisorBound, bound⟩ := envelope
  exact (norm_deepPairIntegral_le n nLower width TLower divisorBound).trans bound


end
end SixCellLowFinish

end
