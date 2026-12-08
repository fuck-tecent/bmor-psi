import Conjectures.Goldbach.B22BalancedShortFactorResidual.OriginalAffine

section

open Finset

namespace B22BalancedPrimeProduct

open ErdosStraus.PrimeEstimates.Mertens

noncomputable section

def intervalPrimes (X Y : ℕ) : Finset ℕ := (Ioc X Y).filter Nat.Prime

theorem interval_primes_reciprocal {X Y : ℕ} (hX : 2 ≤ X) (hXY : X ≤ Y) :
    (∑ p ∈ intervalPrimes X Y, (1:ℝ)/(p:ℝ)) =
      primeReciprocalSum Y - primeReciprocalSum X := by
  have hu : primesUpTo X ∪ intervalPrimes X Y = primesUpTo Y := by
    ext p
    simp only [primesUpTo, intervalPrimes, mem_union, mem_filter, mem_Ioc, mem_range]
    constructor
    · rintro (hp | hp)
      · exact ⟨by omega, hp.2⟩
      · exact ⟨by omega, hp.2⟩
    · rintro ⟨hpY,hp⟩
      by_cases h : p ≤ X
      · exact Or.inl ⟨by omega, hp⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩,hp⟩
  have hd : Disjoint (primesUpTo X) (intervalPrimes X Y) := by
    apply disjoint_left.mpr
    intro p hp hq
    simp only [primesUpTo, intervalPrimes, mem_filter, mem_Ioc, mem_range] at hp hq
    omega
  unfold primeReciprocalSum
  rw [← hu, sum_union hd]
  ring

theorem mertens_prime_interval :
    ∃ C > (0:ℝ), ∀ X Y : ℕ, 2 ≤ X → X ≤ Y →
      |(∑ p ∈ intervalPrimes X Y, (1:ℝ)/(p:ℝ)) -
          (Real.log (Real.log (Y:ℝ)) - Real.log (Real.log (X:ℝ)))| ≤ C := by
  obtain ⟨C,hC,hM⟩ := mertensSecond
  have hlog2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨2*(C/Real.log 2), by positivity, fun X Y hX hXY => ?_⟩
  have hX' : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hY' : (2:ℝ) ≤ Y := by exact_mod_cast hX.trans hXY
  have hXlog := Real.log_le_log (by norm_num) hX'
  have hYlog := Real.log_le_log (by norm_num) hY'
  have hx := hM (X:ℝ) hX'
  have hy := hM (Y:ℝ) hY'
  rw [Nat.floor_natCast] at hx hy
  have hcx := hx.trans (div_le_div_of_nonneg_left hC.le hlog2 hXlog)
  have hcy := hy.trans (div_le_div_of_nonneg_left hC.le hlog2 hYlog)
  rw [interval_primes_reciprocal hX hXY, abs_le]
  obtain ⟨hxl,hxr⟩ := abs_le.mp hcx
  obtain ⟨hyl,hyr⟩ := abs_le.mp hcy
  constructor <;> linarith

theorem prime_interval_tilt_product :
    ∃ C > (0:ℝ), ∀ X Y : ℕ, 2 ≤ X → X ≤ Y → ∀ u : ℝ, 0 ≤ u →
      (∏ p ∈ intervalPrimes X Y, (1+u/(p:ℝ))) ≤
        Real.exp (C*u) * (Real.log (Y:ℝ) / Real.log (X:ℝ)) ^ u := by
  obtain ⟨C,hC,hM⟩ := mertens_prime_interval
  refine ⟨C,hC,fun X Y hX hXY u hu => ?_⟩
  have hx : 0 < Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  have hy : 0 < Real.log (Y:ℝ) := Real.log_pos (by exact_mod_cast (show 1<Y by omega))
  calc
    _ ≤ ∏ p ∈ intervalPrimes X Y, Real.exp (u/(p:ℝ)) :=
      prod_le_prod₀ (fun p _ => by positivity) fun p _ => by
        simpa only [add_comm] using Real.add_one_le_exp (u/(p:ℝ))
    _ = Real.exp (u * ∑ p ∈ intervalPrimes X Y, (1:ℝ)/(p:ℝ)) := by
      rw [Finset.mul_sum, Real.exp_sum]
      exact prod_congr rfl fun p _ => by rw [mul_one_div]
    _ ≤ Real.exp (u*(Real.log (Real.log (Y:ℝ)) - Real.log (Real.log (X:ℝ)) + C)) := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hu
      linarith [(abs_le.mp (hM X Y hX hXY)).2]
    _ = _ := by
      rw [Real.rpow_def_of_pos (div_pos hy hx), Real.log_div hy.ne' hx.ne',
        ← Real.exp_add]
      congr 1
      ring

end
end B22BalancedPrimeProduct

end

section

open Finset

namespace B22BalancedAffineDensity

open ErdosStraus.PrimeEstimates.Mertens
open B22BalancedAffineSieve

noncomputable section

theorem prime_factor_divisor_card_log {N : ℕ} (hN : 0 < N) :
    (N.primeFactors.card:ℝ)*Real.log 2 ≤ Real.log (N:ℝ) := by
  have hprod : 2^N.primeFactors.card ≤ N := by
    calc
      _ = ∏ _p ∈ N.primeFactors, (2:ℕ) := (prod_const (s := N.primeFactors) (2:ℕ)).symm
      _ ≤ ∏ p ∈ N.primeFactors, p :=
        prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd _)
  have hl := Real.log_le_log (show (0:ℝ) < (2:ℝ)^N.primeFactors.card by positivity)
    (show (2:ℝ)^N.primeFactors.card ≤ (N:ℝ) by exact_mod_cast hprod)
  simpa [Real.log_pow] using hl

theorem reciprocal_divisor_primes_cut {N J : ℕ} (hJ : 0 < J) :
    (∑ p ∈ N.primeFactors, (1:ℝ)/(p:ℝ)) ≤
      primeReciprocalSum J + (N.primeFactors.card:ℝ)/(J:ℝ) := by
  have h₁ : (N.primeFactors.filter (· ≤ J)) ⊆ primesUpTo J := by
    intro p hp
    obtain ⟨hp₁,hp₂⟩ := mem_filter.mp hp
    simp [primesUpTo, Nat.lt_succ_of_le hp₂, Nat.prime_of_mem_primeFactors hp₁]
  rw [← sum_filter_add_sum_filter_not _ (fun p => p ≤ J)]
  apply add_le_add
  · exact sum_le_sum_of_subset_of_nonneg h₁ fun p _ _ => by positivity
  · calc
      _ ≤ ∑ _p ∈ N.primeFactors.filter (fun p => ¬ p ≤ J), (1:ℝ)/(J:ℝ) := by
        refine sum_le_sum fun p hp => ?_
        exact div_le_div_of_nonneg_left zero_le_one (by exact_mod_cast hJ)
          (by exact_mod_cast (lt_of_not_ge (mem_filter.mp hp).2).le)
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul, ← div_eq_mul_one_div]
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast card_filter_le N.primeFactors (fun p => ¬p≤J)) (Nat.cast_nonneg J)

set_option maxHeartbeats 1000000 in
theorem reciprocal_divisor_primes_mertens :
    ∃ C : ℝ, ∀ N : ℕ, 4 ≤ N →
      let J := ⌈Real.log (N:ℝ)⌉₊ + 2
      (∑ p ∈ N.primeFactors, (1:ℝ)/(p:ℝ)) ≤ Real.log (Real.log (J:ℝ)) + C := by
  obtain ⟨C,hC,hM⟩ := mertensSecond
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨mertensSecondConstant + (C+1)/Real.log 2, ?_⟩
  intro N hN J
  have hN₀ : 0 < N := by omega
  have hJ : 2 ≤ J := by unfold J; omega
  have hJr : (2:ℝ) ≤ J := by exact_mod_cast hJ
  have hJL : Real.log (N:ℝ) ≤ (J:ℝ) := by
    unfold J
    push_cast
    linarith [Nat.le_ceil (Real.log (N:ℝ))]
  have hJ₀ : (0:ℝ) < J := by positivity
  have hcard := prime_factor_divisor_card_log hN₀
  have hf : (N.primeFactors.card:ℝ)/(J:ℝ) ≤ 1/Real.log 2 := by
    rw [div_le_div_iff₀ hJ₀ hlog₂,one_mul]
    exact hcard.trans hJL
  have hm := hM (J:ℝ) hJr
  rw [Nat.floor_natCast] at hm
  have hb := (abs_le.mp hm).2
  have hClog : C/Real.log (J:ℝ) ≤ C/Real.log 2 :=
    div_le_div_of_nonneg_left hC.le hlog₂ (Real.log_le_log (by norm_num) hJr)
  have haux : (C+1)/Real.log 2 = C/Real.log 2 + 1/Real.log 2 := add_div _ _ _
  rw [haux]
  linarith [reciprocal_divisor_primes_cut (N := N) (J := J) (show 0<J from by omega),hf,hClog]

set_option maxHeartbeats 1000000 in
/-- Two-residue density with a separate factor for the primes excluded by
the short factors and the fixed target. -/
theorem two_residue_density_fixed_target :
    ∃ C > (0:ℝ), ∀ (Z N : ℕ), 2 ≤ Z → N ≠ 0 →
      ∀ S ⊆ primesUpTo Z, (∀ p ∈ primesUpTo Z \ S, p ∣ N) →
        (∏ p ∈ S, (1-2/(p:ℝ))) ≤
          C*(Real.log (Z:ℝ))^(-2:ℝ) * Real.exp (2*∑ p ∈ N.primeFactors, (1:ℝ)/(p:ℝ)) := by
  obtain ⟨M,hM,hMertens⟩ := mertensSecond
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let m := mertensSecondConstant - M/Real.log 2
  refine ⟨Real.exp (-2*m),Real.exp_pos _,fun Z N hZ hN S hS hbad => ?_⟩
  have hZr : (2:ℝ) ≤ Z := by exact_mod_cast hZ
  have hlogZ : 0 < Real.log (Z:ℝ) := Real.log_pos (by linarith)
  have hh := hMertens (Z:ℝ) hZr
  rw [Nat.floor_natCast] at hh
  have hlow : Real.log (Real.log (Z:ℝ)) + m ≤ primeReciprocalSum Z := by
    have hl := (abs_le.mp hh).1
    have hfrac := div_le_div_of_nonneg_left hM.le hlog₂ (Real.log_le_log (by norm_num) hZr)
    unfold m
    linarith
  have hd : ∀ p ∈ S, 2 ≤ p := fun p hp => (mem_filter.mp (hS hp)).2.two_le
  have hbs : primesUpTo Z \ S ⊆ N.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp (mem_sdiff.mp hp).1).2,hbad p hp,hN⟩
  have hsum : (∑ p ∈ primesUpTo Z \ S, (1:ℝ)/(p:ℝ)) + (∑ p ∈ S, (1:ℝ)/(p:ℝ)) =
      primeReciprocalSum Z := by
    unfold primeReciprocalSum
    exact sum_sdiff hS
  have hbad' : (∑ p ∈ primesUpTo Z \ S, (1:ℝ)/(p:ℝ)) ≤ ∑ p ∈ N.primeFactors, (1:ℝ)/(p:ℝ) :=
    sum_le_sum_of_subset_of_nonneg hbs fun p _ _ => by positivity
  calc
    _ ≤ Real.exp (-(∑ p ∈ S, 2/(p:ℝ))) := two_residue_euler_upper S hd
    _ = Real.exp (-2*∑ p ∈ S, (1:ℝ)/(p:ℝ)) := by
      rw [mul_sum, ← sum_neg_distrib]
      exact congrArg Real.exp (sum_congr rfl fun p _ => by ring)
    _ ≤ Real.exp (-2*m + (Real.log (Real.log (Z:ℝ))*(-2)) +
        2*∑ p ∈ N.primeFactors, (1:ℝ)/(p:ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by
      rw [Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos hlogZ]

end
end B22BalancedAffineDensity

end

section

open ArithmeticFunction Finset

namespace B22BalancedTiltConvolution

noncomputable section

def roughMoebius (allow : ℕ → Prop) [DecidablePred allow] (w : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ).pmul
    (ArithmeticFunction.prodPrimeFactors fun p => if allow p then w p else 0)

def tiltCorrection (allow : ℕ → Prop) [DecidablePred allow] (w : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors fun p => if allow p then 1 - w p else 0

theorem roughMoebius_multiplicative (allow : ℕ → Prop) [DecidablePred allow] (w : ℕ → ℝ) :
    (roughMoebius allow w).IsMultiplicative := by
  unfold roughMoebius
  exact ArithmeticFunction.isMultiplicative_moebius.intCast.pmul (IsMultiplicative.prodPrimeFactors _)

theorem tiltCorrection_multiplicative (allow : ℕ → Prop) [DecidablePred allow] (w : ℕ → ℝ) :
    (tiltCorrection allow w).IsMultiplicative :=
  IsMultiplicative.prodPrimeFactors _

private theorem conv_prime_power (f g : ArithmeticFunction ℝ) {p k : ℕ} (hp : p.Prime) :
    (f * g) (p ^ k) = ∑ j ∈ range (k + 1), f (p ^ j) * g (p ^ (k - j)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun i j => f i * g j),
    Nat.sum_divisors_prime_pow hp]
  refine sum_congr rfl fun j hj => ?_
  have hsum : j + (k - j) = k := Nat.add_sub_of_le (by have := mem_range.mp hj; omega)
  have he : p ^ k / p ^ j = p ^ (k - j) := by
    nth_rw 1 [← hsum]
    rw [pow_add, Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  rw [he]

private theorem roughMoebius_prime_power (allow : ℕ → Prop) [DecidablePred allow] (w : ℕ → ℝ)
    {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    roughMoebius allow w (p ^ k) = if k = 1 ∧ allow p then -w p else 0 := by
  rw [roughMoebius, pmul_apply, prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),
    Nat.primeFactors_prime_pow hk hp, prod_singleton]
  simp only [ArithmeticFunction.intCoe_apply, ArithmeticFunction.moebius_apply_prime_pow hp hk]
  by_cases h : k = 1 <;> by_cases ha : allow p <;> simp [h, ha]

private theorem tiltCorrection_prime_power (allow : ℕ → Prop) [DecidablePred allow] (w : ℕ → ℝ)
    {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    tiltCorrection allow w (p ^ k) = if allow p then 1 - w p else 0 := by
  rw [tiltCorrection, prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),
    Nat.primeFactors_prime_pow hk hp, prod_singleton]

/-- The tilted Möbius coefficients are the rough Möbius coefficients
convolved with the nonnegative Euler correction when the tilt lies in `[0,1]`. -/
theorem roughMoebius_eq_convolution (allow : ℕ → Prop) [DecidablePred allow] (w : ℕ → ℝ) :
    roughMoebius allow w = roughMoebius allow (fun _ => 1) * tiltCorrection allow w := by
  let f := roughMoebius allow w
  let g := roughMoebius allow (fun _ => 1)
  let h := tiltCorrection allow w
  have hf := roughMoebius_multiplicative allow w
  have hg := roughMoebius_multiplicative allow (fun _ => 1)
  have hh := tiltCorrection_multiplicative allow w
  refine (IsMultiplicative.eq_iff_eq_on_prime_powers f hf (g * h) (hg.mul hh)).2 fun p k hp => ?_
  change f (p ^ k) = (g * h) (p ^ k)
  have hf₁ : f 1 = 1 := hf.map_one
  have hg₁ : g 1 = 1 := hg.map_one
  have hh₁ : h 1 = 1 := hh.map_one
  have hgp (j : ℕ) (hj : j ≠ 0) :
      g (p ^ j) = if j = 1 ∧ allow p then -1 else 0 :=
    roughMoebius_prime_power allow (fun _ => 1) hp hj
  have hhp (j : ℕ) (hj : j ≠ 0) :
      h (p ^ j) = if allow p then 1 - w p else 0 :=
    tiltCorrection_prime_power allow w hp hj
  have hfp (j : ℕ) (hj : j ≠ 0) :
      f (p ^ j) = if j = 1 ∧ allow p then -w p else 0 :=
    roughMoebius_prime_power allow w hp hj
  by_cases hk : k = 0
  · subst k
    simp only [pow_zero, hf₁, mul_apply_one, hg₁, hh₁, mul_one]
  rw [conv_prime_power g h hp, hfp k hk]
  have hsum :
      (∑ j ∈ range (k + 1), g (p ^ j) * h (p ^ (k - j))) =
        h (p ^ k) + g (p ^ 1) * h (p ^ (k - 1)) := by
    rw [sum_range_succ', Nat.sub_zero, pow_zero, hg₁, one_mul]
    rw [add_comm]
    congr 1
    calc
      _ = ∑ j ∈ range k, if j = 0 then g (p ^ 1) * h (p ^ (k - 1)) else 0 := by
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : j = 0
        · simp [hj]
        · simp [hj, hgp (j + 1) (by omega)]
      _ = _ := by simp [Nat.pos_of_ne_zero hk]
  rw [hsum, hhp k hk, hgp 1 (by decide)]
  by_cases h₁ : k = 1
  · subst k
    by_cases ha : allow p
    · simp [ha, hh₁]
      ring
    · simp [ha, hh₁]
  · rw [hhp (k - 1) (by omega)]
    by_cases ha : allow p <;> simp [h₁, ha]

def harmonicWeight (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => f n / (n : ℝ), by simp⟩

theorem harmonicWeight_mul (f g : ArithmeticFunction ℝ) :
    harmonicWeight (f * g) = harmonicWeight f * harmonicWeight g := by
  ext n
  change (f * g) n / (n : ℝ) = (harmonicWeight f * harmonicWeight g) n
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, sum_div]
  refine sum_congr rfl fun x hx => ?_
  have h := (Nat.mem_divisorsAntidiagonal.mp hx).1
  change f x.1 * g x.2 / (n : ℝ) = (f x.1 / (x.1 : ℝ)) * (g x.2 / (x.2 : ℝ))
  rw [← mul_div_mul_comm, ← Nat.cast_mul, h]

theorem tilted_harmonic_sum (allow : ℕ → Prop) [DecidablePred allow] (w : ℕ → ℝ) (X : ℕ) :
    (∑ n ∈ Ioc 0 X, roughMoebius allow w n / (n : ℝ)) =
      ∑ d ∈ Ioc 0 X, tiltCorrection allow w d / (d : ℝ) *
        ∑ m ∈ Ioc 0 (X / d), roughMoebius allow (fun _ => 1) m / (m : ℝ) := by
  let h := tiltCorrection allow w
  let g := roughMoebius allow (fun _ => 1)
  change (∑ n ∈ Ioc 0 X, harmonicWeight (roughMoebius allow w) n) =
    ∑ d ∈ Ioc 0 X, harmonicWeight h d * ∑ m ∈ Ioc 0 (X / d), harmonicWeight g m
  rw [roughMoebius_eq_convolution, harmonicWeight_mul, mul_comm]
  exact sum_Ioc_mul_eq_sum_sum _ _ _

/-- Removing the forbidden prime factors from ordinary Möbius is the same
finite harmonic convolution with the weight of numbers built from forbidden primes. -/
theorem rough_harmonic_sum (allow : ℕ → Prop) [DecidablePred allow] (X : ℕ) :
    (∑ n ∈ Ioc 0 X, roughMoebius allow (fun _ => 1) n / (n : ℝ)) =
      ∑ d ∈ Ioc 0 X, ArithmeticFunction.prodPrimeFactors (fun p => if allow p then (0 : ℝ) else 1) d /
        (d : ℝ) * ∑ m ∈ Ioc 0 (X / d), ((ArithmeticFunction.moebius m : ℤ) : ℝ) / (m : ℝ) := by
  let w (p : ℕ) : ℝ := if allow p then 1 else 0
  have hall : roughMoebius (fun _ => True) w = roughMoebius allow (fun _ => 1) := by
    simp [roughMoebius, w]
  have hmu : roughMoebius (fun _ => True) (fun _ => 1) =
      ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) := by
    ext m
    by_cases hm : m = 0
    · simp [hm]
    · simp [roughMoebius, pmul_apply, prodPrimeFactors_apply hm]
  have he : tiltCorrection (fun _ => True) w =
      ArithmeticFunction.prodPrimeFactors (fun p => if allow p then (0 : ℝ) else 1) := by
    unfold tiltCorrection
    congr 1
    funext p
    by_cases hp : allow p <;> simp [w, hp]
  simpa only [hall, hmu, he, intCoe_apply] using tilted_harmonic_sum (fun _ => True) w X

end

end B22BalancedTiltConvolution

end

section

open ArithmeticFunction Finset
open scoped ArithmeticFunction.zeta

namespace B22BalancedHarmonicMoebius

noncomputable section

def mobiusR : ArithmeticFunction ℝ :=
  ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ)

def prefixSum (N : ℕ) : ℝ := ∑ d ∈ Ioc 0 N, mobiusR d

private theorem floor_moebius_sum {X : ℕ} (hX : 0 < X) :
    (∑ d ∈ Ioc 0 X, mobiusR d * (X / d : ℕ)) = 1 := by
  rw [← sum_Ioc_mul_zeta_eq_sum, show mobiusR * ζ = (1 : ArithmeticFunction ℝ) by
    exact coe_moebius_mul_coe_zeta]
  rw [sum_eq_single 1]
  · simp
  · intro i _ hi
    exact one_apply_ne hi
  · exact fun hn => (hn (mem_Ioc.mpr ⟨by decide, hX⟩)).elim

private theorem tail_floor_sum (D S : ℕ) (hD : 0 < D) :
    let X := D * S
    (∑ d ∈ Ioc D X, mobiusR d * (X / d : ℕ)) =
      ∑ j ∈ Ioc 0 S, (prefixSum (X / j) - prefixSum D) := by
  dsimp only
  let X := D * S
  have hleft (d : ℕ) (hd : d ∈ Ioc D X) :
      (Ioc 0 S).filter (fun j => d * j ≤ X) = Ioc 0 (X / d) := by
    have hD' := (mem_Ioc.mp hd).1
    have hd₀ := hD.trans hD'
    have hle : X / d ≤ S := by
      exact (Nat.div_le_div_left hD'.le hD).trans_eq (by dsimp [X]; rw [Nat.mul_div_cancel_left _ hD])
    ext j
    rw [mem_filter, mem_Ioc, mem_Ioc, Nat.mul_comm d j, ← Nat.le_div_iff_mul_le hd₀]
    omega
  have hright (j : ℕ) (hj : j ∈ Ioc 0 S) :
      (Ioc D X).filter (fun d => d * j ≤ X) = Ioc D (X / j) := by
    have hj₀ := (mem_Ioc.mp hj).1
    have hle : X / j ≤ X := Nat.div_le_self _ _
    ext d
    rw [mem_filter, mem_Ioc, mem_Ioc, ← Nat.le_div_iff_mul_le hj₀]
    omega
  calc
    _ = ∑ d ∈ Ioc D X, ∑ j ∈ Ioc 0 S, if d * j ≤ X then mobiusR d else 0 := by
      refine sum_congr rfl fun d hd => ?_
      rw [← sum_filter, hleft d hd, sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero, mul_comm]
    _ = ∑ j ∈ Ioc 0 S, ∑ d ∈ (Ioc D X).filter (fun d => d * j ≤ X), mobiusR d := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => (sum_filter ..).symm
    _ = _ := by
      refine sum_congr rfl fun j hj => ?_
      rw [hright j hj]
      have hDj : D ≤ X / j :=
        (Nat.le_div_iff_mul_le (mem_Ioc.mp hj).1).2 (Nat.mul_le_mul_left D (mem_Ioc.mp hj).2)
      change _ = (∑ d ∈ Ioc 0 (X / j), mobiusR d) - ∑ d ∈ Ioc 0 D, mobiusR d
      exact eq_sub_of_add_eq (by simpa only [add_comm] using
        (sum_Ioc_consecutive (fun d => mobiusR d) (Nat.zero_le D) hDj))

/-- A finite hyperbola bound passes cancellation in the ordinary Möbius
initial interval to its harmonic cutoff, without a boundary-value theorem for zeta. -/
theorem harmonic_of_uniform_prefix (D S : ℕ) (hD : 0 < D) (hS : 0 < S)
    {C : ℝ} (hC : ∀ n ≤ D * S, |prefixSum n| ≤ C) :
    |∑ d ∈ Ioc 0 D, mobiusR d / (d : ℝ)| ≤
      (1 + (D : ℝ) + 2 * (S : ℝ) * C) / ((D : ℝ) * (S : ℝ)) := by
  let X := D * S
  let W := ∑ d ∈ Ioc 0 D, mobiusR d / (d : ℝ)
  let M := ∑ d ∈ Ioc 0 D, mobiusR d * (X / d : ℕ)
  let R := ∑ j ∈ Ioc 0 S, (prefixSum (X / j) - prefixSum D)
  have hX : 0 < X := Nat.mul_pos hD hS
  have hDX : D ≤ X := by dsimp [X]; exact Nat.le_mul_of_pos_right _ hS
  have hsum : M + R = 1 := by
    unfold R
    rw [← tail_floor_sum D S hD]
    change (∑ d ∈ Ioc 0 D, mobiusR d * (X / d : ℕ)) +
        (∑ d ∈ Ioc D X, mobiusR d * (X / d : ℕ)) = 1
    rw [sum_Ioc_consecutive _ (Nat.zero_le D) hDX, floor_moebius_sum hX]
  have hR : |R| ≤ (S : ℝ) * (2 * C) := by
    calc
      _ ≤ ∑ j ∈ Ioc 0 S, |prefixSum (X / j) - prefixSum D| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Ioc 0 S, (2 * C) := by
        refine sum_le_sum fun j _ => ?_
        calc
          _ ≤ |prefixSum (X / j)| + |prefixSum D| := abs_sub _ _
          _ ≤ C + C := add_le_add (hC (X / j) (Nat.div_le_self _ _)) (hC D hDX)
          _ = _ := by ring
      _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
  have hRound : |(X : ℝ) * W - M| ≤ (D : ℝ) := by
    rw [show W = ∑ d ∈ Ioc 0 D, mobiusR d / (d : ℝ) by rfl, mul_sum]
    unfold M
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _d ∈ Ioc 0 D, (1 : ℝ) := by
        refine sum_le_sum fun d hd => ?_
        have he : ((X : ℝ) * (mobiusR d / (d : ℝ))) - mobiusR d * (X / d : ℕ) =
          mobiusR d * ((X : ℝ) / (d : ℝ) - (X / d : ℕ)) := by ring
        rw [he, abs_mul, abs_sub_comm]
        have hmu : |mobiusR d| ≤ 1 := by
          unfold mobiusR
          simpa only [intCoe_apply, ← Int.cast_abs, Int.cast_one] using
            (show ((|ArithmeticFunction.moebius d| : ℤ) : ℝ) ≤ 1 by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one)
        have hround := (B22BalancedRoughMoment.real_div_rounding X d (mem_Ioc.mp hd).1).2
        exact (mul_le_mul hmu hround (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
      _ = _ := by simp
  have hM : |M| ≤ 1 + (S : ℝ) * (2 * C) := by
    rw [show M = 1 - R by linarith only [hsum]]
    exact (abs_sub _ _).trans (by rw [abs_one]; exact add_le_add_right hR 1)
  have htotal := (abs_sub_le ((X : ℝ) * W) M 0).trans (by
    simp only [sub_zero]; exact add_le_add hRound hM)
  rw [sub_zero, abs_mul, abs_of_nonneg (Nat.cast_nonneg X)] at htotal
  change |W| ≤ (1 + (D : ℝ) + 2 * (S : ℝ) * C) / ((D : ℝ) * (S : ℝ))
  apply (le_div_iff₀ (by positivity)).2
  rw [mul_comm, ← Nat.cast_mul]
  dsimp only [X] at htotal
  linarith only [htotal]

theorem harmonic_of_power_prefix {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ n : ℕ, |prefixSum n| ≤ A * (n : ℝ) ^ (4 / 5 : ℝ)) {D : ℕ} (hD : 0 < D) :
    |∑ d ∈ Ioc 0 D, mobiusR d / (d : ℝ)| ≤ (4 + 2 * A) * (D : ℝ) ^ (-1 / 10 : ℝ) := by
  let d : ℝ := D
  let S : ℕ := ⌊d ^ (1 / 8 : ℝ)⌋₊
  let X : ℕ := D * S
  let C := A * (X : ℝ) ^ (4 / 5 : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr hD
  have hd₁ : 1 ≤ d := by
    change (1 : ℝ) ≤ (D : ℝ)
    exact_mod_cast (show 1 ≤ D from hD)
  have hz : 1 ≤ d ^ (1 / 8 : ℝ) := Real.one_le_rpow hd₁ (by norm_num)
  have hs₁ : 1 ≤ S := Nat.le_floor hz
  have hs₀ : 0 < (S : ℝ) := Nat.cast_pos.mpr hs₁
  have hs : (S : ℝ) ≤ d ^ (1 / 8 : ℝ) := Nat.floor_le (by positivity)
  have hsize : d ^ (1 / 8 : ℝ) ≤ 2 * (S : ℝ) := by
    have hfloor : d ^ (1 / 8 : ℝ) < (S : ℝ) + 1 := Nat.lt_floor_add_one _
    have hs₁' : (1 : ℝ) ≤ S := by exact_mod_cast hs₁
    linarith only [hfloor, hs₁']
  have hX : (X : ℝ) ≤ d ^ (9 / 8 : ℝ) := by
    rw [show (9 / 8 : ℝ) = 1 + 1 / 8 by norm_num, Real.rpow_add hd, Real.rpow_one]
    simpa only [X, Nat.cast_mul, d] using mul_le_mul_of_nonneg_left hs hd.le
  have hC : C ≤ A * d ^ (9 / 10 : ℝ) := by
    rw [show (9 / 10 : ℝ) = (9 / 8) * (4 / 5) by norm_num, Real.rpow_mul hd.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hX (by norm_num)) hA
  have hm (n : ℕ) (hn : n ≤ D * S) : |prefixSum n| ≤ C :=
    (h n).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hn) (by norm_num)) hA)
  have hfirst : (1 + d) / (d * (S : ℝ)) ≤ 4 * d ^ (-1 / 10 : ℝ) := by
    calc
      _ ≤ 2 / (S : ℝ) := by
        have hh := div_le_div_of_nonneg_right (show 1 + d ≤ 2 * d by linarith only [hd₁])
          (mul_nonneg hd.le hs₀.le)
        exact hh.trans_eq (by field_simp)
      _ ≤ 4 * d ^ (-1 / 8 : ℝ) := by
        rw [show (-1 / 8 : ℝ) = -(1 / 8) by ring, Real.rpow_neg hd.le, ← div_eq_mul_inv]
        apply (div_le_div_iff₀ hs₀ (by positivity)).2
        linarith only [hsize]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hd₁ (by norm_num)) (by norm_num)
  have hsecond : (2 * (S : ℝ) * C) / (d * (S : ℝ)) ≤ 2 * A * d ^ (-1 / 10 : ℝ) := by
    calc
      _ = 2 * C / d := by field_simp
      _ ≤ (2 * A * d ^ (9 / 10 : ℝ)) / d :=
        div_le_div_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hC (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)) hd.le
      _ = _ := by
        have hr : d ^ (9 / 10 : ℝ) / d = d ^ (-1 / 10 : ℝ) := by
          calc
            _ = d ^ (9 / 10 : ℝ) / d ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = d ^ ((9 / 10 : ℝ) - 1) := (Real.rpow_sub hd _ _).symm
            _ = _ := by norm_num
        rw [mul_div_assoc, hr]
  refine (harmonic_of_uniform_prefix D S hD hs₁ hm).trans ?_
  rw [add_div]
  dsimp only [d] at hfirst hsecond
  linarith only [hfirst, hsecond]

theorem ordinary_prefix_from_critical_line (hGRH : GoldbachQuasiRh.q7f (1 / 2)) :
    ∃ A > (0 : ℝ), ∀ n : ℕ, |prefixSum n| ≤ A * (n : ℝ) ^ (4 / 5 : ℝ) := by
  obtain ⟨C, hC, h⟩ := GoldbachQuasiRh.q9r (Θ := (1 / 2 : ℝ)) (eps := (1 / 20 : ℝ))
    (by norm_num) (by norm_num) hGRH (by norm_num)
  refine ⟨C * (2 : ℝ) ^ (1 / 20 : ℝ), by positivity, fun n => ?_⟩
  by_cases hn : n = 0
  · subst n
    unfold prefixSum
    rw [show Ioc 0 (0:ℕ)=∅ from Ioc_eq_empty (by omega),sum_empty,abs_zero]
    positivity
  have hn₁ : 1 ≤ n := Nat.pos_of_ne_zero hn
  have hbound := h 1 1 n hn₁ (1 : DirichletCharacter ℂ 1) 0
  have he : (Ioc 0 n) = Icc 1 n := by
    ext i
    simp only [mem_Ioc, mem_Icc]
    omega
  have hNorm : |prefixSum n| = ‖∑ d ∈ Icc 1 n, ((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, prefixSum, he, Complex.ofReal_sum]
    simp only [mobiusR, intCoe_apply, Complex.ofReal_intCast]
  have hchar (d : ℕ) : (1 : DirichletCharacter ℂ 1) (d : ZMod 1) = 1 := by
    rw [show (d : ZMod 1) = 1 from Subsingleton.elim _ _, map_one]
  rw [hNorm]
  norm_num [hchar, Nat.coprime_one_right, GoldbachQuasiRh.q0a] at hbound
  exact hbound

theorem ordinary_harmonic_from_critical_line (hGRH : GoldbachQuasiRh.q7f (1 / 2)) :
    ∃ C > (0 : ℝ), ∀ D : ℕ, 0 < D →
      |∑ d ∈ Ioc 0 D, mobiusR d / (d : ℝ)| ≤ C * (D : ℝ) ^ (-1 / 10 : ℝ) := by
  obtain ⟨A, hA, h⟩ := ordinary_prefix_from_critical_line hGRH
  exact ⟨4 + 2 * A, by positivity, fun D hD => harmonic_of_power_prefix hA.le h hD⟩

end

end B22BalancedHarmonicMoebius

end

section

open Finset ArithmeticFunction

namespace B22BalancedRoughHarmonicBound

noncomputable section

open B22BalancedTiltConvolution B22BalancedHarmonicMoebius

def forbiddenSupportWeight (allow : ℕ → Prop) [DecidablePred allow] : ℕ → ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun p => if allow p then (0 : ℝ) else 1)

theorem forbiddenSupportWeight_nonneg (allow : ℕ → Prop) [DecidablePred allow] (d : ℕ) :
    0 ≤ forbiddenSupportWeight allow d := by
  by_cases hd : d = 0
  · simp [forbiddenSupportWeight, hd]
  · rw [forbiddenSupportWeight, prodPrimeFactors_apply hd]
    exact prod_nonneg fun p _ => by split_ifs <;> norm_num

set_option maxHeartbeats 1000000 in
theorem criticalLine_upper : GoldbachQuasiRh.q7f (1/2) := by
  intro q _ χ z _ h₀ h₁ hzero
  exact (LFunction_eq_zero_re q χ z h₀ h₁ hzero).le

theorem ordinary_harmonic_verified : ∃ C > (0 : ℝ), ∀ D : ℕ, 0 < D →
    |∑ d ∈ Ioc 0 D, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)| ≤
      C * (D : ℝ) ^ (-1/10 : ℝ) := by
  simpa only [mobiusR, intCoe_apply] using
    ordinary_harmonic_from_critical_line criticalLine_upper

/-- The large forbidden-factor contribution is a positive Rankin tail. -/
theorem harmonic_rankin_tail (F : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n) (T D : ℕ)
    (hT : 0 < T) {s : ℝ} (hs : 0 ≤ s) :
    (∑ d ∈ Ioc T D, F d / (d : ℝ)) ≤
      (T : ℝ)^(-s) * ∑ d ∈ Ioc 0 D, F d * (d : ℝ)^(-1+s) := by
  rw [Finset.mul_sum]
  have hsub : Ioc T D ⊆ Ioc 0 D := fun d hd =>
    mem_Ioc.mpr ⟨hT.trans (mem_Ioc.mp hd).1, (mem_Ioc.mp hd).2⟩
  calc
    _ ≤ ∑ d ∈ Ioc T D, (T : ℝ)^(-s) * (F d * (d : ℝ)^(-1+s)) := by
      refine sum_le_sum fun d hd => ?_
      have hTd : (T : ℝ) ≤ d := by exact_mod_cast (mem_Ioc.mp hd).1.le
      have hTr : (0 : ℝ) < T := by exact_mod_cast hT
      have hd' : (0 : ℝ) < d := hTr.trans_le hTd
      have hpow := Real.rpow_le_rpow hTr.le hTd hs
      have hpay : 1 ≤ (T : ℝ)^(-s) * (d : ℝ)^s := by
        rw [Real.rpow_neg hTr.le, ← div_eq_inv_mul, le_div_iff₀ (Real.rpow_pos_of_pos hTr _), one_mul]
        exact hpow
      calc
        _ ≤ (F d / (d : ℝ)) * ((T : ℝ)^(-s) * (d : ℝ)^s) :=
          le_mul_of_one_le_right (div_nonneg (hF d) hd'.le) hpay
        _ = _ := by
          rw [Real.rpow_add hd', Real.rpow_neg_one, div_eq_mul_inv]
          ring
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun d _ _ =>
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg (hF d)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- Pointwise harmonic cancellation transferred to the rough line by splitting
off the positive forbidden-prime convolution. -/
theorem rough_harmonic_split_verified : ∃ C > (0 : ℝ),
    ∀ (allow : ℕ → Prop) [DecidablePred allow] (D T : ℕ), 0 < T → T ≤ D →
      |∑ n ∈ Ioc 0 D, roughMoebius allow (fun _ => 1) n / (n : ℝ)| ≤
        C * ((D/T : ℕ) : ℝ)^(-1/10 : ℝ) *
          (∑ d ∈ Ioc 0 D, forbiddenSupportWeight allow d / (d : ℝ)) +
        C * ∑ d ∈ Ioc T D, forbiddenSupportWeight allow d / (d : ℝ) := by
  obtain ⟨C, hC, hOrd⟩ := ordinary_harmonic_verified
  refine ⟨C, hC, fun allow _ D T hT hTD => ?_⟩
  let f (d : ℕ) := forbiddenSupportWeight allow d / (d : ℝ)
  let A (m : ℕ) := ∑ d ∈ Ioc 0 m, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)
  let B : ℝ := C * ((D/T : ℕ) : ℝ)^(-1/10 : ℝ)
  have hf (d : ℕ) : 0 ≤ f d := div_nonneg (forbiddenSupportWeight_nonneg allow d) (Nat.cast_nonneg _)
  have hDT : 0 < D/T := Nat.div_pos hTD hT
  have hDTr : (0 : ℝ) < (D/T : ℕ) := by exact_mod_cast hDT
  have hinner (d : ℕ) (hd : 0 < d) (hD : d ≤ D) : |A (D/d)| ≤ C := by
    have hd' : 0 < D/d := Nat.div_pos hD hd
    have hd'' : (1 : ℝ) ≤ (D/d : ℕ) := by exact_mod_cast hd'
    exact (hOrd _ hd').trans (mul_le_of_le_one_right hC.le
      (Real.rpow_le_one_of_one_le_of_nonpos hd'' (by norm_num)))
  have hsmall (d : ℕ) (hd : 0 < d) (h : d ≤ T) : |A (D/d)| ≤ B := by
    have hd' := Nat.div_pos (h.trans hTD) hd
    have hdiv : ((D/T : ℕ) : ℝ) ≤ (D/d : ℕ) := by
      exact_mod_cast Nat.div_le_div_left h hd
    exact (hOrd _ hd').trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hDTr hdiv (by norm_num)) hC.le)
  rw [rough_harmonic_sum]
  change |∑ d ∈ Ioc 0 D, f d * A (D/d)| ≤
    B * (∑ d ∈ Ioc 0 D, f d) + C * ∑ d ∈ Ioc T D, f d
  have hcut : Ioc T D = (Ioc 0 D).filter (fun d => T < d) := by
    ext d
    simp only [mem_Ioc, mem_filter]
    omega
  rw [hcut, sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
  calc
    _ ≤ ∑ d ∈ Ioc 0 D, |f d * A (D/d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      refine sum_le_sum fun d hd => ?_
      have hI := mem_Ioc.mp hd
      rw [abs_mul, abs_of_nonneg (hf d)]
      by_cases h : d ≤ T
      · rw [ite_eq_right (not_lt_of_ge h), mul_zero, add_zero, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hsmall d hI.1 h) (hf d)
      · rw [ite_eq_left (lt_of_not_ge h)]
        have hb : 0 ≤ B := by unfold B; positivity
        exact ((mul_le_mul_of_nonneg_left (hinner d hI.1 hI.2) (hf d)).trans_eq
          (mul_comm (f d) C)).trans (le_add_of_nonneg_left (mul_nonneg hb (hf d)))

end
end B22BalancedRoughHarmonicBound

end

section

open Finset
open scoped Classical

namespace B22BalancedPrincipalShort

open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux
open B22BalancedRoughHarmonicBound

noncomputable section

theorem cardinal_interval_multiples {lo hi : ℕ} (h : lo ≤ hi) (d : ℕ) :
    (((Ioc lo hi).filter (fun a => d ∣ a)).card : ℝ) =
      ((hi/d : ℕ) : ℝ) - ((lo/d : ℕ) : ℝ) := by
  let A := (Ioc 0 lo).filter (fun a => d ∣ a)
  let B := (Ioc lo hi).filter (fun a => d ∣ a)
  let C := (Ioc 0 hi).filter (fun a => d ∣ a)
  have heq : A ∪ B = C := by
    ext a
    simp only [A,B,C,mem_union,mem_filter,mem_Ioc]
    constructor
    · rintro (⟨⟨ha₀, ha⟩, hd⟩ | ⟨⟨hal, hah⟩, hd⟩)
      · exact ⟨⟨ha₀, ha.trans h⟩, hd⟩
      · exact ⟨⟨(Nat.zero_le _).trans_lt hal, hah⟩, hd⟩
    · rintro ⟨⟨ha₀, hah⟩, hd⟩
      rcases le_or_gt a lo with hal | hal
      · exact Or.inl ⟨⟨ha₀,hal⟩,hd⟩
      · exact Or.inr ⟨⟨hal,hah⟩,hd⟩
  have hd : Disjoint A B := disjoint_left.mpr fun a ha hb =>
    (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp ha).1).2) (mem_Ioc.mp (mem_filter.mp hb).1).1
  have hA : A.card = lo/d := Nat.Ioc_filter_dvd_card_eq_div lo d
  have hC : C.card = hi/d := Nat.Ioc_filter_dvd_card_eq_div hi d
  have hn := Finset.card_union_of_disjoint hd
  rw [heq,hA,hC] at hn
  have hw : ((hi/d:ℕ):ℝ) = ((lo/d:ℕ):ℝ) + (B.card:ℝ) := by exact_mod_cast hn
  change (B.card:ℝ) = _
  linarith

theorem short_prefix_exact {lo hi : ℕ} (h : lo ≤ hi) (n : ℕ) :
    (∑ a ∈ Ioc lo hi, shortWeight n a) =
      -(∑ d ∈ Ioc 0 (cutoff n), ((ArithmeticFunction.moebius d : ℤ):ℝ) *
        (((hi/d:ℕ):ℝ) - ((lo/d:ℕ):ℝ))) := by
  let μ (d : ℕ) := ((ArithmeticFunction.moebius d : ℤ):ℝ)
  let D := Ioc 0 (cutoff n)
  have hs (a : ℕ) (ha : a ∈ Ioc lo hi) :
      shortWeight n a = ∑ d ∈ D, if d ∣ a then -μ d else 0 := by
    have ha₀ : a ≠ 0 := by have := (mem_Ioc.mp ha).1; omega
    rw [← sum_filter]
    have hd : mobiusFactors n a = D.filter (fun d => d ∣ a) := by
      ext d
      simp only [mobiusFactors, mem_filter, Nat.mem_divisors, D, mem_Ioc]
      exact ⟨fun ⟨⟨hda,_⟩,hdu⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hda (Nat.pos_of_ne_zero ha₀),hdu⟩,hda⟩,
        fun ⟨⟨_,hdu⟩,hda⟩ => ⟨⟨hda,ha₀⟩,hdu⟩⟩
    rw [shortWeight, hd]
  calc
    _ = ∑ a ∈ Ioc lo hi, ∑ d ∈ D, if d ∣ a then -μ d else 0 := sum_congr rfl hs
    _ = ∑ d ∈ D, ∑ a ∈ Ioc lo hi, if d ∣ a then -μ d else 0 := Finset.sum_comm
    _ = _ := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun d _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, cardinal_interval_multiples h]
      change _ = -(μ d * _)
      ring

theorem div_floor_error {d : ℕ} (hd : 0 < d) (a : ℕ) :
    0 ≤ (a:ℝ)/(d:ℝ) - ((a/d:ℕ):ℝ) ∧
      (a:ℝ)/(d:ℝ) - ((a/d:ℕ):ℝ) ≤ 1 := by
  have hdr : (0:ℝ) < d := by exact_mod_cast hd
  have heq : (d:ℝ)*((a/d:ℕ):ℝ) + (((Nat.mod a d):ℕ):ℝ) = (a:ℝ) := by
    exact_mod_cast Nat.div_add_mod a d
  have he : (a:ℝ)/(d:ℝ) - ((a/d:ℕ):ℝ) = (((Nat.mod a d):ℕ):ℝ)/(d:ℝ) := by
    apply (eq_div_iff hdr.ne').mpr
    field_simp
    nlinarith
  rw [he]
  exact ⟨by positivity, (div_le_one hdr).mpr (by exact_mod_cast (Nat.mod_lt a hd).le)⟩

theorem short_prefix_error {lo hi : ℕ} (h : lo ≤ hi) (n : ℕ) :
    |(∑ a ∈ Ioc lo hi, shortWeight n a) +
      ((hi:ℝ)-lo) * ∑ d ∈ Ioc 0 (cutoff n), ((ArithmeticFunction.moebius d : ℤ):ℝ)/(d:ℝ)| ≤
      (cutoff n : ℝ) := by
  rw [short_prefix_exact h, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ Ioc 0 (cutoff n), (1:ℝ) := by
      refine sum_le_sum fun d hd => ?_
      have hd₀ := (mem_Ioc.mp hd).1
      have hlo := div_floor_error hd₀ lo
      have hhi := div_floor_error hd₀ hi
      let μ := ((ArithmeticFunction.moebius d : ℤ):ℝ)
      have hμ : |μ| ≤ 1 := by
        dsimp [μ]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      have he :
          -(μ * (((hi/d:ℕ):ℝ) - ((lo/d:ℕ):ℝ))) + ((hi:ℝ)-lo)*(μ/(d:ℝ)) =
            μ * (((hi:ℝ)/(d:ℝ) - ((hi/d:ℕ):ℝ)) - ((lo:ℝ)/(d:ℝ) - ((lo/d:ℕ):ℝ))) := by
        ring
      change |-(μ * _) + _ * (μ/(d:ℝ))| ≤ 1
      rw [he,abs_mul]
      have hrem :
          |((hi:ℝ)/(d:ℝ) - ((hi/d:ℕ):ℝ)) - ((lo:ℝ)/(d:ℝ) - ((lo/d:ℕ):ℝ))| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hlo.2,hhi.1], by linarith [hhi.2,hlo.1]⟩
      simpa using mul_le_mul hμ hrem (abs_nonneg _) zero_le_one
    _ = _ := by simp [Nat.card_Ioc,nsmul_eq_mul]

/-- Principal short interval estimate at modulus one, with the uniform floor
error retained. -/
theorem principal_short_interval_verified :
    ∃ C > (0:ℝ), ∀ n lo hi : ℕ, lo ≤ hi → 0 < cutoff n →
      |∑ a ∈ Ioc lo hi, shortWeight n a| ≤
        C * (((hi:ℝ)-lo) * (cutoff n:ℝ)^(-1/10:ℝ)) + (cutoff n:ℝ) := by
  obtain ⟨C,hC,hh⟩ := ordinary_harmonic_verified
  refine ⟨C,hC,fun n lo hi hlo hn => ?_⟩
  let H := ∑ d ∈ Ioc 0 (cutoff n), ((ArithmeticFunction.moebius d : ℤ):ℝ)/(d:ℝ)
  let V := ∑ a ∈ Ioc lo hi, shortWeight n a
  let t := (hi:ℝ)-lo
  have ht : 0 ≤ t := sub_nonneg.mpr (by exact_mod_cast hlo)
  have he : |V+t*H| ≤ (cutoff n:ℝ) := short_prefix_error hlo n
  have hm : |H| ≤ C*(cutoff n:ℝ)^(-1/10:ℝ) := hh _ hn
  calc
    _ = |(V+t*H)-t*H| := by rw [add_sub_cancel_right]
    _ ≤ |V+t*H|+|t*H| := abs_sub _ _
    _ ≤ (cutoff n:ℝ)+t*(C*(cutoff n:ℝ)^(-1/10:ℝ)) := by
      rw [abs_mul,abs_of_nonneg ht]
      exact add_le_add he (mul_le_mul_of_nonneg_left hm ht)
    _ = _ := by unfold t; ring

end
end B22BalancedPrincipalShort

end

section

open Set Filter MeasureTheory
open scoped SchwartzMap FourierTransform Topology

namespace B22BalancedLogPlancherel

noncomputable section

def logPullback (w : ℝ → ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  if 0 < x then w x * (x⁻¹ : ℝ) * f (Real.log x) else 0

theorem logPullback_support (w f : ℝ → ℂ) :
    tsupport (logPullback w f) ⊆ tsupport w := by
  apply closure_mono
  intro x hx
  exact fun hw => hx (by unfold logPullback; simp [hw])

private theorem weight_zero_below {w : ℝ → ℂ} {a b x : ℝ}
    (hs : tsupport w ⊆ Icc a b) (hx : x < a) : w x = 0 := by
  by_contra hw
  have hmem : x ∈ tsupport w := subset_closure (show x ∈ Function.support w from hw)
  exact (not_le_of_gt hx) (hs hmem).1

theorem logPullback_contDiff {w f : ℝ → ℂ} {a b : ℝ} (ha : 0 < a)
    (hs : tsupport w ⊆ Icc a b) (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (logPullback w f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 0 < x
  · have hi : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : ℝ => ((y⁻¹ : ℝ) : ℂ)) x := by
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_id.inv hx.ne')
    have hpos := (hw.contDiffAt.mul hi).mul (hf.contDiffAt.comp x (Real.contDiffAt_log.mpr hx.ne'))
    apply hpos.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [logPullback, hy]
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ((le_of_not_gt hx).trans_lt ha)] with y hy
    simp [logPullback, weight_zero_below hs hy]

def logPullbackSchwartz {w : ℝ → ℂ} {a b : ℝ} (ha : 0 < a)
    (hs : tsupport w ⊆ Icc a b) (hw : ContDiff ℝ (⊤ : ℕ∞) w) (g : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  have hcompact : HasCompactSupport (logPullback w g) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure ((logPullback_support w g).trans hs)
  hcompact.toSchwartzMap (logPullback_contDiff ha hs hw g.smooth')

theorem sq_integrable (g : 𝓢(ℝ, ℂ)) : Integrable (fun y => ‖g y‖ ^ 2) := by
  have hg := (g.memLp 2 volume).integrable_norm_rpow (by norm_num) (by simp)
  simpa [Real.rpow_two] using hg

theorem logPullback_energy {w : ℝ → ℂ} {a b : ℝ} (ha : 0 < a)
    (hs : tsupport w ⊆ Icc a b) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hunit : ∀ x, ‖w x‖ ≤ 1) (g : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, ‖logPullback w g x‖ ^ 2) ≤ a⁻¹ * ∫ y : ℝ, ‖g y‖ ^ 2 := by
  have heq : (∫ x in Ioi 0, ‖logPullback w g x‖ ^ 2) =
      ∫ x : ℝ, ‖logPullback w g x‖ ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      have ht : ¬ 0 < x := hx
      simp [logPullback, ht])
  rw [← heq, ← integral_comp_exp]
  have hf := sq_integrable (logPullbackSchwartz ha hs hw g)
  have hleft : Integrable (fun y => Real.exp y • ‖logPullback w g (Real.exp y)‖ ^ 2) :=
    (integrable_comp_exp (fun x => ‖logPullback w g x‖ ^ 2)).mpr hf.integrableOn
  rw [← integral_const_mul]
  apply integral_mono hleft ((sq_integrable g).const_mul _)
  intro y
  have hy := Real.exp_pos y
  change Real.exp y * ‖logPullback w g (Real.exp y)‖ ^ 2 ≤ a⁻¹ * ‖g y‖ ^ 2
  rw [logPullback, ite_eq_left hy, Real.log_exp]
  by_cases hya : Real.exp y < a
  · rw [weight_zero_below hs hya, zero_mul, zero_mul, norm_zero, zero_pow (by norm_num), mul_zero]
    positivity
  · simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hy.le)]
    have hlocal :
        Real.exp y * (‖w (Real.exp y)‖ * (Real.exp y)⁻¹ * ‖g y‖) ^ 2 ≤
          Real.exp y * (1 * (Real.exp y)⁻¹ * ‖g y‖) ^ 2 := by gcongr; exact hunit _
    refine hlocal.trans ?_
    have hid : Real.exp y * (1 * (Real.exp y)⁻¹ * ‖g y‖) ^ 2 =
        (Real.exp y)⁻¹ * ‖g y‖ ^ 2 := by field_simp
    rw [hid]
    have hinv : (Real.exp y)⁻¹ ≤ a⁻¹ := by
      simpa only [one_div] using (one_div_le_one_div_of_le ha (le_of_not_gt hya))
    exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)

set_option maxHeartbeats 1000000 in
/-- The low Mellin part has a bounded physical Fourier energy after the logarithmic change
of variable. The input can be any smooth compact frequency cutoff times the Mellin row. -/
theorem log_inverse_fourier_energy {w : ℝ → ℂ} {a b : ℝ} (ha : 0 < a)
    (hs : tsupport w ⊆ Icc a b) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hunit : ∀ x, ‖w x‖ ≤ 1) (G : 𝓢(ℝ, ℂ)) :
    (∫ B : ℝ, ‖𝓕 (logPullback w (𝓕⁻ G : 𝓢(ℝ, ℂ))) B‖ ^ 2) ≤
      a⁻¹ * ∫ t : ℝ, ‖G t‖ ^ 2 := by
  let g : 𝓢(ℝ, ℂ) := 𝓕⁻ G
  let h : 𝓢(ℝ, ℂ) := logPullbackSchwartz ha hs hw g
  have hg : (∫ t : ℝ, ‖G t‖ ^ 2) = ∫ y : ℝ, ‖g y‖ ^ 2 := by
    simpa only [g, FourierTransform.fourier_fourierInv_eq] using SchwartzMap.integral_norm_sq_fourier g
  have hh : (∫ B : ℝ, ‖𝓕 (logPullback w g) B‖ ^ 2) =
      ∫ x : ℝ, ‖logPullback w g x‖ ^ 2 := by
    have hf : (h : ℝ → ℂ) = logPullback w g := rfl
    simpa only [SchwartzMap.fourier_coe, hf] using SchwartzMap.integral_norm_sq_fourier h
  change (∫ B : ℝ, ‖𝓕 (logPullback w g) B‖ ^ 2) ≤ _
  rw [hh, hg]
  exact logPullback_energy ha hs hw hunit g

end
end B22BalancedLogPlancherel

end

section

open Set MeasureTheory
open scoped FourierTransform SchwartzMap

namespace B22BalancedLowMellin

open B22BalancedLogPlancherel

noncomputable section

def oscillatoryPhase (B x : ℝ) : ℂ :=
  Complex.exp (↑(-2 * Real.pi * x * B) * Complex.I)

def logTest (w : ℝ → ℂ) (B y : ℝ) : ℂ :=
  w (Real.exp y) * oscillatoryPhase B (Real.exp y)

theorem logTest_contDiff {w : ℝ → ℂ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (B : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (logTest w B) := by
  unfold logTest
  apply (hw.comp Real.contDiff_exp).mul
  unfold oscillatoryPhase
  have h₁ : ContDiff ℝ (⊤ : ℕ∞) (fun x => -2*Real.pi*Real.exp x*B) := by fun_prop
  have h₂ : ContDiff ℝ (⊤ : ℕ∞) (fun x => (↑(-2*Real.pi*Real.exp x*B) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp h₁
  fun_prop

theorem logTest_hasCompactSupport {w : ℝ → ℂ} {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b)
    (hs : tsupport w ⊆ Icc a b) (B : ℝ) : HasCompactSupport (logTest w B) := by
  apply isCompact_Icc (a := Real.log a) (b := Real.log b) |>.of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro y hy
  have hw : w (Real.exp y) ≠ 0 := fun h => hy (by simp [logTest,h])
  have hy' := hs (subset_closure (show Real.exp y ∈ Function.support w from hw))
  refine ⟨?_, ?_⟩
  · simpa using Real.log_le_log ha hy'.1
  · simpa using Real.log_le_log (Real.exp_pos y) hy'.2

def logTestSchwartz {w : ℝ → ℂ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hs : tsupport w ⊆ Icc a b) (hw : ContDiff ℝ (⊤ : ℕ∞) w) (B : ℝ) : 𝓢(ℝ, ℂ) :=
  (logTest_hasCompactSupport ha hab hs B).toSchwartzMap (logTest_contDiff hw B)

theorem logTest_pairing_eq_physical_fourier (w : ℝ → ℂ) (B : ℝ) (g : ℝ → ℂ) :
    (∫ y, logTest w B y * g y) = 𝓕 (logPullback w g) B := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  let f (x : ℝ) := oscillatoryPhase B x * logPullback w g x
  change (∫ y : ℝ, logTest w B y * g y) = ∫ x : ℝ, f x
  have hr : (∫ x in Ioi 0, f x) = ∫ x : ℝ, f x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x h => by
      change ¬ 0 < x at h
      simp [f,logPullback,h])
  rw [← hr, ← integral_comp_exp]
  apply integral_congr_ae
  filter_upwards [] with y
  unfold logTest f
  rw [logPullback, ite_eq_left (Real.exp_pos y), Real.log_exp]
  simp only [Complex.real_smul, Complex.ofReal_inv]
  have hne : (↑(Real.exp y) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos y).ne'
  field_simp

set_option maxHeartbeats 1000000 in
/-- Duality identifies the low Mellin pairing with the physical Fourier transform. -/
theorem low_pairing_identity {w : ℝ → ℂ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hs : tsupport w ⊆ Icc a b) (hw : ContDiff ℝ (⊤ : ℕ∞) w) (G : 𝓢(ℝ, ℂ)) (B : ℝ) :
    (∫ t : ℝ, 𝓕⁻ (logTestSchwartz ha hab hs hw B) t * G t) =
      𝓕 (logPullback w (𝓕⁻ G : 𝓢(ℝ, ℂ))) B := by
  rw [SchwartzMap.integral_fourierInv_mul_eq]
  exact logTest_pairing_eq_physical_fourier w B (𝓕⁻ G : 𝓢(ℝ, ℂ))

theorem low_pairing_energy_verified {w : ℝ → ℂ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hs : tsupport w ⊆ Icc a b) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hunit : ∀ x, ‖w x‖ ≤ 1) (G : 𝓢(ℝ, ℂ)) :
    (∫ B : ℝ, ‖∫ t : ℝ, 𝓕⁻ (logTestSchwartz ha hab hs hw B) t * G t‖ ^ 2) ≤
      a⁻¹ * ∫ t : ℝ, ‖G t‖ ^ 2 := by
  simp_rw [low_pairing_identity ha hab hs hw G]
  exact log_inverse_fourier_energy ha hs hw hunit G

end
end B22BalancedLowMellin

end

section

open Finset MeasureTheory
open scoped FourierTransform SchwartzMap

namespace B22BalancedMellinRows

open B22BalancedLowMellin

noncomputable section

/-- The signed logarithmic spectrum of the discrete row minus its continuous pole. -/
def rowSpectrum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (y : ι → ℝ)
    (ρ : 𝓢(ℝ, ℂ)) (t : ℝ) : ℂ :=
  (∑ j ∈ s, c j * oscillatoryPhase (y j) t) - (𝓕 ρ : 𝓢(ℝ, ℂ)) t

def logRow {ι : Type*} (s : Finset ι) (c : ι → ℂ) (y : ι → ℝ)
    (ρ f : 𝓢(ℝ, ℂ)) : ℂ :=
  (∑ j ∈ s, c j * f (y j)) - ∫ u : ℝ, f u * ρ u

@[simp] theorem norm_oscillatoryPhase (B x : ℝ) : ‖oscillatoryPhase B x‖ = 1 := by
  simp [oscillatoryPhase, Complex.norm_exp]

theorem oscillatoryPhase_continuous (B : ℝ) : Continuous (oscillatoryPhase B) := by
  unfold oscillatoryPhase
  fun_prop

theorem rowSpectrum_continuous {ι : Type*} (s : Finset ι) (c : ι → ℂ) (y : ι → ℝ)
    (ρ : 𝓢(ℝ, ℂ)) : Continuous (rowSpectrum s c y ρ) :=
  (continuous_finsetSum s (fun i _ => continuous_const.mul (oscillatoryPhase_continuous _))).sub
    (𝓕 ρ : 𝓢(ℝ, ℂ)).continuous

theorem rowSpectrum_bound {ι : Type*} (s : Finset ι) (c : ι → ℂ) (y : ι → ℝ)
    (ρ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    ‖rowSpectrum s c y ρ t‖ ≤ (∑ i ∈ s, ‖c i‖) + ∫ u : ℝ, ‖ρ u‖ := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [norm_mul,norm_oscillatoryPhase,mul_one] using
      norm_sum_le s (fun j => c j*oscillatoryPhase (y j) t)
  · rw [SchwartzMap.fourier_coe]
    exact Real.norm_fourier_le_integral_norm _ _

theorem logRow_eq_pairing {ι : Type*} (s : Finset ι) (c : ι → ℂ) (y : ι → ℝ)
    (ρ f : 𝓢(ℝ, ℂ)) :
    logRow s c y ρ f = ∫ t : ℝ, 𝓕⁻ f t * rowSpectrum s c y ρ t := by
  let g : 𝓢(ℝ, ℂ) := 𝓕⁻ f
  have hinv : (𝓕 g : 𝓢(ℝ, ℂ)) = f := FourierTransform.fourier_fourierInv_eq f
  have hAtom (j : ι) : (∫ t : ℝ, g t * oscillatoryPhase (y j) t) = f (y j) := by
    have h := congrFun (congrArg (fun F : 𝓢(ℝ, ℂ) => (F : ℝ → ℂ)) hinv) (y j)
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul] at h
    simpa only [oscillatoryPhase, smul_eq_mul, mul_comm] using h
  have hi (j : ι) : Integrable (fun t : ℝ => g t * oscillatoryPhase (y j) t) := by
    refine g.integrable.norm.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · exact (g.continuous.mul (oscillatoryPhase_continuous _)).aestronglyMeasurable
    · rw [norm_mul, norm_oscillatoryPhase, mul_one]
  have hContinuous : Integrable (fun t : ℝ => g t * (𝓕 ρ : 𝓢(ℝ, ℂ)) t) := by
    let K := ∫ t : ℝ, ‖ρ t‖
    have hbound (t : ℝ) : ‖(𝓕 ρ : 𝓢(ℝ, ℂ)) t‖ ≤ K := by
      rw [SchwartzMap.fourier_coe]
      exact Real.norm_fourier_le_integral_norm _ _
    refine (g.integrable.norm.mul_const K).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · exact (g.continuous.mul (𝓕 ρ : 𝓢(ℝ, ℂ)).continuous).aestronglyMeasurable
    · exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hbound t) (norm_nonneg _))
  have hSum : Integrable (fun t : ℝ => ∑ j ∈ s, c j * (g t * oscillatoryPhase (y j) t)) :=
    integrable_finsetSum s fun j _ => (hi j).const_mul _
  unfold logRow
  change _ = ∫ t : ℝ, g t * rowSpectrum s c y ρ t
  have hterm (t : ℝ) : g t * rowSpectrum s c y ρ t =
      (∑ j ∈ s, c j * (g t*oscillatoryPhase (y j) t)) - g t*(𝓕 ρ : 𝓢(ℝ, ℂ)) t := by
    unfold rowSpectrum
    rw [mul_sub, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  simp_rw [hterm]
  rw [integral_sub hSum hContinuous, integral_finsetSum s (fun j _ => (hi j).const_mul _)]
  simp_rw [integral_const_mul, hAtom]
  have h := SchwartzMap.integral_fourier_mul_eq g ρ
  rw [hinv] at h
  rw [← h]

end
end B22BalancedMellinRows

end

section

open Set MeasureTheory
open scoped FourierTransform

namespace B22BalancedMellinTail

noncomputable section

def fourierDerivativeBudget (f : ℝ → ℂ) (j : ℕ) : ℝ :=
  (∫ t, ‖f t‖) + ((2*Real.pi)^j)⁻¹ * ∫ t, ‖iteratedDeriv j f t‖

theorem fourierDerivativeBudget_nonneg (f : ℝ → ℂ) (j : ℕ) :
    0 ≤ fourierDerivativeBudget f j := by
  unfold fourierDerivativeBudget
  exact add_nonneg (integral_nonneg fun _ => norm_nonneg _)
    (mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _))

theorem inverse_fourier_abs_pow_le {f : ℝ → ℂ} {j : ℕ} (hf : ContDiff ℝ j f)
    (hi : ∀ k ≤ j, Integrable (iteratedDeriv k f)) {t : ℝ} (ht : t ≠ 0) :
    ‖𝓕⁻ f t‖ ≤ fourierDerivativeBudget f j * |t|^(-(j:ℝ)) := by
  have hp : 0 < |t|^j := pow_pos (abs_pos.mpr ht) _
  have hb := Real.one_add_pow_mul_norm_fourier_le hf hi (-t)
  rw [abs_neg, ← Real.fourierInv_eq_fourier_neg] at hb
  have hb' : |t|^j * ‖𝓕⁻ f t‖ ≤ fourierDerivativeBudget f j :=
    (mul_le_mul_of_nonneg_right (by linarith : |t|^j ≤ 1+|t|^j) (norm_nonneg _)).trans hb
  rw [Real.rpow_neg (abs_nonneg _), Real.rpow_natCast, ← div_eq_mul_inv]
  exact (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using hb')

/-- The positive-height high Mellin tail of a bounded signed spectrum. This
applies to the high part after multiplication by the complementary cutoff. -/
theorem positive_mellin_tail_negligible {f M : ℝ → ℂ} {j : ℕ}
    (hj : 1 < j) (hf : ContDiff ℝ j f)
    (hi : ∀ k ≤ j, Integrable (iteratedDeriv k f))
    (hFc : Continuous (𝓕⁻ f)) (hM : Continuous M) {D T : ℝ} (hD : 0 ≤ D) (hT : 0 < T)
    (hM' : ∀ t, ‖M t‖ ≤ D) :
    ‖∫ t in Ioi T, 𝓕⁻ f t * M t‖ ≤
      (fourierDerivativeBudget f j * D) * (T^(1-(j:ℝ))/((j:ℝ)-1)) := by
  let C := fourierDerivativeBudget f j * D
  have hC : 0 ≤ C := mul_nonneg (fourierDerivativeBudget_nonneg _ _) hD
  have hjr : 1 < (j:ℝ) := by exact_mod_cast hj
  have hs : -(j:ℝ) < -1 := by linarith
  have hib := (integrableOn_Ioi_rpow_of_lt hs hT).const_mul C
  have hnorm (t : ℝ) (ht : t ∈ Ioi T) :
      ‖𝓕⁻ f t * M t‖ ≤ C*t^(-(j:ℝ)) := by
    have ht' : 0 < t := hT.trans ht
    have hpow := inverse_fourier_abs_pow_le hf hi ht'.ne'
    rw [abs_of_pos ht'] at hpow
    rw [norm_mul]
    have h := mul_le_mul hpow (hM' t) (norm_nonneg _) (by
      exact mul_nonneg (fourierDerivativeBudget_nonneg _ _) (Real.rpow_nonneg ht'.le _))
    exact h.trans_eq (by unfold C; ring)
  have hfm : AEStronglyMeasurable (fun t => 𝓕⁻ f t * M t) (volume.restrict (Ioi T)) :=
    (hFc.mul hM).aestronglyMeasurable
  have hAE : ∀ᵐ t ∂volume.restrict (Ioi T), ‖𝓕⁻ f t * M t‖ ≤ C*t^(-(j:ℝ)) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hnorm)
  have hil := hib.mono' hfm hAE
  calc
    _ ≤ ∫ t in Ioi T, ‖𝓕⁻ f t * M t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi T, C*t^(-(j:ℝ)) := integral_mono_ae hil.norm hib hAE
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt hs hT]
      change C * _ = _
      congr 1
      rw [show -(j:ℝ)+1 = 1-(j:ℝ) by ring]
      have hs₁ : 1-(j:ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_lt hjr)
      have hs₂ : (j:ℝ)-1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hjr)
      field_simp [hs₁,hs₂]
      ring

end
end B22BalancedMellinTail

end

section

namespace B22BalancedMarked

noncomputable section
open scoped Classical

def MajorStatement : Prop := (
by
  classical
  exact ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ A₀ : ℝ, 0 < A₀ → ∀ k : ℕ, 1 ≤ k → ∀ C_β A_Q : ℝ, 0 < C_β → 0 < A_Q →
    ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η →
      (∀ u, u ≤ 1 ∨ 4 ≤ u → η u = 0) → (∀ u, 0 ≤ η u ∧ η u ≤ 1) →
    ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      (∀ u, |u| ≤ 4 → ψ u = 1) → (∀ u, 5 ≤ |u| → ψ u = 0) →
      (∀ u, ψ (-u) = ψ u) → (∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) →
    ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
      let L := Real.log (H : ℝ)
      let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
      let z := Real.exp (L ^ ((3 : ℝ) / 4))
      let inInt := fun j p : ℕ =>
        p.Prime ∧ ¬ p ∣ H ∧
          Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
          (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
      ∀ Jp ∈ (Finset.range B).powersetCard k,
        (∀ j₁ ∈ Jp, ∀ j₂ ∈ Jp, j₁ < j₂ → j₁ + 3 ≤ j₂) →
      ∀ M N₀ M₁ M₂ N₁ N₂ Y : ℕ,
        (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (M : ℝ) → (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (N₀ : ℝ) →
        M ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M →
        N₀ ≤ N₁ → N₁ ≤ N₂ → N₂ ≤ 2 * N₀ →
        M₂ * N₂ < H →
        1 ≤ Y → Real.exp (L ^ (ε / 8)) / 4 ≤ (Y : ℝ) →
        (Y : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) →
        (H : ℝ) ≤ (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) →
      ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ L ^ C_β) →
        let isActiveProd := fun a : ℕ =>
          ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
        let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
        let I_M := (Finset.Ioc M₁ M₂).filter
          (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
        let I_N := Finset.Ioc N₁ N₂
        let M_arc : Set ℝ :=
          {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
            ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
              Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}
        let H_maj := fun (t : ℤ) (a b : ℕ) =>
          if (H : ℤ) ∣ t then
            ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
              MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
                (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                  (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
          else 0
        let S_Y_maj : ℂ :=
          ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
              (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ)) : ℂ) *
              β n * star (β s) * H_maj ((b : ℤ) * m * n - (a : ℤ) * r * s) a b
        ‖S_Y_maj‖ ≤ C * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q
)

def MinorStatement : Prop := (by
  classical
  exact ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ C_β A_Q : ℝ, 0 < C_β → 0 < A_Q →
    ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η →
      (∀ u, u ≤ 1 ∨ 4 ≤ u → η u = 0) → (∀ u, 0 ≤ η u ∧ η u ≤ 1) →
    ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      (∀ u, |u| ≤ 4 → ψ u = 1) → (∀ u, 5 ≤ |u| → ψ u = 0) →
      (∀ u, ψ (-u) = ψ u) → (∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) →
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧
      ∀ H ≥ H₀, Even H →
        let L := Real.log (H : ℝ)
        let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
        let z := Real.exp (L ^ ((3 : ℝ) / 4))
        let inInt := fun j p : ℕ =>
          p.Prime ∧ ¬ p ∣ H ∧
            Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
        ∀ Jp ∈ (Finset.range B).powersetCard k,
          (∀ j₁ ∈ Jp, ∀ j₂ ∈ Jp, j₁ < j₂ → j₁ + 3 ≤ j₂) →
        ∀ M N₀ M₁ M₂ N₁ N₂ Y : ℕ,
          (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (M : ℝ) → (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (N₀ : ℝ) →
          M ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M →
          N₀ ≤ N₁ → N₁ ≤ N₂ → N₂ ≤ 2 * N₀ →
          M₂ * N₂ < H →
          1 ≤ Y → Real.exp (L ^ (ε / 8)) / 4 ≤ (Y : ℝ) →
          (Y : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) →
          (H : ℝ) ≤ (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) →
        ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ L ^ C_β) →
          let isActiveProd := fun a : ℕ =>
            ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
          let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
          let I_M := (Finset.Ioc M₁ M₂).filter
            (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
          let I_N := Finset.Ioc N₁ N₂
          let S_Y : ℝ :=
            ∑ q ∈ Finset.Icc 1 H,
              ‖∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => H - m * n = a * q),
                ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * β n‖ ^ 2
          let M_arc : Set ℝ :=
            {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
              ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
                Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}
          let H_maj := fun (t : ℤ) (a b : ℕ) =>
            if (H : ℤ) ∣ t then
              ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
                MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
                  (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                    (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
            else 0
          let S_Y_maj : ℂ :=
            ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
              ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
                (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ)) : ℂ) *
                β n * star (β s) * H_maj ((b : ℤ) * m * n - (a : ℤ) * r * s) a b
          ‖(S_Y : ℂ) - S_Y_maj‖ ≤ C * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q)

def MarkedMeanSquare : Prop :=
  (by
  classical
  exact ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ C_β A_Q : ℝ, 0 < C_β → 0 < A_Q →
    ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η →
      (∀ u, u ≤ 1 ∨ 4 ≤ u → η u = 0) → (∀ u, 0 ≤ η u ∧ η u ≤ 1) →
    ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      (∀ u, |u| ≤ 4 → ψ u = 1) → (∀ u, 5 ≤ |u| → ψ u = 0) →
      (∀ u, ψ (-u) = ψ u) → (∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) →
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧
      ∀ H ≥ H₀, Even H →
        let L := Real.log (H : ℝ)
        let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
        let z := Real.exp (L ^ ((3 : ℝ) / 4))
        let inInt := fun j p : ℕ =>
          p.Prime ∧ ¬ p ∣ H ∧
            Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
        ∀ Jp ∈ (Finset.range B).powersetCard k,
          (∀ j₁ ∈ Jp, ∀ j₂ ∈ Jp, j₁ < j₂ → j₁ + 3 ≤ j₂) →
        ∀ M N₀ M₁ M₂ N₁ N₂ Y : ℕ,
          (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (M : ℝ) → (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (N₀ : ℝ) →
          M ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M →
          N₀ ≤ N₁ → N₁ ≤ N₂ → N₂ ≤ 2 * N₀ →
          M₂ * N₂ < H →
          1 ≤ Y → Real.exp (L ^ (ε / 8)) / 4 ≤ (Y : ℝ) →
          (Y : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) →
          (H : ℝ) ≤ (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) →
        ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ L ^ C_β) →
          let isActiveProd := fun a : ℕ =>
            ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
          let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
          let I_M := (Finset.Ioc M₁ M₂).filter
            (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
          let I_N := Finset.Ioc N₁ N₂
          let S_Y : ℝ :=
            ∑ q ∈ Finset.Icc 1 H,
              ‖∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => H - m * n = a * q),
                ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * β n‖ ^ 2
          S_Y ≤ C * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q)

theorem combine (minor : MinorStatement) (major : MajorStatement) : MarkedMeanSquare := by
  unfold MinorStatement at minor
  unfold MajorStatement at major
  unfold MarkedMeanSquare
  classical
  intro ε he he1 Cβ A_Q hCβ hAQ η hη₁ hη₂ hη ψ hψ₁ hψ₂ hψ₃ hψ₄ hψ
  obtain ⟨A₀, hA₀, k, hk, C₁, hC₁, H₁, hH₁, hminor⟩ :=
    minor ε he he1 Cβ A_Q hCβ hAQ
      η hη₁ hη₂ hη ψ hψ₁ hψ₂ hψ₃ hψ₄ hψ
  obtain ⟨C₂, hC₂, H₂, hH₂, hmajor⟩ :=
    major ε he he1 A₀ hA₀ k hk Cβ A_Q hCβ hAQ
      η hη₁ hη₂ hη ψ hψ₁ hψ₂ hψ₃ hψ₄ hψ
  refine ⟨A₀, hA₀, k, hk, C₁ + C₂, add_pos hC₁ hC₂, max H₁ H₂,
    hH₁.trans (le_max_left ..), ?_⟩
  intro H hH hEven L B z inInt Jp hJp hSep M N₀ M₁ M₂ N₁ N₂ Y
    hM hN hM₁ hM₁₂ hM₂ hN₁ hN₁₂ hN₂ hMN hY₁ hY₂ hY₃ hY₄
    β hβ isActiveProd A_Y I_M I_N S_Y
  have hm := hminor H ((le_max_left _ _).trans hH) hEven Jp hJp hSep
    M N₀ M₁ M₂ N₁ N₂ Y hM hN hM₁ hM₁₂ hM₂ hN₁ hN₁₂ hN₂ hMN hY₁ hY₂ hY₃ hY₄ β hβ
  have ha := hmajor H ((le_max_right _ _).trans hH) hEven Jp hJp hSep
    M N₀ M₁ M₂ N₁ N₂ Y hM hN hM₁ hM₁₂ hM₂ hN₁ hN₁₂ hN₂ hMN hY₁ hY₂ hY₃ hY₄ β hβ
  have htriangle (u v : ℂ) : ‖u‖ ≤ ‖u - v‖ + ‖v‖ :=
    by simpa only [sub_add_cancel] using norm_add_le (u - v) v
  have hnorm : ‖(S_Y : ℂ)‖ ≤
      C₁ * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q +
      C₂ * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q :=
    (htriangle _ _).trans (add_le_add hm ha)
  have hnonneg : 0 ≤ S_Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Complex.norm_real, Real.norm_of_nonneg hnonneg] at hnorm
  exact hnorm.trans_eq (by ring)

theorem complex_pairing_sq_le {ι : Type*} (s : Finset ι) (B T : ι → ℂ) :
    ‖∑ q ∈ s, B q * T q‖ ^ 2 ≤
      (∑ q ∈ s, ‖B q‖ ^ 2) * (∑ q ∈ s, ‖T q‖ ^ 2) := by
  have h := norm_sum_le s (fun q => B q * T q)
  simp only [norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- The active product size cancels in the pairing bound with the other row. -/
theorem pairing_of_row_bounds {ι : Type*} (s : Finset ι) (B T : ι → ℂ)
    {H Y L C K A J : ℝ} (hH : 0 ≤ H) (hY : 0 < Y) (hL : 0 < L) (hK : 0 ≤ K)
    (hB : ∑ q ∈ s, ‖B q‖ ^ 2 ≤ K * (H / Y) * L ^ J)
    (hT : ∑ q ∈ s, ‖T q‖ ^ 2 ≤ C * H * Y / L ^ A) :
    ‖∑ q ∈ s, B q * T q‖ ^ 2 ≤ (K * C) * H ^ 2 * L ^ (J - A) := by
  calc
    _ ≤ (∑ q ∈ s, ‖B q‖ ^ 2) * (∑ q ∈ s, ‖T q‖ ^ 2) := complex_pairing_sq_le s B T
    _ ≤ (K * (H / Y) * L ^ J) * (C * H * Y / L ^ A) :=
      mul_le_mul hB hT (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by
      rw [Real.rpow_sub hL]
      field_simp

end

end B22BalancedMarked

end

section

namespace B22BalancedMarked

theorem with_verified_chowla_inputs : MarkedMeanSquare :=
  combine Conjectures.Goldbach.ChowlaMinorArcDeterminantForm
    Conjectures.Goldbach.ChowlaMajorArcBilinearForm

end B22BalancedMarked

end

section

open Finset

namespace B22BalancedMarked

noncomputable section

def markBump (u : ℝ) : ℝ :=
  Real.smoothTransition (u - 1) - Real.smoothTransition (u / 2 - 1)

def detBump (u : ℝ) : ℝ :=
  Real.smoothTransition (u + 5) * Real.smoothTransition (5 - u)

theorem markBump_smooth : ContDiff ℝ (⊤ : ℕ∞) markBump := by
  unfold markBump
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).sub
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem markBump_support (u : ℝ) (h : u ≤ 1 ∨ 4 ≤ u) : markBump u = 0 := by
  unfold markBump
  rcases h with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem markBump_bounds (u : ℝ) : 0 ≤ markBump u ∧ markBump u ≤ 1 := by
  by_cases h : u ≤ 1
  · rw [markBump_support u (.inl h)]
    exact ⟨le_rfl, zero_le_one⟩
  · constructor
    · exact sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith : u / 2 - 1 ≤ u - 1))
    · exact (sub_le_self _ (Real.smoothTransition.nonneg _)).trans
        (Real.smoothTransition.le_one _)

theorem detBump_smooth : ContDiff ℝ (⊤ : ℕ∞) detBump := by
  unfold detBump
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem detBump_one (u : ℝ) (h : |u| ≤ 4) : detBump u = 1 := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  unfold detBump
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem detBump_support (u : ℝ) (h : 5 ≤ |u|) : detBump u = 0 := by
  unfold detBump
  rcases le_abs.mp h with h | h
  · have hz : Real.smoothTransition (5 - u) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hz, mul_zero]
  · have hz : Real.smoothTransition (u + 5) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hz, zero_mul]

theorem detBump_even (u : ℝ) : detBump (-u) = detBump u := by
  unfold detBump
  rw [show -u + 5 = 5 - u by ring, show 5 - -u = u + 5 by ring, mul_comm]

theorem detBump_bounds (u : ℝ) : 0 ≤ detBump u ∧ detBump u ≤ 1 := by
  unfold detBump
  constructor
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · simpa only [one_mul] using mul_le_mul (Real.smoothTransition.le_one _)
      (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) zero_le_one

theorem markBump_dyadic_sum (u : ℝ) (J : ℕ) :
    (∑ j ∈ Finset.range J, markBump (u / (2 : ℝ)^j)) =
      Real.smoothTransition (u - 1) - Real.smoothTransition (u / (2 : ℝ)^J - 1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, markBump, pow_succ, div_mul_eq_div_div]
    ring

theorem markBump_partition (u : ℝ) (J : ℕ) (hu : 2 ≤ u) (hJ : u ≤ (2 : ℝ)^J) :
    (∑ j ∈ Finset.range J, markBump (u / (2 : ℝ)^j)) = 1 := by
  rw [markBump_dyadic_sum, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos, sub_zero]
  exact sub_nonpos.mpr ((div_le_one (by positivity)).mpr hJ)

theorem markBump_scale_range {u Y : ℝ} (hY : 0 < Y) (h : markBump (u/Y) ≠ 0) :
    u / 4 < Y ∧ Y < u := by
  have h₁ : ¬ u / Y ≤ 1 := fun hc => h (markBump_support _ (.inl hc))
  have h₂ : ¬ 4 ≤ u / Y := fun hc => h (markBump_support _ (.inr hc))
  refine ⟨(div_lt_iff₀ (by norm_num)).mpr ?_,
    by simpa only [one_mul] using (lt_div_iff₀ hY).mp (lt_of_not_ge h₁)⟩
  simpa only [mul_comm] using (div_lt_iff₀ hY).mp (lt_of_not_ge h₂)

end
end B22BalancedMarked

end

section

open Finset

namespace B22BalancedMarked

noncomputable section

open scoped Classical

/-- A sufficiently fine positive multiplicative box meeting the bulk of the
target is itself contained in a slightly larger bulk. -/
theorem product_box_inside_target
    {H δ σ M V M₂ V₂ m v : ℝ} (hH : 0 < H) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hσ : 0 ≤ σ) (hσ' : σ ≤ δ / 20)
    (hM : 0 ≤ M) (hV : 0 ≤ V) (hm₁ : M ≤ m) (hm₂ : m ≤ M₂)
    (hv₁ : V ≤ v) (hv₂ : v ≤ V₂)
    (hM₂ : M₂ ≤ (1+σ)*M) (hV₂ : V₂ ≤ (1+σ)*V)
    (hx₁ : δ*H ≤ m*v) (hx₂ : m*v ≤ (1-δ)*H) :
    δ*H/2 ≤ M*V ∧ M₂*V₂ ≤ (1-δ/2)*H := by
  have hfactor : (1+σ)^2 ≤ 1 + δ/4 := by
    have h₁ : 0 ≤ σ * (1-σ) := mul_nonneg hσ (by linarith)
    nlinarith
  have hfactor₁ : 0 ≤ (1+σ)^2 := sq_nonneg _
  have hMV : 0 ≤ M*V := mul_nonneg hM hV
  have hmv : 0 ≤ m*v := mul_nonneg (hM.trans hm₁) (hV.trans hv₁)
  have hupper : M₂*V₂ ≤ (1+σ)^2*(M*V) := by
    calc
      _ ≤ ((1+σ)*M)*((1+σ)*V) := mul_le_mul hM₂ hV₂ (hV.trans (hv₁.trans hv₂)) (by positivity)
      _ = _ := by ring
  have hlower : M*V ≤ m*v := mul_le_mul hm₁ hv₁ hV (hM.trans hm₁)
  have hinside := mul_le_mul hm₂ hv₂ (hV.trans hv₁) (hM.trans (hm₁.trans hm₂))
  constructor
  · have hle : δ*H ≤ (1+δ/4)*(M*V) :=
      (hx₁.trans (hinside.trans hupper)).trans (mul_le_mul_of_nonneg_right hfactor hMV)
    have hone : (1+δ/4)*(M*V) ≤ 2*(M*V) :=
      mul_le_mul_of_nonneg_right (by linarith) hMV
    linarith [hle.trans hone]
  · have hle : M₂*V₂ ≤ (1+δ/4)*((1-δ)*H) :=
      hupper.trans ((mul_le_mul_of_nonneg_right hfactor hMV).trans
        (mul_le_mul_of_nonneg_left (hlower.trans hx₂) (by positivity)))
    nlinarith [mul_nonneg (sq_nonneg δ) hH.le, mul_nonneg hδ.le hH.le]

theorem target_rectangle_hypotheses {H M V M₂ V₂ Y : ℕ} {δ : ℝ}
    (hH : 0 < H) (hδ : 0 < δ)
    (hLow : δ*(H:ℝ)/2 ≤ (M:ℝ)*V)
    (hHigh : (M₂:ℝ)*V₂ ≤ (1-δ/2)*(H:ℝ))
    (hY : 2/δ ≤ (Y:ℝ)) :
    M₂*V₂ < H ∧ (H:ℝ) ≤ (Y:ℝ)*M*V := by
  have hH' : (0:ℝ) < H := by exact_mod_cast hH
  constructor
  · have hlt : (M₂:ℝ)*V₂ < H := hHigh.trans_lt (by nlinarith [mul_pos hδ hH'])
    exact_mod_cast hlt
  · have hlow := mul_le_mul hY hLow (by positivity) (Nat.cast_nonneg Y)
    have heq : 2/δ*(δ*(H:ℝ)/2) = H := by field_simp
    rw [heq] at hlow
    simpa [mul_assoc] using hlow

/-- The determinant row on one rectangle, specialized to the dyadic weight. -/
def markedRow (H Y M₁ M₂ V₁ V₂ : ℕ) (ε : ℝ) (Jp : Finset ℕ)
    (β : ℕ → ℂ) (q : ℕ) : ℂ :=
  let L := Real.log (H : ℝ)
  let z := Real.exp (L ^ ((3 : ℝ) / 4))
  let inInt := fun j p : ℕ =>
    p.Prime ∧ ¬ p ∣ H ∧
      Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
  let A_Y := (Icc Y (4*Y)).filter fun a =>
    ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
  let I_M := (Ioc M₁ M₂).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
  ∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ v ∈ (Ioc V₁ V₂).filter (fun v => H - m*v = a*q),
    ((markBump ((a:ℝ)/Y) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * β v

theorem marked_row_pairing_verified (ε Cβ A : ℝ) (he : 0 < ε) (he' : ε < 1)
    (hCβ : 0 < Cβ) (hA : 0 < A) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ C > (0:ℝ), ∃ H₀ : ℕ, 4 ≤ H₀ ∧
      ∀ H ≥ H₀, Even H →
        let L := Real.log (H : ℝ)
        let B₀ := ⌊(1/2 - ε/4)*Real.log L/Real.log 2⌋₊
        ∀ Jp ∈ (Finset.range B₀).powersetCard k,
          (∀ j₁ ∈ Jp, ∀ j₂ ∈ Jp, j₁ < j₂ → j₁ + 3 ≤ j₂) →
        ∀ M V M₁ M₂ V₁ V₂ Y : ℕ,
          (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (M : ℝ) →
          (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (V : ℝ) →
          M ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2*M →
          V ≤ V₁ → V₁ ≤ V₂ → V₂ ≤ 2*V →
          M₂*V₂ < H → 1 ≤ Y →
          Real.exp (L ^ (ε/8))/4 ≤ (Y:ℝ) →
          (Y:ℝ) ≤ Real.exp (2*L ^ (1/2 - ε/8)) →
          (H:ℝ) ≤ (Y:ℝ)*M*V →
        ∀ β : ℕ → ℂ, (∀ v, ‖β v‖ ≤ L ^ Cβ) →
        ∀ B : ℕ → ℂ, ∀ K J : ℝ, 0 ≤ K →
          (∑ q ∈ Icc 1 H, ‖B q‖ ^ 2) ≤ K*((H:ℝ)/Y)*L^J →
          ‖∑ q ∈ Icc 1 H, B q * markedRow H Y M₁ M₂ V₁ V₂ ε Jp β q‖ ^ 2 ≤
            (K*C)*(H:ℝ)^2 * L^(J-A) := by
  obtain ⟨A₀, hA₀, k, hk, C, hC, H₀, hH₀, hb⟩ :=
    with_verified_chowla_inputs ε he he' Cβ A hCβ hA
      markBump markBump_smooth markBump_support markBump_bounds
      detBump detBump_smooth detBump_one detBump_support detBump_even detBump_bounds
  refine ⟨k,hk,C,hC,H₀,hH₀, ?_⟩
  intro H hH heven L B₀ Jp hJp hSep M V M₁ M₂ V₁ V₂ Y hM hV hM₁ hM₁₂ hM₂ hV₁ hV₁₂ hV₂
    hMV hY hY₂ hY₃ hY₄ β hβ B K J hK hB
  have hT := hb H hH heven Jp hJp hSep M V M₁ M₂ V₁ V₂ Y
    hM hV hM₁ hM₁₂ hM₂ hV₁ hV₁₂ hV₂ hMV hY hY₂ hY₃ hY₄ β hβ
  have ht : (∑ q ∈ Icc 1 H, ‖markedRow H Y M₁ M₂ V₁ V₂ ε Jp β q‖ ^ 2) ≤
      C*((M:ℝ)*(V:ℝ))*(Y:ℝ)/L^A := by
    simpa only [markedRow, L, Complex.ofReal_mul, Complex.ofReal_intCast] using hT
  have hH4 : 4 ≤ H := hH₀.trans hH
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  have hYr : 0 < (Y:ℝ) := by exact_mod_cast hY
  have hprod : (M:ℝ)*(V:ℝ) ≤ H := by
    exact_mod_cast (Nat.mul_le_mul (hM₁.trans hM₁₂) (hV₁.trans hV₁₂)).trans hMV.le
  apply pairing_of_row_bounds _ B (markedRow H Y M₁ M₂ V₁ V₂ ε Jp β)
    (Nat.cast_nonneg H) hYr hL hK hB
  refine ht.trans ?_
  calc
    _ = (C*(Y:ℝ))*((M:ℝ)*(V:ℝ))/L^A := by ring
    _ ≤ (C*(Y:ℝ))*(H:ℝ)/L^A := by gcongr
    _ = _ := by ring

end
end B22BalancedMarked

end

section

open Finset

namespace B22BalancedPrimeLineBound

open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux
open B22BalancedExactBlocks B22BalancedOriginalAffine

noncomputable section

open scoped Classical

set_option maxHeartbeats 1200000 in
/-- Connect the affine two-residue sieve to the original products and retain
both logarithmic weights on the original primes. -/
theorem original_primeLine_sieve {n a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hg : a.gcd b ∣ n) (S : Finset ℕ) (k : ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ cutoff n ∧
      ¬(p:ℤ) ∣ ((a/a.gcd b:ℕ):ℤ) ∧ ¬(p:ℤ) ∣ ((b/a.gcd b:ℕ):ℤ) ∧
      ¬(p:ℤ) ∣ ((n/a.gcd b:ℕ):ℤ)) :
    primeLineWeight n a b ≤ (Real.log (n:ℝ))^2 *
      affineSieveBudget S ((n/a.gcd b)/((a/a.gcd b)*(b/a.gcd b))+1) k := by
  let g := a.gcd b
  let A := a/g
  let B := b/g
  let N := n/g
  have hg₀ : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hA : 0 < A := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)) hg₀
  have hB : 0 < B := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right _ _)) hg₀
  have hcop : A.Coprime B := Nat.coprime_div_gcd_div_gcd hg₀
  have ha' : g*A=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hb' : g*B=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hn' : g*N=n := Nat.mul_div_cancel' hg
  let s := primeFibre n a
  let t := primeFibre n b
  have hs : ∀ p ∈ s, p.Prime ∧ cutoff n < p :=
    fun p hp => ⟨(mem_filter.mp hp).2,(mem_Ioc.mp (mem_filter.mp hp).1).1⟩
  have ht : ∀ p ∈ t, p.Prime ∧ cutoff n < p :=
    fun p hp => ⟨(mem_filter.mp hp).2,(mem_Ioc.mp (mem_filter.mp hp).1).1⟩
  have hsol (p q : ℕ) : a*p+b*q=n ↔ A*p+B*q=N := by
    rw [← ha', ← hb', ← hn', mul_assoc, mul_assoc, ← mul_add]
    exact ⟨Nat.eq_of_mul_eq_mul_left hg₀, congrArg (g * ·)⟩
  have hcard := affine_prime_pairs_le_sieve hA hB hcop s t S hs ht hS k
  let F := affinePrimes A B N s t
  have hweighted : primeLineWeight n a b = ∑ r ∈ F, Real.log (r.1:ℝ)*Real.log (r.2:ℝ) := by
    unfold primeLineWeight F affinePrimes
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    simp only [hsol p q]
  rw [hweighted]
  calc
    _ ≤ ∑ _r ∈ F, (Real.log (n:ℝ))^2 := by
      refine sum_le_sum fun r hr => ?_
      have hr' := mem_product.mp (mem_filter.mp hr).1
      have hp := hs r.1 hr'.1
      have hq := ht r.2 hr'.2
      have hp' := (mem_Ioc.mp (mem_filter.mp hr'.1).1).2.trans (Nat.div_le_self n a)
      have hq' := (mem_Ioc.mp (mem_filter.mp hr'.2).1).2.trans (Nat.div_le_self n b)
      rw [pow_two]
      exact mul_le_mul
        (Real.log_le_log (by exact_mod_cast hp.1.pos) (by exact_mod_cast hp'))
        (Real.log_le_log (by exact_mod_cast hq.1.pos) (by exact_mod_cast hq'))
        (Real.log_nonneg (by exact_mod_cast hq.1.one_le))
        (Real.log_nonneg (by exact_mod_cast hp.1.one_le.trans hp'))
    _ = (Real.log (n:ℝ))^2 * (F.card:ℝ) := by simp [nsmul_eq_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcard (sq_nonneg _)

end
end B22BalancedPrimeLineBound

end

section

open Finset

namespace B22BalancedRoughMoment

noncomputable section
open scoped Classical

def roughWeight (S : Finset ℕ) (w : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∏ p ∈ S, (1 - restrictedWeight w m p)

def tiltSieveWeight (small : Finset ℕ) (u : ℝ) (p : ℕ) : ℝ :=
  if p ∈ small then 1 else 1 - u

theorem roughWeight_tilt (small middle : Finset ℕ) (hd : Disjoint small middle) (u : ℝ) (y : ℕ) :
    roughWeight (small ∪ middle) (tiltSieveWeight small u) y =
      if ∀ p ∈ small, ¬p ∣ y then u ^ (middle.filter (fun p => p ∣ y)).card else 0 := by
  have hmiddle :
      (∏ p ∈ middle, (1 - restrictedWeight (tiltSieveWeight small u) y p)) =
        u ^ (middle.filter (fun p => p ∣ y)).card := by
    rw [← prod_const, prod_filter]
    refine prod_congr rfl fun p hp => ?_
    have hnp : p ∉ small := fun h => Finset.disjoint_left.mp hd h hp
    by_cases h : p ∣ y
    · simp [restrictedWeight, tiltSieveWeight, hnp, h]
    · simp [restrictedWeight, h]
  rw [roughWeight, prod_union hd, hmiddle]
  by_cases h : ∀ p ∈ small, ¬p ∣ y
  · have he : (∏ p ∈ small, (1 - restrictedWeight (tiltSieveWeight small u) y p)) = 1 :=
      prod_eq_one fun p hp => by simp [restrictedWeight, h p hp]
    rw [he, one_mul, ite_eq_left h]
  · have hex : ∃ p, ∃ _ : p ∈ small, p ∣ y := by
      simpa only [not_forall, not_imp, not_not] using h
    obtain ⟨p, hp, hy⟩ := hex
    have hzero : 1 - restrictedWeight (tiltSieveWeight small u) y p = 0 := by
      simp [restrictedWeight, tiltSieveWeight, hp, hy]
    rw [prod_eq_zero hp hzero, zero_mul, ite_eq_right h]

open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux in
theorem original_cutoff_eq_squarefree_sum {y : ℕ} (hy : 0 < y) (D : ℕ) :
    cutoffMoebius D y =
      ∑ d ∈ ((Icc 1 D).filter Squarefree).filter (fun d => d ∣ y),
        -((ArithmeticFunction.moebius d : ℤ) : ℝ) := by
  let ds := y.divisors.filter (fun d => d ≤ D)
  have hset : ds.filter Squarefree = ((Icc 1 D).filter Squarefree).filter (fun d => d ∣ y) := by
    ext d
    simp only [ds, mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨hd, _⟩, hD⟩, hsq⟩
      exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hd hy, hD⟩, hsq⟩, hd⟩
    · rintro ⟨⟨⟨_, hD⟩, hsq⟩, hd⟩
      exact ⟨⟨⟨hd, hy.ne'⟩, hD⟩, hsq⟩
  rw [← hset, cutoffMoebius]
  symm
  refine sum_subset (filter_subset _ _) fun d hd hn => ?_
  have hsq : ¬Squarefree d := fun hs => hn (mem_filter.mpr ⟨hd, hs⟩)
  simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]

open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux in
theorem original_cutoff_eq_of_primeFactors {y z : ℕ} (hy : 0 < y) (hz : 0 < z)
    (h : y.primeFactors = z.primeFactors) (D : ℕ) :
    cutoffMoebius D y = cutoffMoebius D z := by
  rw [original_cutoff_eq_squarefree_sum hy, original_cutoff_eq_squarefree_sum hz]
  refine sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [mem_filter]
  by_cases hd : Squarefree d
  · rw [← Nat.prod_primeFactors_of_squarefree hd,
      Nat.prod_primeFactors_dvd_iff hy.ne', Nat.prod_primeFactors_dvd_iff hz.ne', h]
  · simp [hd]

open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux in
theorem original_cutoff_split_rough_rest {a y : ℕ} (ha : 0 < a) (hy : 0 < y) (D : ℕ) :
    let a₀ := ∏ p ∈ a.primeFactors \ y.primeFactors, p
    cutoffMoebius D (a * y) =
      ∑ e ∈ a₀.divisors,
        ((ArithmeticFunction.moebius e : ℤ) : ℝ) * cutoffMoebius (D / e) y := by
  dsimp only
  let a₀ := ∏ p ∈ a.primeFactors \ y.primeFactors, p
  have ha₀ : 0 < a₀ :=
    prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).pos
  have hp : a₀.primeFactors = a.primeFactors \ y.primeFactors :=
    Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
  have hc : a₀.Coprime y := by
    apply Nat.coprime_of_dvd
    intro p hq hd₀ hdy
    have hp₀ := hq.mem_primeFactors hd₀ ha₀.ne'
    rw [hp, mem_sdiff] at hp₀
    exact hp₀.2 (hq.mem_primeFactors hdy hy.ne')
  have he : (a * y).primeFactors = (a₀ * y).primeFactors := by
    rw [Nat.primeFactors_mul ha.ne' hy.ne', Nat.primeFactors_mul ha₀.ne' hy.ne', hp]
    ext p
    simp only [mem_union, mem_sdiff]
    tauto
  exact (original_cutoff_eq_of_primeFactors (Nat.mul_pos ha hy) (Nat.mul_pos ha₀ hy) he D).trans
    (cutoffMoebius_coprime hc)

theorem roughWeight_mul (S : Finset ℕ) (w : ℕ → ℝ) (k y : ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    roughWeight S w (k * y) =
      (∏ p ∈ S.filter (fun p => p ∣ k), (1 - w p)) *
        roughWeight (S.filter (fun p => ¬p ∣ k)) w y := by
  unfold roughWeight
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => p ∣ k)]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hk := (Finset.mem_filter.mp hp).2
    simp [restrictedWeight, dvd_mul_of_dvd_left hk]
  · refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨hs, hk⟩ := Finset.mem_filter.mp hp
    have he : p ∣ k * y ↔ p ∣ y := (hS p hs).dvd_mul.trans (or_iff_right hk)
    simp [restrictedWeight, he]

theorem sum_multiples_rescale (X k : ℕ) (hk : 0 < k) (F : ℕ → ℝ) :
    (∑ m ∈ (Ioc 0 X).filter (fun m => k ∣ m), F m) = ∑ y ∈ Ioc 0 (X / k), F (k * y) := by
  refine Finset.sum_bij' (fun m _ => m / k) (fun y _ => k * y) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm, hdiv⟩ := Finset.mem_filter.mp hm
    obtain ⟨hpos, hle⟩ := Finset.mem_Ioc.mp hm
    have he := Nat.mul_div_cancel' hdiv
    have hp : 0 < m / k := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, mul_zero] at he
      omega
    exact Finset.mem_Ioc.mpr ⟨hp, Nat.div_le_div_right hle⟩
  · intro y hy
    obtain ⟨hpos, hle⟩ := Finset.mem_Ioc.mp hy
    have hle' : k * y ≤ X := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hk).1 hle
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.mul_pos hk hpos, hle'⟩, dvd_mul_right _ _⟩
  · intro m hm
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2
  · intro y _
    rw [mul_comm k y, Nat.mul_div_cancel _ hk]
  · intro m hm
    rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2]

theorem weighted_progression_bonferroni (S : Finset ℕ) (w : ℕ → ℝ)
    (hS : ∀ p ∈ S, p.Prime) (hw : ∀ p ∈ S, 0 ≤ w p ∧ w p ≤ 1)
    (X k J : ℕ) (hk : 0 < k) :
    let S₀ := S.filter (fun p => p ∣ k)
    let S₁ := S.filter (fun p => ¬p ∣ k)
    let v₀ := ∏ p ∈ S₀, (1 - w p)
    |(∑ m ∈ (Ioc 0 X).filter (fun m => k ∣ m), roughWeight S w m) -
        v₀ * ((X : ℝ) / k) * ∏ p ∈ S₁, (1 - w p / p)| ≤
      v₀ * (2 * ((X : ℝ) / k) * ((∑ p ∈ S₁, w p / p) ^ (J + 1) / (J + 1).factorial) +
        ((S₁.powerset.filter (fun t => t.card ≤ J)).card : ℝ) + 1) := by
  dsimp only
  let S₀ := S.filter (fun p => p ∣ k)
  let S₁ := S.filter (fun p => ¬p ∣ k)
  let V := ∏ p ∈ S₁, (1 - w p / p)
  let v₀ := ∏ p ∈ S₀, (1 - w p)
  let t := X / k
  let R := ∑ y ∈ Ioc 0 t, roughWeight S₁ w y
  let E := ((∑ p ∈ S₁, w p / p) ^ (J + 1) / (J + 1).factorial)
  let B := (S₁.powerset.filter (fun u => u.card ≤ J)).card
  change |(∑ m ∈ (Ioc 0 X).filter (fun m => k ∣ m), roughWeight S w m) - v₀ * (↑X / ↑k) * V| ≤
    v₀ * (2 * (↑X / ↑k) * E + (B : ℝ) + 1)
  have hv₀ : 0 ≤ v₀ := Finset.prod_nonneg fun p hp => sub_nonneg.mpr (hw p (mem_filter.mp hp).1).2
  have hv (p : ℕ) (hp : p ∈ S₁) : 0 ≤ 1 - w p / p ∧ 1 - w p / p ≤ 1 := by
    have hp₀ : (0 : ℝ) < p := Nat.cast_pos.mpr (hS p (mem_filter.mp hp).1).pos
    obtain ⟨h₀, h₁⟩ := hw p (mem_filter.mp hp).1
    have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast (hS p (mem_filter.mp hp).1).one_le
    exact ⟨sub_nonneg.mpr ((div_le_one hp₀).mpr (h₁.trans hp₁)), sub_le_self _ (div_nonneg h₀ hp₀.le)⟩
  have hV₀ : 0 ≤ V := Finset.prod_nonneg fun p hp => (hv p hp).1
  have hV₁ : V ≤ 1 := Finset.prod_le_one₀ (fun p hp => (hv p hp).1) (fun p hp => (hv p hp).2)
  have hE : 0 ≤ E := by
    have hn : 0 ≤ ∑ p ∈ S₁, w p / p := Finset.sum_nonneg fun p hp =>
      div_nonneg (hw p (mem_filter.mp hp).1).1 (Nat.cast_nonneg _)
    dsimp [E]
    positivity
  have hsum :
      (∑ m ∈ (Ioc 0 X).filter (fun m => k ∣ m), roughWeight S w m) = v₀ * R := by
    rw [sum_multiples_rescale X k hk, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => roughWeight_mul S w k y hS
  have hinner : |R - (t : ℝ) * V| ≤ 2 * (t : ℝ) * E + (B : ℝ) :=
    rough_count_bonferroni_tail S₁ _ (fun p hp => hS p (mem_filter.mp hp).1)
      (fun p hp => hw p (mem_filter.mp hp).1) t J
  have hdiff : |(t : ℝ) * V - ((X : ℝ) / k) * V| ≤ 1 := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hV₀]
    exact (mul_le_mul_of_nonneg_right (real_div_rounding X k hk).2 hV₀).trans (by simpa only [one_mul] using hV₁)
  have hlarge : 2 * (t : ℝ) * E + (B : ℝ) ≤ 2 * ((X : ℝ) / k) * E + (B : ℝ) := by
    have h := (real_div_rounding X k hk).1
    gcongr
  rw [hsum, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg hv₀]
  apply mul_le_mul_of_nonneg_left _ hv₀
  exact (abs_sub_le _ ((t : ℝ) * V) _).trans (add_le_add (hinner.trans hlarge) hdiff)

theorem weighted_cutoff_square_expand (X : ℕ) (D : Finset ℕ) (v : ℕ → ℝ) (F : ℕ → ℝ) :
    (∑ y ∈ Ioc 0 X, F y * (∑ d ∈ D.filter (fun d => d ∣ y), v d) ^ 2) =
      ∑ d ∈ D, ∑ e ∈ D, v d * v e *
        (∑ y ∈ (Ioc 0 X).filter (fun y => Nat.lcm d e ∣ y), F y) := by
  have hpoint (y : ℕ) :
      F y * (∑ d ∈ D.filter (fun d => d ∣ y), v d) ^ 2 =
        ∑ d ∈ D, ∑ e ∈ D, if Nat.lcm d e ∣ y then v d * v e * F y else 0 := by
    rw [sum_filter, pow_two, sum_mul, mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    by_cases hd : d ∣ y <;> by_cases he : e ∣ y <;>
      simp [Nat.lcm_dvd_iff, hd, he, mul_comm, mul_left_comm]
  simp_rw [hpoint]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]

def sieveDensity (S : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∏ p ∈ S, (1 - w p / p)

def localDensity (S : Finset ℕ) (w : ℕ → ℝ) (p : ℕ) : ℝ :=
  if p ∈ S then (1 - w p) / (1 - w p / p) else 1

private theorem sieveFactor_pos {p : ℕ} {w : ℝ} (hp : p.Prime) (hw : w ≤ 1) :
    0 < 1 - w / (p : ℝ) := by
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact sub_pos.mpr ((div_lt_one hp₀).mpr (hw.trans_lt hp₁))

/-- The progression's main term uses the same prime-factor kernel as the cutoff-square identity. -/
theorem progression_main_density (S : Finset ℕ) (w : ℕ → ℝ)
    (hS : ∀ p ∈ S, p.Prime) (hw : ∀ p ∈ S, w p ≤ 1)
    (X : ℝ) (k : ℕ) (hk : Squarefree k) :
    (∏ p ∈ S.filter (fun p => p ∣ k), (1 - w p)) * (X / k) *
        ∏ p ∈ S.filter (fun p => ¬p ∣ k), (1 - w p / p) =
      X * sieveDensity S w *
        supportWeight (fun p => localDensity S w p / p) k.primeFactors := by
  let S₀ := S.filter (fun p => p ∣ k)
  let S₁ := S.filter (fun p => ¬p ∣ k)
  have hfilter : k.primeFactors.filter (fun p => p ∈ S) = S₀ := by
    ext p
    simp only [S₀, mem_filter, Nat.mem_primeFactors_of_ne_zero hk.ne_zero]
    exact ⟨fun ⟨⟨_, hd⟩, hs⟩ => ⟨hs, hd⟩, fun ⟨hs, hd⟩ => ⟨⟨hS p hs, hd⟩, hs⟩⟩
  have hlocal :
      (∏ p ∈ k.primeFactors, localDensity S w p) =
        ∏ p ∈ S₀, (1 - w p) / (1 - w p / p) := by
    simp only [localDensity, ← prod_filter, hfilter]
  have hsplit : sieveDensity S w =
      (∏ p ∈ S₀, (1 - w p / p)) * ∏ p ∈ S₁, (1 - w p / p) :=
    (prod_filter_mul_prod_filter_not S (fun p => p ∣ k) _).symm
  have hcancel :
      (∏ p ∈ S₀, (1 - w p / p)) * (∏ p ∈ S₀, (1 - w p) / (1 - w p / p)) =
        ∏ p ∈ S₀, (1 - w p) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    obtain ⟨hs, _⟩ := mem_filter.mp hp
    have hn := (sieveFactor_pos (hS p hs) (hw p hs)).ne'
    field_simp
  have hprod : (∏ p ∈ k.primeFactors, (p : ℝ)) = (k : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hk]
  change (∏ p ∈ S₀, (1 - w p)) * (X / k) * ∏ p ∈ S₁, (1 - w p / p) =
    X * sieveDensity S w * supportWeight (fun p => localDensity S w p / p) k.primeFactors
  rw [supportWeight, prod_div_distrib, hprod, hlocal, hsplit, ← hcancel]
  ring

private theorem squarefree_lcm {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) :
    Squarefree (Nat.lcm d e) := by
  let P := (Nat.lcm d e).primeFactors
  have hPd : d.primeFactors ⊆ P := by
    unfold P
    rw [primeFactors_lcm_of_pos (Nat.pos_of_ne_zero hd.ne_zero) (Nat.pos_of_ne_zero he.ne_zero)]
    exact subset_union_left
  have hPe : e.primeFactors ⊆ P := by
    unfold P
    rw [primeFactors_lcm_of_pos (Nat.pos_of_ne_zero hd.ne_zero) (Nat.pos_of_ne_zero he.ne_zero)]
    exact subset_union_right
  have hdvd : Nat.lcm d e ∣ ∏ p ∈ P, p := Nat.lcm_dvd
    (by rw [← Nat.prod_primeFactors_of_squarefree hd]; exact prod_dvd_prod_of_subset _ _ _ hPd)
    (by rw [← Nat.prod_primeFactors_of_squarefree he]; exact prod_dvd_prod_of_subset _ _ _ hPe)
  exact (Nat.lcm d e).squarefree_prod_primeFactors.squarefree_of_dvd hdvd

def progressionError (S : Finset ℕ) (w : ℕ → ℝ) (X k J : ℕ) : ℝ :=
  let S₀ := S.filter (fun p => p ∣ k)
  let S₁ := S.filter (fun p => ¬p ∣ k)
  (∏ p ∈ S₀, (1 - w p)) *
    (2 * ((X : ℝ) / k) * ((∑ p ∈ S₁, w p / p) ^ (J + 1) / (J + 1).factorial) +
      ((S₁.powerset.filter (fun t => t.card ≤ J)).card : ℝ) + 1)

/-- The weighted cutoff square has the finite Euler-product main term, with
each floor and sieve-tail error counted once for its actual lcm. -/
theorem weighted_cutoff_square_main (S D : Finset ℕ) (w v : ℕ → ℝ) (X J : ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hw : ∀ p ∈ S, 0 ≤ w p ∧ w p ≤ 1)
    (hD : ∀ d ∈ D, Squarefree d) :
    |(∑ y ∈ Ioc 0 X, roughWeight S w y * (∑ d ∈ D.filter (fun d => d ∣ y), v d) ^ 2) -
      ((X : ℝ) * sieveDensity S w) *
        ∑ d ∈ D, ∑ e ∈ D, v d * v e *
          supportWeight (fun p => localDensity S w p / p) (Nat.lcm d e).primeFactors| ≤
      ∑ d ∈ D, ∑ e ∈ D, |v d * v e| * progressionError S w X (Nat.lcm d e) J := by
  let K (d e : ℕ) := supportWeight (fun p => localDensity S w p / p) (Nat.lcm d e).primeFactors
  let F (d e : ℕ) := ∑ y ∈ (Ioc 0 X).filter (fun y => Nat.lcm d e ∣ y), roughWeight S w y
  let M := (X : ℝ) * sieveDensity S w
  have hstep (d e : ℕ) (hd : d ∈ D) (he : e ∈ D) :
      |F d e - M * K d e| ≤ progressionError S w X (Nat.lcm d e) J := by
    have hsq := squarefree_lcm (hD d hd) (hD e he)
    have h := weighted_progression_bonferroni S w hS hw X (Nat.lcm d e) J
      (Nat.pos_of_ne_zero hsq.ne_zero)
    dsimp only at h
    rw [progression_main_density S w hS (fun p hp => (hw p hp).2) _ _ hsq] at h
    exact h
  rw [weighted_cutoff_square_expand]
  change |(∑ d ∈ D, ∑ e ∈ D, v d * v e * F d e) -
    M * ∑ d ∈ D, ∑ e ∈ D, v d * v e * K d e| ≤ _
  simp_rw [mul_sum, ← sum_sub_distrib, show ∀ d e : ℕ,
      v d * v e * F d e - M * (v d * v e * K d e) = (v d * v e) * (F d e - M * K d e) by
        intro d e
        ring]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun d hd => (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun e he => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hstep d e hd he) (abs_nonneg _)

end

end B22BalancedRoughMoment

end

section

open Filter Finset

namespace B22BalancedSieveError

open B22BalancedOriginalAffine

noncomputable section

theorem factorial_log_cost {L X C J : ℝ} (hL : 1 ≤ L) (hX : 0 ≤ X)
    (hC : 0 ≤ C) (hXL : X ≤ C*Real.log L) (j : ℕ)
    (hj : (2*C+J)*Real.log L ≤ (j:ℝ)*Real.log 2) :
    X^j/(j.factorial:ℝ) ≤ L^(-J) := by
  have h₂ : (0:ℝ) < 2^j := by positivity
  have ha := Real.pow_div_factorial_le_exp (2*X) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hX) j
  have hb : (2:ℝ)^j = Real.exp ((j:ℝ)*Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hm : (2:ℝ)^j * (X^j/(j.factorial:ℝ)) = (2*X)^j/(j.factorial:ℝ) := by
    rw [mul_pow]
    ring
  calc
    _ ≤ Real.exp (2*X)/(2^j) := (le_div_iff₀ h₂).mpr (by rw [mul_comm,hm]; exact ha)
    _ = Real.exp (2*X - (j:ℝ)*Real.log 2) := by rw [hb,Real.exp_sub]
    _ ≤ Real.exp (Real.log L * (-J)) := Real.exp_le_exp.mpr (by nlinarith)
    _ = _ := (Real.rpow_def_of_pos (zero_lt_one.trans_le hL) _).symm

theorem powerset_prefix_error (S : Finset ℕ) (k : ℕ) :
    (∑ t ∈ S.powerset.filter (fun t => t.card ≤ k), (2:ℝ)^t.card) ≤
      (k+1:ℕ) * (2*(max 1 S.card:ℕ) : ℝ)^k := by
  let T := S.powerset.filter (fun t => t.card ≤ k)
  have hT : ∀ t ∈ T, t.card ∈ range (k+1) := fun t ht =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp ht).2)
  have hbase : (1:ℝ) ≤ 2*(max 1 S.card:ℕ) := by
    have : (1:ℝ) ≤ (max 1 S.card:ℕ) := by exact_mod_cast le_max_left 1 S.card
    linarith
  change (∑ t ∈ T, (2:ℝ)^t.card) ≤ _
  rw [← sum_fiberwise_of_maps_to hT]
  calc
    _ ≤ ∑ _j ∈ range (k+1), (2*(max 1 S.card:ℕ):ℝ)^k := by
      refine sum_le_sum fun j hj => ?_
      let U := T.filter (fun t => t.card = j)
      have hU : U ⊆ S.powersetCard j := fun t ht =>
        mem_powersetCard.mpr ⟨mem_powerset.mp (mem_filter.mp (mem_filter.mp ht).1).1,
          (mem_filter.mp ht).2⟩
      have hUj : ((U.card:ℕ):ℝ) ≤ ((max 1 S.card:ℕ):ℝ)^j := by
        have hh : U.card ≤ (max 1 S.card)^j :=
          (card_le_card hU).trans
            (by rw [Finset.card_powersetCard]; exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (le_max_right _ _) _))
        exact_mod_cast hh
      have hterm' : (∑ t ∈ U, (2:ℝ)^t.card) = (U.card:ℝ)*2^j := by
        trans ∑ _t ∈ U, (2:ℝ)^j
        · exact sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]
        · simp only [sum_const,nsmul_eq_mul]
      change (∑ t ∈ U, (2:ℝ)^t.card) ≤ _
      rw [hterm']
      calc
        _ ≤ ((max 1 S.card:ℕ):ℝ)^j*2^j := mul_le_mul_of_nonneg_right hUj (by positivity)
        _ = (2*(max 1 S.card:ℕ):ℝ)^j := by rw [mul_pow,mul_comm]
        _ ≤ _ := pow_le_pow_right₀ hbase (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]

theorem affine_budget_control (S : Finset ℕ) (len k : ℕ) {R E : ℝ}
    (hR : (∏ p ∈ S, (1-2/(p:ℝ))) ≤ R)
    (hE : ((∑ p ∈ S, 2/(p:ℝ))^(k+1)/(k+1).factorial) ≤ E) :
    affineSieveBudget S len k ≤
      (len:ℝ)*(R+2*E) + 2*(k+2:ℕ)*(2*(max 1 S.card:ℕ):ℝ)^(k+1) := by
  let T := S.powerset.filter (fun t => t.card ≤ k+1)
  have hl : (S.powerset.filter (fun t => t.card ≤ k)) ⊆ T :=
    fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2.trans (Nat.le_succ k)⟩
  have hr : S.powersetCard (k+1) ⊆ T :=
    fun t ht => mem_filter.mpr ⟨mem_powerset.mpr (mem_powersetCard.mp ht).1,
      (mem_powersetCard.mp ht).2.le⟩
  have hL := (sum_le_sum_of_subset_of_nonneg hl (f := fun t => (2:ℝ)^t.card)
    fun t _ _ => by positivity).trans (powerset_prefix_error S (k+1))
  have hR' := (sum_le_sum_of_subset_of_nonneg hr (f := fun t => (2:ℝ)^t.card)
    fun t _ _ => by positivity).trans (powerset_prefix_error S (k+1))
  unfold affineSieveBudget
  have h₁ := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg len)
  have h₂ := mul_le_mul_of_nonneg_left hE (show 0 ≤ 2*(len:ℝ) by positivity)
  have hk : k+1+1 = k+2 := by omega
  rw [hk] at hL hR'
  calc
    _ ≤ (len:ℝ)*R + (2*(len:ℝ)*E +
      (k+2:ℕ)*(2*(max 1 S.card:ℕ):ℝ)^(k+1) +
      (k+2:ℕ)*(2*(max 1 S.card:ℕ):ℝ)^(k+1)) :=
        (add_le_add) h₁ (add_le_add (add_le_add h₂ hL) hR')
    _ = _ := by ring


set_option maxHeartbeats 900000 in
/-- The combined CRT floor error has subpower growth when the sieve degree
is logarithmic and the logarithm of the prime cutoff is a sublinear power. -/
theorem floor_budget_eventually {A θ ε : ℝ} (hA : 0 < A)
    (hθ₀ : 0 ≤ θ) (hθ : θ < 1) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ k : ℕ, ∀ Y : ℝ,
      ((k+2:ℕ):ℝ) ≤ A*Real.log L → 1 ≤ Y → Real.log Y ≤ 2*L^θ →
      ((k+2:ℕ):ℝ)*Y^(k+1) ≤ Real.exp (ε*L) := by
  let c := ε/(3*A)
  have hc : 0 < c := by unfold c; positivity
  have hlittle := (isLittleO_log_rpow_rpow_atTop (1:ℝ) (sub_pos.mpr hθ)).bound hc
  filter_upwards [eventually_ge_atTop (1:ℝ), hlittle] with L hL hsmall
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  simp only [Real.rpow_one, Real.norm_of_nonneg hlog,
    Real.norm_of_nonneg (Real.rpow_nonneg hLp.le _)] at hsmall
  intro k Y hk hY hYlog
  have hYp : 0 < Y := zero_lt_one.trans_le hY
  have hk₀ : (0:ℝ) < (k+2:ℕ) := by positivity
  have hdeg : ((k+1:ℕ):ℝ) ≤ A*Real.log L :=
    (by exact_mod_cast (show k+1≤k+2 by omega) : ((k+1:ℕ):ℝ) ≤ (k+2:ℕ)).trans hk
  have hLp₁ : 1 ≤ L^θ := Real.one_le_rpow hL hθ₀
  have hYlog₀ : 0 ≤ Real.log Y := Real.log_nonneg hY
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_mul hk₀.ne' (pow_ne_zero _ hYp.ne'), Real.log_pow]
  calc
    _ ≤ A*Real.log L + (A*Real.log L)*(2*L^θ) := by
      exact add_le_add ((Real.log_le_sub_one_of_pos hk₀).trans (by linarith))
        (mul_le_mul hdeg hYlog hYlog₀ (by positivity))
    _ ≤ (3*A)*Real.log L*L^θ := by
      have h := mul_le_mul_of_nonneg_left hLp₁ (show 0 ≤ A*Real.log L by positivity)
      nlinarith
    _ ≤ (3*A)*(c*L^(1-θ))*L^θ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall (by positivity)) (by positivity)
    _ = _ := by
      rw [show (3*A)*(c*L^(1-θ))*L^θ = ((3*A)*c)*(L^(1-θ)*L^θ) by ring,
        ← Real.rpow_add hLp, show 1-θ+θ=1 by ring, Real.rpow_one]
      unfold c
      field_simp

end
end B22BalancedSieveError

end

section

open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux
open B22BalancedExactBlocks

/-- Compatibility check with the exact registered statement. The four arguments
are the global estimates still needed for a complete certificate. -/
theorem frozen_from_global_bounds (unmarked : ℕ → ℕ → Prop)
    (hLeft : uniformBlockBound (-2) (leftMarkedBlock unmarked))
    (hRight : uniformBlockBound (-2) (rightMarkedBlock unmarked))
    (hDouble : uniformBlockBound (-1-7/100) (doubleUnmarkedPrimeBlock unmarked))
    (hWide : VanishesEven wideValue) :
(by
  classical
  exact
    let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let B₃ := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let Λ := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let A := fun (n lo hi : ℕ) => (Finset.range (n + 1)).sigma fun m =>
      (m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a)).sigma fun a =>
        a.divisors.filter fun d => d ≤ U n
    let I := fun (n : ℕ) (h : ℤ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => E ((h : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let weight := fun (r : Σ _ : ℕ, Σ _ : ℕ, ℕ) => -μ r.2.2 * Λ (r.1 / r.2.1)
    let selected := fun (n : ℕ) (r t : Σ _ : ℕ, Σ _ : ℕ, ℕ) => (max r.2.1 t.2.1 : ℝ) ≤ Real.exp ((1 + Real.log n) ^ (3 / 50 : ℝ)) * (min r.2.1 t.2.1 : ℝ)
    let F := fun n : ℕ =>
      ∑ r ∈ A n (B₁ n) (B₂ n), ∑ t ∈ A n (B₁ n) (B₂ n),
        if selected n r t then
          (weight r : ℂ) * (weight t : ℂ) * I n ((r.1 : ℤ) + t.1 - n)
        else 0
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ)) := by
  change VanishesEven deepValue
  exact depth_from_two_marked_deletions unmarked hLeft hRight hDouble hWide

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedGrid

noncomputable section

def logCell (η : ℝ) (x : ℕ) : ℕ := ⌊Real.log (x : ℝ)/η⌋₊

def logCellEndpoint (η : ℝ) (j : ℕ) : ℕ :=
  ⌈Real.exp ((j : ℝ)*η)⌉₊ - 1

theorem logCell_spec {η : ℝ} (hη : 0 < η) {x j : ℕ} (hx : 0 < x) :
    logCell η x = j ↔ x ∈ Ioc (logCellEndpoint η j) (logCellEndpoint η (j+1)) := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hL : 0 ≤ Real.log (x : ℝ)/η := div_nonneg (Real.log_nonneg hx1) hη.le
  have hf : logCell η x = j ↔
      (j : ℝ) ≤ Real.log (x : ℝ)/η ∧ Real.log (x : ℝ)/η < (j : ℝ)+1 := by
    constructor
    · intro h
      rw [← h]
      exact ⟨Nat.floor_le hL,Nat.lt_floor_add_one _⟩
    · rintro ⟨h₁,h₂⟩
      apply le_antisymm
      · have h := (Nat.floor_le hL).trans_lt h₂
        exact Nat.lt_succ_iff.mp (by exact_mod_cast h)
      · exact Nat.le_floor h₁
  have h₁ : ((j : ℝ) ≤ Real.log (x : ℝ)/η) ↔ Real.exp ((j : ℝ)*η) ≤ (x : ℝ) := by
    rw [le_div_iff₀ hη, ← Real.exp_le_exp,Real.exp_log hxR]
  have h₂ : (Real.log (x : ℝ)/η < (j : ℝ)+1) ↔ (x : ℝ) < Real.exp ((j+1 : ℕ)*η) := by
    rw [div_lt_iff₀ hη, ← Real.exp_lt_exp,Real.exp_log hxR]
    push_cast
    rfl
  rw [hf,h₁,h₂,← Nat.ceil_le,← Nat.lt_ceil,mem_Ioc]
  unfold logCellEndpoint
  have hceil (k : ℕ) : 0 < ⌈Real.exp ((k : ℝ)*η)⌉₊ := by
    exact Nat.lt_ceil.mpr (by simpa using Real.exp_pos ((k : ℝ)*η))
  have h₁' := hceil j
  have h₂' := hceil (j+1)
  omega

theorem logCell_approx {η : ℝ} (hη : 0 < η) {x : ℕ} (hx : 0 < x) :
    (logCell η x : ℝ)*η ≤ Real.log (x : ℝ) ∧
      Real.log (x : ℝ) < ((logCell η x : ℝ)+1)*η := by
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  exact ⟨(le_div_iff₀ hη).mp (Nat.floor_le (div_nonneg (Real.log_nonneg hx1) hη.le)),
    (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one _)⟩

/-- Natural endpoints of sufficiently high logarithmic cells obey the
dyadic endpoint convention of the accepted Chowla estimate. -/
theorem logCell_dyadic_upper {η : ℝ} (_hη : 0 < η) (hsmall : Real.exp η ≤ 4/3) (j : ℕ)
    (hJ : 2 ≤ logCellEndpoint η j) :
    logCellEndpoint η (j+1) ≤ 2*logCellEndpoint η j := by
  have h₁ : 0 < ⌈Real.exp ((j : ℝ)*η)⌉₊ := Nat.lt_ceil.mpr (by simpa using Real.exp_pos ((j : ℝ)*η))
  have h₂ : 0 < ⌈Real.exp ((j+1 : ℕ)*η)⌉₊ :=
    Nat.lt_ceil.mpr (by simpa using Real.exp_pos ((j+1 : ℕ)*η))
  have hJr : (2 : ℝ) ≤ logCellEndpoint η j := by exact_mod_cast hJ
  have hlo : Real.exp ((j : ℝ)*η) ≤ (logCellEndpoint η j : ℝ)+1 := by
    unfold logCellEndpoint
    rw [Nat.cast_sub h₁,Nat.cast_one,sub_add_cancel]
    exact Nat.le_ceil _
  have hup : (logCellEndpoint η (j+1) : ℝ) < Real.exp ((j : ℝ)*η + η) := by
    unfold logCellEndpoint
    rw [Nat.cast_sub h₂,Nat.cast_one]
    have h := Nat.ceil_lt_add_one (Real.exp_nonneg ((j+1 : ℕ)*η))
    have he : ((j+1 : ℕ) : ℝ)*η = (j : ℝ)*η+η := by push_cast; ring
    rw [he] at h ⊢
    linarith
  have hb : Real.exp ((j : ℝ)*η + η) ≤ (4/3 : ℝ)*((logCellEndpoint η j : ℝ)+1) := by
    rw [Real.exp_add,mul_comm]
    exact mul_le_mul hsmall hlo (Real.exp_nonneg _) (by norm_num)
  exact_mod_cast (show (logCellEndpoint η (j+1) : ℝ) ≤ 2*(logCellEndpoint η j : ℝ) by linarith)

private theorem log_diff_le_of_pos {u v d : ℝ} (hd : 0 < d) (hu : d ≤ u) (hv : d ≤ v) :
    |Real.log u-Real.log v| ≤ |u-v|/d := by
  have hp (a b : ℝ) (ha : d ≤ a) (hab : a ≤ b) :
      Real.log b - Real.log a ≤ (b-a)/d := by
    have ha₀ := hd.trans_le ha
    have hb₀ := ha₀.trans_le hab
    calc
      _ = Real.log (b/a) := (Real.log_div hb₀.ne' ha₀.ne').symm
      _ ≤ b/a-1 := Real.log_le_sub_one_of_pos (div_pos hb₀ ha₀)
      _ = (b-a)/a := by rw [sub_div,div_self ha₀.ne']
      _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hd ha
  rcases le_total u v with huv | hvu
  · have hlog := Real.log_le_log (hd.trans_le hu) huv
    rw [abs_of_nonpos (sub_nonpos.mpr hlog),abs_of_nonpos (sub_nonpos.mpr huv),neg_sub,neg_sub]
    exact hp u v hu huv
  · have hlog := Real.log_le_log (hd.trans_le hv) hvu
    rw [abs_of_nonneg (sub_nonneg.mpr hlog),abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact hp v u hv hvu

/-- The active short product can be read from the target equation in a
logarithmic cell. Its variation is paid only by the physical distance from the
endpoint and by the variation of the q cell. -/
theorem active_log_from_cell {n u q q₀ m v x₀ δ : ℝ}
    (hu : 0 < u) (hq : 0 < q) (hδ : 0 < δ)
    (heq : u*q + m*v = n) (hx : δ ≤ n-m*v) (hx₀ : δ ≤ n-x₀) :
    |Real.log u - (Real.log (n-x₀)-Real.log q₀)| ≤
      |m*v-x₀|/δ + |Real.log q-Real.log q₀| := by
  have hprod : n-m*v = u*q := by linarith
  have hlog : Real.log u = Real.log (n-m*v)-Real.log q := by
    rw [hprod,Real.log_mul hu.ne' hq.ne',add_sub_cancel_right]
  rw [hlog,show Real.log (n-m*v)-Real.log q-(Real.log (n-x₀)-Real.log q₀) =
    (Real.log (n-m*v)-Real.log (n-x₀))-(Real.log q-Real.log q₀) by ring]
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  have hg := log_diff_le_of_pos hδ hx hx₀
  rwa [show n-m*v-(n-x₀)=-(m*v-x₀) by ring,abs_neg] at hg

/-- If freezing a value at a cell representative changes a sharp comparison,
the original value is in the corresponding endpoint strip. -/
theorem comparison_change_within_strip {x y D ε : ℝ} (h : |x-y| ≤ ε)
    (hchange : ¬(x ≤ D ↔ y ≤ D)) :
    |x-D| ≤ ε := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp h
  refine abs_le.mpr ⟨?_,?_⟩
  · by_contra! hc
    apply hchange
    exact iff_of_true (by linarith) (by linarith)
  · by_contra! hc
    apply hchange
    exact iff_of_false (by linarith) (by linarith)

end
end B22BalancedMarkedGrid

end

section

open Finset Filter
open scoped Classical Topology

namespace B22BalancedShortWindowScales

noncomputable section

open B22BalancedMarkedGrid B22BalancedRoughMoment B22BalancedExactBlocks
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

theorem logIndex_two_bounds {a i : ℕ} (ha : 0 < a) (hi : logIndex a=i) :
    (2 : ℕ)^i ≤ a ∧ a ≤ (2 : ℕ)^(i+1) := by
  have ha₀ : (0 : ℝ) < a := by exact_mod_cast ha
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hh := logCell_approx h₂ ha
  change (logIndex a : ℝ)*Real.log 2 ≤ Real.log (a : ℝ) ∧
    Real.log (a : ℝ) < ((logIndex a : ℝ)+1)*Real.log 2 at hh
  rw [hi] at hh
  obtain ⟨hh₀,hh₁⟩ := hh
  have he (j : ℕ) : Real.exp ((j : ℝ)*Real.log 2) = (2 : ℝ)^j := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  have h₀ := Real.exp_le_exp.mpr hh₀
  rw [he i,Real.exp_log ha₀] at h₀
  have hh' : Real.log (a : ℝ) ≤ ((i+1 : ℕ) : ℝ)*Real.log 2 := by
    push_cast
    exact hh₁.le
  have h₁ := Real.exp_le_exp.mpr hh'
  rw [he (i+1),Real.exp_log ha₀] at h₁
  exact ⟨by exact_mod_cast h₀,by exact_mod_cast h₁⟩

theorem unmarked_short_box_range (unmarked : ℕ → ℕ → Prop) (n i : ℕ)
    (h : (unmarkedShorts unmarked n i).Nonempty) :
    let A := (2 : ℕ)^i
    (n : ℝ)^(1/4 : ℝ) ≤ 2*(A : ℝ) ∧ (A : ℝ) ≤ (n : ℝ)^(1/3 : ℝ) ∧
      ∀ a ∈ unmarkedShorts unmarked n i, A ≤ a ∧ a ≤ 2*A := by
  intro A
  have hb (a : ℕ) (ha : a ∈ unmarkedShorts unmarked n i) : A ≤ a ∧ a ≤ 2*A := by
    obtain ⟨haI,hi,_⟩ := mem_filter.mp ha
    have h' := logIndex_two_bounds ((Nat.zero_le _).trans_lt (mem_Ioc.mp haI).1) hi
    rw [pow_succ,mul_comm] at h'
    exact h'
  obtain ⟨a,ha⟩ := h
  obtain ⟨haI,_,_⟩ := mem_filter.mp ha
  have hLow : (n : ℝ)^(1/4 : ℝ) ≤ a :=
    (Nat.lt_floor_add_one _).le.trans (by
      exact_mod_cast Nat.succ_le_of_lt (mem_Ioc.mp haI).1)
  have hHi : (a : ℝ) ≤ (n : ℝ)^(1/3 : ℝ) :=
    (show (a : ℝ) ≤ shortUpper n by exact_mod_cast (mem_Ioc.mp haI).2).trans (Nat.floor_le (by positivity))
  exact ⟨hLow.trans (by exact_mod_cast (hb a ha).2),
    (show (A : ℝ) ≤ a by exact_mod_cast (hb a ha).1).trans hHi,hb⟩

set_option maxHeartbeats 1600000 in
/-- The two natural quotients in the actual short windows satisfy the
uniform analytic ranges, including both rounded cutoff endpoints. -/
theorem short_prefix_scales_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ A g f d : ℕ, 0 < g → 0 < f → 0 < d → d ∣ g*f →
      (n : ℝ)^(1/4 : ℝ) ≤ 2*(A : ℝ) → (A : ℝ) ≤ (n : ℝ)^(1/3 : ℝ) →
      (g : ℝ) ≤ (n : ℝ)^(1/100 : ℝ) → (f : ℝ) ≤ (n : ℝ)^(1/100 : ℝ) →
      Real.exp (11*Real.log (n : ℝ)/50) ≤ ((2*A/(g*f) : ℕ) : ℝ) ∧
      Real.log ((2*A/(g*f) : ℕ) : ℝ) ≤ Real.log (n : ℝ) ∧
      Real.exp (Real.log (n : ℝ)/25) ≤ ((cutoff n/d : ℕ) : ℝ) ∧
      ((cutoff n/d : ℕ) : ℝ) ≤ Real.exp (Real.log (n : ℝ)/16) := by
  have hLarge := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/400)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4 : ℝ))
  filter_upwards [hLarge,eventually_ge_atTop (1 : ℕ)] with n hLarge hn A g f d hg hf hd hdiv hA₀ hA₁ hG hF
  let x : ℝ := n
  let L := Real.log x
  have hx : 1 ≤ x := by
    dsimp only [x]
    exact_mod_cast hn
  have hx₀ := zero_lt_one.trans_le hx
  change 4 ≤ x^(1/400 : ℝ) at hLarge
  have hLarge' (b : ℝ) (hb : 1/400 ≤ b) : (4 : ℝ) ≤ x^b :=
    hLarge.trans (Real.rpow_le_rpow_of_exponent_le hx hb)
  have hprod : ((g*f : ℕ) : ℝ) ≤ x^(1/50 : ℝ) := by
    rw [Nat.cast_mul,show (1/50 : ℝ) = 1/100+1/100 by norm_num,Real.rpow_add hx₀]
    exact mul_le_mul hG hF (Nat.cast_nonneg _) (by positivity)
  have hprodp : (0 : ℝ) < (g*f : ℕ) := by exact_mod_cast Nat.mul_pos hg hf
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdle : (d : ℝ) ≤ x^(1/50 : ℝ) :=
    (show (d : ℝ) ≤ (g*f : ℕ) by exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hg hf) hdiv).trans hprod
  have hXrat : x^(23/100 : ℝ) ≤ (2*(A : ℝ))/((g*f : ℕ) : ℝ) := by
    apply (le_div_iff₀ hprodp).mpr
    have h := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ x^(23/100 : ℝ))
    rw [← Real.rpow_add hx₀,show (23/100 : ℝ)+1/50=1/4 by norm_num] at h
    exact h.trans hA₀
  have hXratio := real_div_rounding (2*A) (g*f) (Nat.mul_pos hg hf)
  have hXlo : x^(11/50 : ℝ) ≤ ((2*A/(g*f) : ℕ) : ℝ) := by
    have h1 : 1 ≤ x^(11/50 : ℝ) := Real.one_le_rpow hx (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left (hLarge' (1/100) (by norm_num))
      (show 0 ≤ x^(11/50 : ℝ) by positivity)
    rw [← Real.rpow_add hx₀,show (11/50 : ℝ)+1/100=23/100 by norm_num] at h2
    have h3 := (abs_le.mp hXratio.2).1
    simp only [Nat.cast_mul,Nat.cast_ofNat] at h3 hXrat
    linarith only [h3,hXrat,h1,h2]
  have hXhi : ((2*A/(g*f) : ℕ) : ℝ) ≤ x := by
    have hgf1 : (1 : ℝ) ≤ (g*f : ℕ) := by exact_mod_cast Nat.mul_pos hg hf
    have h1 := (div_le_iff₀ hprodp).mpr (le_mul_of_one_le_right (by positivity : 0 ≤ 2*(A : ℝ)) hgf1)
    have h2 := mul_le_mul_of_nonneg_left (hLarge' (2/3) (by norm_num)) (show 0 ≤ x^(1/3 : ℝ) by positivity)
    rw [← Real.rpow_add hx₀,show (1/3 : ℝ)+2/3=1 by norm_num,Real.rpow_one] at h2
    exact (hXratio.1.trans (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using h1)).trans (by linarith)
  have hU : (1/2)*x^(1/16 : ℝ) ≤ cutoff n := by
    have h := Nat.lt_floor_add_one (x^(1/16 : ℝ))
    change x^(1/16 : ℝ) < (cutoff n : ℝ)+1 at h
    linarith [hLarge' (1/16) (by norm_num)]
  have hDrat : x^(17/400 : ℝ)/2 ≤ (cutoff n : ℝ)/(d : ℝ) := by
    apply (le_div_iff₀ hd').mpr
    have hh := mul_le_mul_of_nonneg_left hdle (show 0 ≤ x^(17/400 : ℝ)/2 by positivity)
    refine hh.trans ?_
    rw [div_mul_eq_mul_div,← Real.rpow_add hx₀,show (17/400 : ℝ)+1/50=1/16 by norm_num]
    linarith only [hU]
  have hDr := real_div_rounding (cutoff n) d hd
  have hDlo : x^(1/25 : ℝ) ≤ ((cutoff n/d : ℕ) : ℝ) := by
    have h1 : 1 ≤ x^(1/25 : ℝ) := Real.one_le_rpow hx (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left hLarge (show 0 ≤ x^(1/25 : ℝ) by positivity)
    rw [← Real.rpow_add hx₀,show (1/25 : ℝ)+1/400=17/400 by norm_num] at h2
    linarith [(abs_le.mp hDr.2).1]
  have hDhi : ((cutoff n/d : ℕ) : ℝ) ≤ x^(1/16 : ℝ) :=
    (show ((cutoff n/d : ℕ) : ℝ) ≤ cutoff n by exact_mod_cast Nat.div_le_self (cutoff n) d).trans
      (Nat.floor_le (by positivity))
  change Real.exp (11*L/50) ≤ _ ∧ _ ≤ L ∧ Real.exp (L/25) ≤ _ ∧ _ ≤ Real.exp (L/16)
  rw [show 11*L/50=L*(11/50) by ring,show L/25=L*(1/25) by ring,show L/16=L*(1/16) by ring]
  refine ⟨by rwa [← Real.rpow_def_of_pos hx₀],
    Real.log_le_log ((Real.rpow_pos_of_pos hx₀ _).trans_le hXlo) hXhi,
    by rwa [← Real.rpow_def_of_pos hx₀],by rwa [← Real.rpow_def_of_pos hx₀]⟩

end
end B22BalancedShortWindowScales

end
