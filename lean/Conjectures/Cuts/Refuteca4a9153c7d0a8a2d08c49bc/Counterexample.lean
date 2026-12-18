import Conjectures.Cuts.Refuteca4a9153c7d0a8a2d08c49bc.Sieve

/-! A finite bound for the alternating harmonic sum of the character modulo four. -/

namespace A069004ExplicitRow

open Finset

/-- The odd terms alternate. At every new positive term past the first, the
preceding negative term has at least as much weight. -/
theorem chiFour_weighted_sum_le (w : ℕ → ℝ) (hw : ∀ m, 0 ≤ w m)
    (hanti : AntitoneOn w (Set.Ici 1)) (n : ℕ) :
    (∑ m ∈ range (n + 1), (ZMod.χ₄ m : ℝ) * w m) ≤ w 1 := by
  let S (r : ℕ) := ∑ m ∈ range (r + 1), (ZMod.χ₄ m : ℝ) * w m
  change S n ≤ w 1
  have step (r : ℕ) : S (r + 1) = S r + (ZMod.χ₄ (r+1 : ℕ) : ℝ) * w (r+1) :=
    sum_range_succ _ _
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simpa [S, ZMod.χ₄_nat_eq_if_mod_four] using hw 1
    | 1 => norm_num [S, sum_range_succ, ZMod.χ₄_nat_eq_if_mod_four]
    | 2 => norm_num [S, sum_range_succ, ZMod.χ₄_nat_eq_if_mod_four]
    | k + 3 =>
      by_cases hp : (k+3) % 4 = 1
      · have hc₁ : ZMod.χ₄ (k+1 : ℕ) = -1 := ZMod.χ₄_nat_three_mod_four (by omega)
        have hc₂ : ZMod.χ₄ (k+2 : ℕ) = 0 := by
          rw [ZMod.χ₄_nat_eq_if_mod_four, ite_eq_left (by omega)]
        have hc₃ := ZMod.χ₄_nat_one_mod_four hp
        have hk := ih k (by omega)
        have hwk := hanti (show 1 ≤ k+1 by omega) (show 1 ≤ k+3 by omega)
          (show k+1 ≤ k+3 by omega)
        rw [step (k+2), step (k+1), step k, hc₁, hc₂, hc₃]
        push_cast
        linarith
      · have hc : (ZMod.χ₄ (k+3 : ℕ) : ℝ) ≤ 0 := by
          rw [ZMod.χ₄_nat_eq_if_mod_four, ite_eq_right hp]
          split <;> norm_num
        rw [step (k+2)]
        exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hc (hw _))).trans (ih (k+2) (by omega))

/-- The finite sum includes the zero term at zero and extends through n. -/
theorem chiFour_harmonic_range_le_one (n : ℕ) :
    (∑ m ∈ range (n+1), (ZMod.χ₄ m : ℝ) / m) ≤ 1 := by
  have hanti : AntitoneOn (fun m : ℕ => (m : ℝ)⁻¹) (Set.Ici 1) := by
    intro a ha b _ hab
    exact inv_anti₀ (by exact_mod_cast (show 0 < a by exact ha)) (by exact_mod_cast hab)
  simpa [div_eq_mul_inv] using chiFour_weighted_sum_le (fun m : ℕ => (m : ℝ)⁻¹)
    (by intro m; positivity) hanti n

/-- Partial sums over the positive integers, including the empty sum for n=0. -/
theorem chiFour_harmonic_le_one (n : ℕ) :
    (∑ m ∈ Icc 1 n, (ZMod.χ₄ m : ℝ) / m) ≤ 1 := by
  have hsets : Icc 1 n = Ico 1 (n+1) := by ext k; simp
  rw [hsets, sum_Ico_eq_sub _ (by omega : 1 ≤ n+1)]
  simpa using chiFour_harmonic_range_le_one n

end A069004ExplicitRow

/-! Finite divisor convolution for the character modulo four. -/

namespace A069004Cutoff

open Finset ArithmeticFunction

def character : ArithmeticFunction ℤ where
  toFun n := ZMod.χ₄ n
  map_zero' := rfl

def oddIndicator : ArithmeticFunction ℤ where
  toFun n := (ZMod.χ₄ n) ^ 2
  map_zero' := by decide

def primeWeight (p : ℕ) : ℤ := if p % 4 = 3 then 2 else 0

def inertWeight : ArithmeticFunction ℤ := prodPrimeFactors primeWeight

theorem char_mult : character.IsMultiplicative := by
  constructor
  · rfl
  · intro a b _
    change ZMod.χ₄ ((a*b : ℕ) : ZMod 4) = _
    simp only [Nat.cast_mul, map_mul]
    rfl

theorem odd_mult : oddIndicator.IsMultiplicative := by
  constructor
  · rfl
  · intro a b _
    change (ZMod.χ₄ ((a*b : ℕ) : ZMod 4))^2 = (ZMod.χ₄ a)^2 * (ZMod.χ₄ b)^2
    rw [Nat.cast_mul, map_mul, mul_pow]

private theorem weight_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    inertWeight (p^k) = primeWeight p := by
  rw [inertWeight, prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),
    Nat.primeFactors_prime_pow hk hp, Finset.prod_singleton]

private theorem scalar_sum (x : ℤ) (k : ℕ) :
    (∑ j ∈ range k, x^j * (1-x)) + x^k = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, pow_succ]; linarith

private theorem char_prime_pow (p j : ℕ) : character (p^j) = (ZMod.χ₄ p)^j := by
  change ZMod.χ₄ ((p^j : ℕ) : ZMod 4) = _
  rw [Nat.cast_pow, map_pow]

theorem inert_convolution : character * inertWeight = oddIndicator := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ (char_mult.mul (IsMultiplicative.prodPrimeFactors _))
    _ odd_mult).mpr
  intro p k hp
  change (character * inertWeight) (p^k) = oddIndicator (p^k)
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => character a * inertWeight b),
    Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ]
  have hlast : character (p ^ k) * inertWeight (p ^ k / p ^ k) = (ZMod.χ₄ p) ^ k := by
    rw [Nat.div_self (pow_pos hp.pos _), (show inertWeight 1 = 1 from (IsMultiplicative.prodPrimeFactors primeWeight).1),
        mul_one, char_prime_pow]
  have hterm : ∀ j ∈ range k, character (p ^ j) * inertWeight (p ^ k / p ^ j) =
      (ZMod.χ₄ p)^j * primeWeight p := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [Nat.pow_div hj'.le hp.pos, weight_prime_pow hp (by omega), char_prime_pow]
  rw [hlast, Finset.sum_congr rfl hterm]
  change _ = (ZMod.χ₄ ((p^k : ℕ) : ZMod 4)) ^ 2
  rw [Nat.cast_pow, map_pow]
  by_cases h2 : p = 2
  · subst p
    have h : ZMod.χ₄ (2 : ZMod 4) = 0 := rfl
    cases k <;> simp [primeWeight, h]
  · have hodd := hp.eq_two_or_odd.resolve_left h2
    have hc : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hc with h1 | h3
    · have hχ := ZMod.χ₄_nat_one_mod_four h1
      have hne : p % 4 ≠ 3 := by omega
      simp [hχ, primeWeight, hne]
    · have hχ := ZMod.χ₄_nat_three_mod_four h3
      have hscalar := scalar_sum (-1) k
      norm_num at hscalar
      simp only [hχ, primeWeight, h3, ite_true]
      rw [hscalar, ← pow_mul, Nat.mul_comm, pow_mul]
      norm_num


end A069004Cutoff

/-! Finite lower bounds for the odd harmonic sum used in the explicit A069004 row. -/
namespace A069004Cutoff

open Finset

/-- Sum of the first m reciprocals of positive odd integers. -/
def oddHarmonic (m : ℕ) : ℚ :=
  ∑ j ∈ range m, 1 / (2 * (j : ℚ) + 1)

/-- Doubling the number of odd denominators adds at least one quarter. -/
theorem oddHarmonic_double (m : ℕ) (hm : 0 < m) :
    oddHarmonic m + 1 / 4 ≤ oddHarmonic (2 * m) := by
  rw [two_mul, oddHarmonic, oddHarmonic, Finset.sum_range_add]
  apply add_le_add_right
  have hm' : 0 < (m : ℚ) := by exact_mod_cast hm
  calc
    (1 : ℚ) / 4 = ∑ _j ∈ range m, 1 / (4 * (m : ℚ)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
      field_simp
    _ ≤ ∑ j ∈ range m, 1 / (2 * ((m + j : ℕ) : ℚ) + 1) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' : (j : ℚ) + 1 ≤ m := by exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      linarith

/-- The odd positive integers below 2^(k+1) are 2j+1, 0 ≤ j < 2^k. -/
theorem oddHarmonic_two_pow (k : ℕ) :
    1 + (k : ℚ) / 4 ≤ oddHarmonic (2 ^ k) := by
  induction k with
  | zero => norm_num [oddHarmonic]
  | succ k ih =>
      have h := oddHarmonic_double (2 ^ k) (by positivity)
      rw [pow_succ, mul_comm]
      push_cast
      linarith

theorem explicit_odd_harmonic :
    (10000 : ℚ) ^ 2 < oddHarmonic (2 ^ 400000000) := by
  calc
    (10000 : ℚ) ^ 2 < 1 + (400000000 : ℚ) / 4 := by norm_num
    _ ≤ _ := oddHarmonic_two_pow 400000000


end A069004Cutoff

namespace A069004Cutoff

open Finset

/-- The positive-index harmonic sum of the odd indicator is the usual odd harmonic sum. -/
theorem odd_indicator_harmonic (m : ℕ) :
    ∑ n ∈ Icc 1 (2*m), (oddIndicator n : ℚ) / (n : ℚ) = oddHarmonic m := by
  induction m with
  | zero => simp [oddHarmonic]
  | succ m ih =>
    have h1 : oddIndicator (2*m+1) = 1 := by
      change ZMod.χ₄ ((2*m+1 : ℕ) : ZMod 4)^2 = _
      rw [ZMod.χ₄_nat_eq_if_mod_four]
      have h : (2*m+1) % 2 ≠ 0 := by omega
      by_cases ht : (2*m+1) % 4 = 1 <;> simp [h, ht]
    have h2 : oddIndicator (2*m+1+1) = 0 := by
      change ZMod.χ₄ ((2*m+1+1 : ℕ) : ZMod 4)^2 = _
      rw [ZMod.χ₄_nat_eq_if_mod_four]
      have h : (2*m+1+1) % 2 = 0 := by omega
      simp [h]
    rw [show 2*(m+1) = 2*m+1+1 by omega, Finset.sum_Icc_succ_top (a := 1) (b := 2*m+1) (by omega),
        Finset.sum_Icc_succ_top (a := 1) (b := 2*m) (by omega), ih, h1, h2, oddHarmonic, oddHarmonic, sum_range_succ]
    push_cast <;> ring

/-- Same finite identity after transport to the reals. -/
theorem odd_indicator_harmonic_real (m : ℕ) :
    ∑ n ∈ Icc 1 (2*m), (oddIndicator n : ℝ) / (n : ℝ) = (oddHarmonic m : ℝ) := by
  exact_mod_cast odd_indicator_harmonic m

end A069004Cutoff

namespace A069004Cutoff
open Finset

/-- Regroup a finite divisor sum by the divisor and its complementary factor. -/
theorem finite_divisor_regroup {M : Type*} [AddCommMonoid M]
    (Y : ℕ) (f : ℕ → ℕ → M) :
    ∑ n ∈ Icc 1 Y, ∑ d ∈ n.divisors, f d (n / d) =
      ∑ d ∈ Icc 1 Y, ∑ m ∈ Icc 1 (Y / d), f d m := by
  classical
  have hdiv (n : ℕ) (hn : n ∈ Icc 1 Y) :
      n.divisors = (Icc 1 Y).filter (· ∣ n) := by
    have h := mem_Icc.mp hn
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hd, hn'⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd h.1, (Nat.le_of_dvd h.1 hd).trans h.2⟩, hd⟩
    · rintro ⟨_, hd⟩
      exact ⟨hd, Nat.ne_of_gt h.1⟩
  calc
    _ = ∑ n ∈ Icc 1 Y, ∑ d ∈ Icc 1 Y, if d ∣ n then f d (n / d) else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [hdiv n hn, sum_filter]
    _ = ∑ d ∈ Icc 1 Y, ∑ n ∈ (Icc 1 Y).filter (d ∣ ·), f d (n / d) := by
      rw [sum_comm]
      simp only [sum_filter]
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      have hd' := (mem_Icc.mp hd).1
      symm
      apply sum_bij' (fun m _ ↦ m*d) (fun n _ ↦ n/d)
      · intro m hm
        have hm' := mem_Icc.mp hm
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hm'.1 hd',
          (Nat.le_div_iff_mul_le hd').mp hm'.2⟩, dvd_mul_left _ _⟩
      · intro n hn
        obtain ⟨hn, hn'⟩ := mem_filter.mp hn
        obtain ⟨h1, h2⟩ := mem_Icc.mp hn
        exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd').mpr (by simpa using Nat.le_of_dvd h1 hn'),
          Nat.div_le_div_right h2⟩
      · intro m _
        exact Nat.mul_div_cancel m hd'
      · intro n hn
        exact Nat.div_mul_cancel (mem_filter.mp hn).2
      · intro m _
        rw [Nat.mul_div_cancel m hd']

/-- Harmonic weights turn the finite divisor convolution into initial character sums. -/
theorem weighted_divisor_regroup {K : Type*} [Field K] [CharZero K]
    (Y : ℕ) (b χ : ℕ → K) :
    ∑ n ∈ Icc 1 Y, (∑ d ∈ n.divisors, b d * χ (n / d)) / (n : K) =
      ∑ d ∈ Icc 1 Y, (b d / (d : K)) * ∑ m ∈ Icc 1 (Y / d), χ m / (m : K) := by
  simp_rw [Finset.sum_div, Finset.mul_sum]
  rw [← finite_divisor_regroup Y (fun d m ↦ b d / (d : K) * (χ m / (m : K)))]
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro d hd
  have hz : ((n / d : ℕ) : K) * (d : K) = (n : K) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1
  rw [div_mul_div_comm, mul_comm (d : K), hz]

/-- A uniform upper bound for initial character sums bounds the full convolution. -/
theorem weighted_divisor_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (Y : ℕ) (b χ : ℕ → K) (C : K) (hb : ∀ d ∈ Icc 1 Y, 0 ≤ b d)
    (hχ : ∀ Z ≤ Y, ∑ m ∈ Icc 1 Z, χ m / (m : K) ≤ C) :
    ∑ n ∈ Icc 1 Y, (∑ d ∈ n.divisors, b d * χ (n / d)) / (n : K) ≤
      (∑ d ∈ Icc 1 Y, b d / (d : K)) * C := by
  rw [weighted_divisor_regroup, Finset.sum_mul]
  apply sum_le_sum
  intro d hd
  exact mul_le_mul_of_nonneg_left (hχ _ (Nat.div_le_self _ _))
    (div_nonneg (hb d hd) (Nat.cast_nonneg d))

end A069004Cutoff

/-! Bound the odd reciprocal sum by the positive inert weights. -/

namespace A069004Cutoff

open Finset ArithmeticFunction

theorem weight_nonnegative (n : ℕ) : 0 ≤ inertWeight n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [inertWeight, prodPrimeFactors_apply hn]
    refine Finset.prod_nonneg fun _ _ => ?_
    unfold primeWeight
    split <;> norm_num

theorem odd_real_divisor (n : ℕ) :
    (oddIndicator n : ℝ) = ∑ d ∈ n.divisors, (inertWeight d : ℝ) * (character (n/d) : ℝ) := by
  have h : oddIndicator n = ∑ d ∈ n.divisors, inertWeight d * character (n/d) := by
    rw [← inert_convolution, mul_comm character inertWeight, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun d m => inertWeight d * character m)]
  exact_mod_cast h

theorem odd_harmonic_le_inert (Y : ℕ) :
    ∑ n ∈ Icc 1 Y, (oddIndicator n : ℝ)/n ≤
      ∑ d ∈ Icc 1 Y, (inertWeight d : ℝ)/d := by
  have h := weighted_divisor_le Y (fun d => (inertWeight d : ℝ)) (fun m => (character m : ℝ))
    1 (fun d _ => by exact_mod_cast weight_nonnegative d)
    (fun Z _ => A069004ExplicitRow.chiFour_harmonic_le_one Z)
  simpa only [← odd_real_divisor, mul_one] using h


end A069004Cutoff

namespace A069004Cutoff
open Finset ArithmeticFunction

private def weightLocal (p : ℕ) : ℤ := if p % 4 = 3 then 2 else 0
private def weightGlobal := prodPrimeFactors weightLocal
private noncomputable def weightedRecip (n : ℕ) : ℝ := (weightGlobal n : ℝ) / n

private theorem reciprocal_one : weightedRecip 1 = 1 := by
  have h : weightGlobal 1 = 1 := (IsMultiplicative.prodPrimeFactors weightLocal).1
  simp [weightedRecip, h]

private theorem reciprocal_mul {m n : ℕ} (h : m.Coprime n) :
    weightedRecip (m*n) = weightedRecip m * weightedRecip n := by
  have hm : weightGlobal (m*n) = weightGlobal m * weightGlobal n :=
    (IsMultiplicative.prodPrimeFactors weightLocal).2 h
  simp [weightedRecip, hm, div_mul_div_comm]

private theorem reciprocal_nonneg (m : ℕ) : 0 ≤ weightedRecip m := by
  have h : 0 ≤ weightGlobal m := by
    by_cases hm : m = 0
    · simp [hm]
    · rw [weightGlobal, prodPrimeFactors_apply hm]
      exact prod_nonneg fun i _ => by unfold weightLocal; split <;> norm_num
  exact div_nonneg (by exact_mod_cast h) (Nat.cast_nonneg _)

private theorem reciprocal_prime_succ {p : ℕ} (hp : p.Prime) (j : ℕ) :
    weightedRecip (p^(j+1)) = (weightLocal p : ℝ) * (p : ℝ)⁻¹ * (p : ℝ)⁻¹ ^ j := by
  rw [weightedRecip, weightGlobal, prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),
    Nat.primeFactors_prime_pow (by omega) hp, Finset.prod_singleton]
  rw [Nat.cast_pow, div_eq_mul_inv, ← inv_pow, pow_succ]
  ring

private theorem prime_series {p : ℕ} (hp : p.Prime) :
    HasSum (fun j : ℕ => weightedRecip (p^j))
      (1 + (weightLocal p : ℝ)/((p : ℝ)-1)) := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpos : 0 < (p : ℝ) := by positivity
  have hx : (p : ℝ)⁻¹ < 1 := (inv_lt_one₀ hpos).mpr hp1
  have hg := (hasSum_geometric_of_lt_one (inv_nonneg.mpr hpos.le) hx).mul_left
    ((weightLocal p : ℝ)*(p : ℝ)⁻¹)
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, pow_zero, reciprocal_one, add_sub_cancel_left]
  simp_rw [reciprocal_prime_succ hp]
  have alg : (weightLocal p : ℝ) / ((p:ℝ)-1) =
      ((weightLocal p : ℝ)*(p:ℝ)⁻¹) * (1 - (p:ℝ)⁻¹)⁻¹ := by
    have hp0 : (p:ℝ) ≠ 0 := ne_of_gt hpos
    have hp' : (p:ℝ)-1 ≠ 0 := sub_ne_zero.mpr hp1.ne'
    have hx' : 1 - (p:ℝ)⁻¹ ≠ 0 := sub_ne_zero.mpr hx.ne'
    field_simp [hp0, hp', hx'] <;> ring
  rw [alg]
  exact hg

theorem finite_inert_harmonic_euler (Y : ℕ) :
    (∑ n ∈ Icc 1 Y, (((prodPrimeFactors (fun p : ℕ =>
       if p % 4 = 3 then (2 : ℤ) else 0)) n : ℤ) : ℝ)/n) ≤
    ∏ p ∈ (range (Y+1)).filter (fun p => p.Prime ∧ p % 4 = 3),
      (((p : ℝ)+1)/((p : ℝ)-1)) := by
  let s := range (Y+1)
  have hs : ∀ n ∈ Icc 1 Y, n ∈ Nat.factoredNumbers s := by
    intro n hn
    obtain ⟨hn1, hnY⟩ := mem_Icc.mp hn
    apply Nat.mem_factoredNumbers_iff_forall_le.mpr
    refine ⟨by omega, ?_⟩
    intro p hpn _ _
    exact mem_range.mpr (by omega)
  have H := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    reciprocal_one (fun h => reciprocal_mul h) (fun {p} hp => ?_) s).2
  case refine_1 =>
    simpa only [Real.norm_eq_abs, abs_of_nonneg (reciprocal_nonneg _)] using (prime_series hp).summable
  have hsum := sum_le_hasSum ((Icc 1 Y).subtype (· ∈ Nat.factoredNumbers s))
    (fun n _ => reciprocal_nonneg n.val) H
  rw [sum_subtype_of_mem weightedRecip hs] at hsum
  change (∑ n ∈ Icc 1 Y, weightedRecip n) ≤ _
  refine hsum.trans_eq ?_
  rw [← Finset.filter_filter]
  rw [Finset.prod_filter (fun p : ℕ => p % 4 = 3)]
  apply Finset.prod_congr rfl
  intro p hp
  have hpp := (Finset.mem_filter.mp hp).2
  rw [(prime_series hpp).tsum_eq]
  by_cases hi : p % 4=3
  · have hp1 : 1 < (p : ℝ) := by exact_mod_cast hpp.one_lt
    simp [weightLocal, hi]
    field_simp [sub_ne_zero.mpr hp1.ne'] <;> ring
  · simp [weightLocal, hi]

end A069004Cutoff

/-! Product comparisons for the inert primes in an explicit cutoff. -/

namespace A069004Cutoff

open Finset

def inertPrimesTo (Y : ℕ) : Finset ℕ :=
  (range (Y+1)).filter fun p => p.Prime ∧ p % 4 = 3

theorem inertPrimesTo_spec {p Y : ℕ} (h : p ∈ inertPrimesTo Y) :
    p.Prime ∧ p % 4 = 3 := (mem_filter.mp h).2

theorem inertPrimesTo_three {p Y : ℕ} (h : p ∈ inertPrimesTo Y) : 3 ≤ p := by
  have hp := (inertPrimesTo_spec h).2
  omega

theorem inert_comparison (Y : ℕ) :
    ∏ p ∈ inertPrimesTo Y, (((p : ℝ)+1)/((p : ℝ)-1)) ≤
      (∏ p ∈ inertPrimesTo Y, (p : ℝ)/((p : ℝ)-1)) ^ 2 := by
  rw [← Finset.prod_pow]
  apply Finset.prod_le_prod₀
  · intro p hp
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast inertPrimesTo_three hp
    exact div_nonneg (by linarith) (by linarith)
  · intro p hp
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast inertPrimesTo_three hp
    rw [div_pow]
    apply (div_le_div_iff₀ (by linarith) (sq_pos_of_pos (show (0 : ℝ) < (p : ℝ)-1 by linarith))).mpr
    nlinarith

theorem sieve_product_bound {Y : ℕ}
    (h : (10000 : ℝ)^2 < (∏ p ∈ inertPrimesTo Y, (p : ℝ)/((p : ℝ)-1))^2) :
    (200000 ≤ ∏ p ∈ inertPrimesTo Y, p) ∧
      (10000 : ℝ) < ∏ p ∈ inertPrimesTo Y, (p : ℝ)/((p : ℝ)-1) := by
  have hP : 0 ≤ ∏ p ∈ inertPrimesTo Y, (p : ℝ)/((p : ℝ)-1) := by
    refine prod_nonneg fun p hp => ?_
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast inertPrimesTo_three hp
    exact div_nonneg (Nat.cast_nonneg p) (by linarith)
  have hM : (∏ p ∈ inertPrimesTo Y, (p : ℝ)/((p : ℝ)-1))^2 ≤
      ((∏ p ∈ inertPrimesTo Y, p : ℕ) : ℝ) := by
    rw [← Finset.prod_pow, Nat.cast_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun p hp => ?_
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast inertPrimesTo_three hp
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos (show (0 : ℝ) < (p : ℝ)-1 by linarith))]
    nlinarith [mul_nonneg (show 0 ≤ (p : ℝ) by positivity)
      (show 0 ≤ ((p : ℝ)-1)^2 - p by nlinarith [sq_nonneg ((p : ℝ)-3)])]
  constructor
  · have hh : (200000 : ℝ) ≤ ((∏ p ∈ inertPrimesTo Y, p : ℕ) : ℝ) := by linarith
    exact_mod_cast hh
  · nlinarith


end A069004Cutoff

/-! An explicit family of A069004 counterexamples. The final sieve implication is
extracted from PastaPastaPasta's upstream proof, commit
bcea01aab3f3a3f6ba41afd1207183477f35bade. -/

namespace A069004Cutoff

open Finset

def witnessAt (Y : ℕ) : ℕ := (∏ p ∈ inertPrimesTo Y, p)^10

private theorem odd_sum_cast (m : ℕ) (h : (10000 : ℚ)^2 < oddHarmonic m) :
    (10000 : ℝ)^2 < ∑ n ∈ Icc 1 (2*m), (oddIndicator n : ℝ)/n := by
  rw [odd_indicator_harmonic_real]
  exact_mod_cast h

/-- A finite Euler-product lower bound for every cutoff, including small cutoffs. -/
theorem harmonic_product_bound (Y : ℕ) :
    ∑ n ∈ Icc 1 Y, (oddIndicator n : ℝ)/n ≤
      (∏ p ∈ inertPrimesTo Y, (p : ℝ)/((p : ℝ)-1)) ^ 2 := by
  calc
    _ ≤ ∑ n ∈ Icc 1 Y, (inertWeight n : ℝ)/n := odd_harmonic_le_inert Y
    _ ≤ ∏ p ∈ inertPrimesTo Y, (((p : ℝ)+1)/((p : ℝ)-1)) :=
      finite_inert_harmonic_euler Y
    _ ≤ _ := inert_comparison Y

theorem exists_explicit_row :
    ∃ n : ℕ, 1 < n ∧ 5 * OeisA69004.a n < Nat.primeCounting n := by
  have hlarge : ∃ m : ℕ, (10000 : ℚ)^2 < oddHarmonic m :=
    ⟨_, explicit_odd_harmonic⟩
  obtain ⟨m, hm⟩ := hlarge
  let Y := 2 * m
  obtain ⟨hM, hP⟩ := sieve_product_bound
    ((odd_sum_cast m hm).trans_le (harmonic_product_bound Y))
  refine ⟨witnessAt Y, ?_, ?_⟩
  · change 1 < (∏ p ∈ inertPrimesTo Y, p)^10
    exact one_lt_pow₀ (by omega) (by decide)
  · exact OeisA69004Disproof.finite_inert_sieve_counterexample (inertPrimesTo Y)
      (fun p hp => inertPrimesTo_spec hp) hM hP

end A069004Cutoff
