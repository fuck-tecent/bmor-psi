import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset ArithmeticFunction

namespace GoldbachConvolution

private theorem convolution (k n : ℕ) :
    (Λ ^ (k + 1)) n = ∑ d ∈ n.divisors, Λ d * (Λ ^ k) (n / d) := by
  rw [pow_succ', ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun i j => Λ i * (Λ ^ k) j)]

private theorem step (k n : ℕ) :
    (Λ ^ (k + 1)) n =
      ∑ d ∈ n.divisors.filter IsPrimePow, Λ d * (Λ ^ k) (n / d) := by
  rw [convolution]
  symm
  apply sum_subset (filter_subset _ _)
  intro i hi h
  have h' : ¬IsPrimePow i := fun e => h (mem_filter.mpr ⟨hi, e⟩)
  rw [vonMangoldt_eq_zero_iff.mpr h', zero_mul]

private theorem vanish {k n : ℕ} (h : n ≤ k) : (Λ ^ k) n = 0 := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by omega
    simp [this]
  | succ k ih =>
    rw [step]
    apply sum_eq_zero
    intro d hd
    obtain ⟨hdn, hpp⟩ := mem_filter.mp hd
    have hlt := Nat.div_lt_self (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hdn).2) hpp.one_lt
    rw [ih (show n / d ≤ k by omega), mul_zero]

set_option maxHeartbeats 800000 in
private theorem binomial (k x y : ℕ) (h : x.Coprime y) :
    (Λ ^ k) (x * y) =
      ∑ i ∈ range (k+1), (k.choose i : ℝ) * ((Λ ^ i) x * (Λ ^ (k-i)) y) := by
  induction k generalizing x y with
  | zero =>
    simpa using (isMultiplicative_one (R := ℝ)).map_mul_of_coprime h
  | succ k ih =>
    rw [step, Nat.mul_divisors_filter_prime_pow h, filter_union,
      sum_union (Nat.disjoint_divisors_filter_isPrimePow h)]
    rw [Finset.sum_choose_succ_mul (fun i j => (Λ ^ i) x * (Λ ^ j) y) k]
    conv_rhs => rw [add_comm]
    congr 1
    · conv_rhs =>
        enter [2, i]
        rw [step i x, sum_mul, mul_sum]
      rw [sum_comm (s := range (k+1))]
      apply sum_congr rfl
      intro d hd
      have dvd := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
      rw [Nat.mul_comm x y, Nat.mul_div_assoc y dvd, Nat.mul_comm y,
        ih _ _ (Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd dvd) h), mul_sum]
      apply sum_congr rfl
      intro i hi
      ring
    · have hs : ∀ i ∈ range (k+1), k + 1 - i = k - i + 1 :=
        fun i hi => by have := mem_range.mp hi; omega
      have he : (∑ i ∈ range (k+1), (k.choose i : ℝ) * ((Λ ^ i) x * (Λ ^ (k + 1-i)) y)) =
          ∑ i ∈ range (k+1), (k.choose i : ℝ) * ((Λ ^ i) x * (Λ ^ (k - i + 1)) y) := by
        exact sum_congr rfl (fun i hi => by rw [hs i hi])
      rw [he]
      conv_rhs =>
        enter [2, i]
        rw [step (k-i) y, mul_sum, mul_sum]
      rw [sum_comm (s := range (k+1))]
      apply sum_congr rfl
      intro d hd
      have dvd := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
      rw [Nat.mul_div_assoc x dvd,
        ih _ _ (Nat.Coprime.of_dvd_right (Nat.div_dvd_of_dvd dvd) h), mul_sum]
      apply sum_congr rfl
      intro i hi
      ring

private theorem pp_step {p : ℕ} (hp : p.Prime) (k a : ℕ) :
    (Λ ^ (k + 1)) (p ^ a) = (∑ i ∈ range a, (Λ ^ k) (p ^ i)) * Real.log p := by
  rw [pow_succ, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun i j => (Λ ^ k) i * Λ j),
    Nat.sum_divisors_prime_pow hp, sum_range_succ, Nat.div_self (pow_pos hp.pos a),
    vonMangoldt_apply_one, mul_zero, add_zero, sum_mul]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [Nat.pow_div hi'.le hp.pos, vonMangoldt_apply_pow (by omega : a - i ≠ 0),
    vonMangoldt_apply_prime hp]

private theorem hockey (a k : ℕ) :
    (∑ i ∈ range a, i.choose k) = a.choose (k+1) := by
  induction a with
  | zero => simp
  | succ a ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

private theorem pp_coeff {p : ℕ} (hp : p.Prime) (k a : ℕ) :
    (Λ ^ (k + 1)) (p ^ (a + 1)) = (a.choose k : ℝ) * Real.log p ^ (k+1) := by
  induction k generalizing a with
  | zero =>
    rw [pow_one, vonMangoldt_apply_pow (Nat.succ_ne_zero _), vonMangoldt_apply_prime hp]
    simp
  | succ k ih =>
    rw [pp_step hp (k+1), sum_range_succ', pow_zero, vanish (show 1 ≤ k + 1 by omega), add_zero]
    simp_rw [ih]
    rw [← sum_mul, ← Nat.cast_sum, hockey, pow_succ _ (k+1), mul_assoc]

private noncomputable def term (t : ℝ) (n i : ℕ) :=
  t ^ i * (Λ ^ i) n / (i.factorial : ℝ)

private noncomputable def series (t : ℝ) (n : ℕ) := ∑' i, term t n i

private theorem term_zero (t : ℝ) {n i : ℕ} (h : n ≤ i) : term t n i = 0 := by
  simp [term, vanish h]

private theorem series_norm (t : ℝ) (n : ℕ) : Summable (fun i => ‖term t n i‖) := by
  apply summable_of_ne_finset_zero (s := range n)
  intro i hi
  rw [term_zero t (le_of_not_gt (mt mem_range.mpr hi)), norm_zero]

private theorem series_one (t : ℝ) : series t 1 = 1 := by
  unfold series
  rw [tsum_eq_sum (s := range 1)]
  · simp [term]
  intro i hi
  exact term_zero t (le_of_not_gt (mt mem_range.mpr hi))

private theorem factorial_identity (t a b : ℝ) {i k : ℕ} (h : i ≤ k) :
    t ^ k * ((k.choose i : ℝ) * (a*b)) / (k.factorial : ℝ) =
    (t ^ i * a / (i.factorial : ℝ)) * (t ^ (k-i) * b / ((k-i).factorial : ℝ)) := by
  have hc : (k.choose i : ℝ) * i.factorial * (k-i).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have ht : t^k = t^i * t^(k-i) := by rw [← pow_add, Nat.add_sub_of_le h]
  have hi : (0 : ℝ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
  have hj : (0 : ℝ) < (k-i).factorial := by exact_mod_cast Nat.factorial_pos (k-i)
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  field_simp
  rw [ht, ← hc]
  ring

private theorem series_mul (t : ℝ) (x y : ℕ) (h : x.Coprime y) :
    series t (x*y) = series t x * series t y := by
  unfold series
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (series_norm t x) (series_norm t y)]
  apply tsum_congr
  intro k
  unfold term
  rw [binomial k x y h, mul_sum, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [← div_eq_mul_inv]
  exact factorial_identity _ _ _ (Nat.le_of_lt_succ (mem_range.mp hi))

private noncomputable def localSum (a : ℕ) (w : ℝ) :=
  ∑ i ∈ Icc 1 a, (((a - 1).choose (i - 1) : ℕ) : ℝ) * w ^ i / (i.factorial : ℝ)

private theorem pp_series {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (t : ℝ) :
    series t (p^a) = localSum a (t * Real.log p) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  unfold series localSum
  rw [tsum_eq_sum (s := Icc 1 (b+1))]
  · apply sum_congr rfl
    intro i hi
    cases i with
    | zero => simp at hi
    | succ j =>
      unfold term
      rw [pp_coeff hp j b, Nat.succ_sub_one, Nat.succ_sub_one, mul_pow]
      ring
  intro i hi
  cases i with
  | zero =>
    have hne : p^(b+1) ≠ 1 := (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero b)).ne'
    simp [term, one_apply_ne hne]
  | succ j =>
    have hbj : b < j := by rw [mem_Icc] at hi; omega
    simp [term, pp_coeff hp j b, Nat.choose_eq_zero_of_lt hbj]

private theorem series_factor {r : ℕ} (hr : 1 < r) (t : ℝ) :
    (∑ i ∈ Icc 1 r, term t r i) =
    ∏ p ∈ r.factorization.support, localSum (r.factorization p) (t * Real.log p) := by
  have he : series t r = ∑ i ∈ Icc 1 r, term t r i := by
    apply tsum_eq_sum
    intro i hi
    cases i with
    | zero => simp [term, one_apply_ne hr.ne']
    | succ j =>
      rw [mem_Icc] at hi
      exact term_zero t (by omega)
  rw [← he, Nat.multiplicative_factorization (series t) (series_mul t)
    (series_one t) (show r ≠ 0 by omega)]
  apply prod_congr rfl
  intro p hp
  exact pp_series (Nat.prime_of_mem_primeFactors hp)
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)) _

private theorem capNonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ 1 - Real.exp (-w) :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw))

private theorem capLower (w : ℝ) : 1 - Real.exp (-w) ≤ w := by
  linarith [Real.one_sub_le_exp_neg w]

private theorem capUpper (w : ℝ) : w ≤ Real.exp w * (1 - Real.exp (-w)) := by
  rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linarith [Real.add_one_le_exp w]

private theorem localLower {a : ℕ} (ha : 0 < a) {w : ℝ} (hw : 0 ≤ w) :
    1 - Real.exp (-w) ≤ localSum a w := by
  refine (capLower w).trans ?_
  unfold localSum
  have ht : (↑((a-1).choose (1-1)) : ℝ) * w^1 / (Nat.factorial 1 : ℝ) = w := by simp
  exact ht.symm.le.trans (single_le_sum (f := fun i : ℕ =>
    (↑((a-1).choose (i-1)) : ℝ) * w^i / (i.factorial : ℝ))
    (fun i _ => by positivity) (mem_Icc.mpr ⟨le_rfl, ha⟩))

private theorem localPoly (a : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    localSum (a+1) w ≤ w * (w+1)^a := by
  unfold localSum
  have hset : Icc 1 (a+1) = Ico 1 (a+1+1) := by
    ext k
    simp only [mem_Icc, mem_Ico]
    omega
  rw [hset, sum_Ico_eq_sum_range, Nat.add_sub_cancel, add_pow, mul_sum]
  apply sum_le_sum
  intro i hi
  rw [Nat.add_sub_cancel, Nat.add_comm 1 i, Nat.add_sub_cancel, pow_succ, one_pow]
  have hfac : (1 : ℝ) ≤ (i+1).factorial := by exact_mod_cast Nat.factorial_pos (i+1)
  exact (div_le_self (by positivity) hfac).trans (le_of_eq (by ring))

private theorem localUpper {a : ℕ} (ha : 0 < a) {w : ℝ} (hw : 0 ≤ w) :
    localSum a w ≤ Real.exp ((a : ℝ)*w) * (1 - Real.exp (-w)) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  refine (localPoly b hw).trans ?_
  calc
    _ ≤ (Real.exp w * (1 - Real.exp (-w))) * Real.exp w ^ b :=
      mul_le_mul (capUpper _) (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp w) _)
        (by positivity) (hw.trans (capUpper w))
    _ = _ := by rw [Real.exp_nat_mul, pow_succ]; ring

private theorem logFactors {r : ℕ} (hr : r ≠ 0) :
    ∑ p ∈ r.factorization.support, (r.factorization p : ℝ) * Real.log p =
      Real.log (r : ℝ) := by
  have hp : ∀ p ∈ r.factorization.support, (p : ℝ) ^ r.factorization p ≠ 0 := by
    intro p h
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors h).ne_zero)
  have he : (∏ p ∈ r.factorization.support, (p : ℝ) ^ r.factorization p) = (r : ℝ) := by
    simp only [← Nat.cast_pow, ← Nat.cast_prod]
    exact congrArg Nat.cast (Nat.prod_factorization_pow_eq_self hr)
  rw [← he, Real.log_prod hp]
  simp_rw [Real.log_pow]

private theorem productBounds {r : ℕ} (hr : r ≠ 0) {b t z : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hz : b + t * Real.log r ≤ z) :
    let w := fun p : ℕ => t * Real.log p
    let A := (1 - Real.exp (-b)) * ∏ p ∈ r.factorization.support, (1 - Real.exp (-(w p)))
    let P := b * ∏ p ∈ r.factorization.support, localSum (r.factorization p) (w p)
    A ≤ P ∧ P ≤ Real.exp z * A := by
  intro w A P
  let s := r.factorization.support
  let f (p : ℕ) := 1 - Real.exp (-(w p))
  let g (p : ℕ) := localSum (r.factorization p) (w p)
  let u (p : ℕ) := (r.factorization p : ℝ) * w p
  have hw (p : ℕ) (hp : p ∈ s) : 0 ≤ w p :=
    mul_nonneg ht (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hp).pos))
  have ha (p : ℕ) (hp : p ∈ s) : 0 < r.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  have hf (p : ℕ) (hp : p ∈ s) : 0 ≤ f p := capNonneg (hw p hp)
  have hfg (p : ℕ) (hp : p ∈ s) : f p ≤ g p := localLower (ha p hp) (hw p hp)
  have hg (p : ℕ) (hp : p ∈ s) : 0 ≤ g p := (hf p hp).trans (hfg p hp)
  have hgu (p : ℕ) (hp : p ∈ s) : g p ≤ Real.exp (u p) * f p :=
    localUpper (ha p hp) (hw p hp)
  have hA : 0 ≤ A := mul_nonneg (capNonneg hb) (prod_nonneg hf)
  have hu : ∑ p ∈ s, u p = t * Real.log r := by
    rw [← logFactors hr, mul_sum]
    apply sum_congr rfl
    intro p hp
    unfold u w
    ring
  constructor
  · exact mul_le_mul (capLower b) (prod_le_prod₀ hf hfg) (prod_nonneg hf) hb
  · calc
      P ≤ (Real.exp b * (1 - Real.exp (-b))) * ∏ p ∈ s, (Real.exp (u p) * f p) :=
        mul_le_mul (capUpper b) (prod_le_prod₀ hg hgu) (prod_nonneg hg) (hb.trans (capUpper b))
      _ = Real.exp (b + t * Real.log r) * A := by
        rw [prod_mul_distrib, ← Real.exp_sum, hu, Real.exp_add]
        change _ = _ * ((1 - Real.exp (-b)) * ∏ p ∈ s, f p)
        ring
      _ ≤ Real.exp z * A := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hz) hA

private theorem totalFormula {r : ℕ} (hr : 1 < r) (L u z : ℝ) :
    (∑ k ∈ Icc 1 r, z^(k+1) * u * (Λ ^ k) r / ((k.factorial : ℝ) * L^k)) =
    z * u * ∏ p ∈ r.factorization.support,
      localSum (r.factorization p) (z / L * Real.log p) := by
  rw [← series_factor hr, mul_sum]
  apply sum_congr rfl
  intro i hi
  unfold term
  rw [pow_succ, div_pow]
  ring

end GoldbachConvolution

open GoldbachConvolution

theorem Conjectures.Goldbach.FixedEvenMangoldtPrimePowerConvolutionProduct : (by
  classical
  exact ∀ (r : ℕ) (L u z : ℝ), 1 < r → 0 < L → 0 < u → 0 < z →
    u + Real.log (r : ℝ) / L ≤ 1 →
    let w := fun p : ℕ => z * Real.log (p : ℝ) / L
    let P := z * u * ∏ p ∈ r.factorization.support,
      ∑ i ∈ Finset.Icc 1 (r.factorization p),
        (((r.factorization p - 1).choose (i - 1) : ℕ) : ℝ) *
          (w p)^i / (i.factorial : ℝ)
    let A := (1 - Real.exp (-(z*u))) *
      ∏ p ∈ r.factorization.support, (1 - Real.exp (-(w p)))
    let B := ∑ k ∈ Finset.Icc 1 r, z^(k+1) * u *
      (ArithmeticFunction.vonMangoldt ^ k) r / ((k.factorial : ℝ) * L^k)
    B = P ∧ A ≤ B ∧ B ≤ Real.exp z * A) := by
  intro r L u z hr hL hu hz hbudget w P A B
  have hw : w = fun p : ℕ => z / L * Real.log p := by
    funext p
    unfold w
    ring
  have hBP : B = P := by
    unfold P
    rw [hw]
    exact totalFormula hr L u z
  refine ⟨hBP, ?_⟩
  rw [hBP]
  have hb : z*u + z/L * Real.log r ≤ z := by
    calc
      _ = z * (u + Real.log r / L) := by ring
      _ ≤ z * 1 := mul_le_mul_of_nonneg_left hbudget hz.le
      _ = z := mul_one _
  unfold A P
  rw [hw]
  exact productBounds (show r ≠ 0 by omega) (mul_nonneg hz.le hu.le)
    (div_nonneg hz.le hL.le) hb
