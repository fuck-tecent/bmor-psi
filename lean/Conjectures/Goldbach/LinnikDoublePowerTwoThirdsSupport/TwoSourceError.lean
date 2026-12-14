import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTagDigit
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoSourceErrorCount

/- TwoTagBound -/
section

/-! Bounds and invariances of the divisor profile associated with a row. -/

namespace Lin2.Tag.Row

open Finset

variable (R : Row)

theorem coeff_bound (N d : ℕ) : |R.coeff N d| ≤ 2 := by
  unfold coeff
  split
  · have htag (r i : ℕ) : |R.tag r i| ≤ 2 * (D : ℤ) := by
      have hg : R.g0 ≤ D := min_le_left _ _
      have ha : R.a1 i ≤ 4 * D := by unfold a1; split <;> omega
      have hb : R.b i ≤ 2 * D := by unfold b; split <;> omega
      rw [abs_le]
      unfold tag
      split_ifs <;> omega
    rw [abs_div, abs_of_nonneg (show (0:ℝ) ≤ D by positivity),
      div_le_iff₀ (by norm_num [D] : (0 : ℝ) < D)]
    exact_mod_cast htag d.primeFactors.card (∑ p ∈ d.primeFactors, (R.bin N p - R.A))
  · simp

private theorem coeff_condition {N d : ℕ} (h : R.coeff N d ≠ 0) :
    Squarefree d ∧ ∀ p ∈ d.primeFactors, (N : ℝ) ^ R.alpha ≤ p := by
  by_contra hn
  exact h (ite_eq_right hn)

theorem g_mul {N : ℕ} (p : ℕ) (hp : p.Prime) (hs : p < ⌈(N:ℝ)^R.alpha⌉₊) (m : ℕ) :
    R.g N (p * m) = R.g N m := by
  by_cases hm : m = 0
  · simp [hm]
  have hpm := mul_ne_zero hp.ne_zero hm
  unfold g
  symm
  refine sum_subset (Nat.divisors_subset_of_dvd hpm (dvd_mul_left m p)) ?_
  intro d hd he
  by_contra hn
  have hd' : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  have hcop : p.Coprime d := hp.coprime_iff_not_dvd.mpr (fun h =>
    (Nat.lt_ceil.mp hs).not_ge ((R.coeff_condition hn).2 p
      (Nat.mem_primeFactors.mpr ⟨hp, h, hd'⟩)))
  exact he (Nat.mem_divisors.mpr
    ⟨hcop.symm.dvd_of_dvd_mul_left (Nat.mem_divisors.mp hd).1, hm⟩)

theorem g_prime {N : ℕ} (hN : 2 ≤ N) {p : ℕ} (hp : p.Prime) (h : (N:ℝ)^R.theta ≤ p) :
    R.g N p = (R.g0 : ℝ) / D := by
  have ht : R.T - R.A ≤ R.bin N p - R.A := by
    by_cases hk : R.K = 0
    · unfold T; omega
    have hN' : (1 : ℝ) < N := by exact_mod_cast hN
    have hNp : 0 < (N : ℝ) := by linarith
    have hl := Real.log_le_log (by positivity) h
    rw [Real.log_rpow hNp, theta] at hl
    apply Nat.sub_le_sub_right
    apply Nat.le_floor
    rw [le_div_iff₀ (Real.log_pos hN'), mul_comm (R.K : ℝ)]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hl
    exact hl
  have hzero : R.coeff N p = 0 := by
    unfold coeff
    split
    · simp [hp.primeFactors, tag, a1, not_lt_of_ge ht]
    · rfl
  rw [g, hp.divisors, sum_insert (by simp [hp.ne_one.symm]), sum_singleton, hzero, add_zero]
  simp [coeff, tag]

variable {R}

private theorem large_factors {N n : ℕ} (hR : R.Valid) (hN : 2 ≤ N) (hn : 0 < n)
    (hle : n ≤ N) :
    (n.primeFactors.filter fun p : ℕ => (N : ℝ)^R.alpha ≤ p).card ≤ 12 := by
  let S := n.primeFactors.filter fun p : ℕ => (N : ℝ)^R.alpha ≤ p
  have hdvd : (∏ p ∈ S, p) ∣ n :=
    dvd_trans (prod_dvd_prod_of_subset S n.primeFactors (fun p => p) (filter_subset _ _))
      (Nat.prod_primeFactors_dvd n)
  have hb : (N : ℝ) ^ (R.alpha * S.card) ≤ N := by
    rw [Real.rpow_mul_natCast (by positivity)]
    calc
      _ = ∏ _p ∈ S, (N : ℝ)^R.alpha := (prod_const _).symm
      _ ≤ ∏ p ∈ S, (p:ℝ) :=
        prod_le_prod₀ (fun _ _ => by positivity) (fun _ hp => (mem_filter.mp hp).2)
      _ ≤ _ := by rw [← Nat.cast_prod]; exact_mod_cast (Nat.le_of_dvd hn hdvd).trans hle
  change S.card ≤ 12
  by_contra! hg
  obtain ⟨ha, hk, hKA, _⟩ := hR
  have hk' : 0 < R.K := by omega
  have hh : 1 < R.alpha * S.card := by
    rw [alpha, div_mul_eq_mul_div, lt_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hKA.trans_lt (by rw [mul_comm R.A]; exact Nat.mul_lt_mul_of_pos_right hg ha)
  exact (Real.rpow_lt_rpow_of_exponent_lt
    (show (1:ℝ) < N by exact_mod_cast hN) hh).not_ge (by rwa [Real.rpow_one])

theorem g_bound {N : ℕ} (hR : R.Valid) (hN : 2 ≤ N) {n : ℕ} (hle : n ≤ N) :
    |R.g N n| ≤ 10000 := by
  by_cases hn : n = 0
  · simp [hn, g]
  let A := n.divisors.filter fun d => R.coeff N d ≠ 0
  let S := n.primeFactors.filter fun p : ℕ => (N : ℝ)^R.alpha ≤ p
  have hc : S.card ≤ 12 := large_factors hR hN (Nat.pos_of_ne_zero hn) hle
  have hcard : A.card ≤ S.powerset.card := by
    refine card_le_card_of_injOn Nat.primeFactors ?_ ?_
    · intro d hd
      obtain ⟨hd, hne⟩ := mem_filter.mp hd
      apply mem_powerset.mpr
      intro p hp
      exact mem_filter.mpr ⟨Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 hn hp,
        (R.coeff_condition hne).2 p hp⟩
    · intro d hd e he hde
      rw [← Nat.prod_primeFactors_of_squarefree
        (R.coeff_condition (mem_filter.mp hd).2).1, hde]
      exact Nat.prod_primeFactors_of_squarefree (R.coeff_condition (mem_filter.mp he).2).1
  have ha : A.card ≤ 2 ^ 12 :=
    hcard.trans (by rw [card_powerset]; gcongr)
  have hs : R.g N n = ∑ d ∈ A, R.coeff N d := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    exact fun d hd hh => Classical.byContradiction fun h => hh (mem_filter.mpr ⟨hd, h⟩)
  rw [hs]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (s := A) (fun d _ => R.coeff_bound N d)).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  have ha' : (A.card : ℝ) ≤ 2 ^ 12 := by exact_mod_cast ha
  linarith

end Lin2.Tag.Row

end

/- TwoSourceError -/
section

/-! Replacing a prime or residual function by its squarefree rough source
has vanishing normalized second moment. -/

namespace Lin2.Source

open Filter Finset
open scoped Topology Classical

private theorem prime_large {N n : ℕ} (h : 2 < (n : ℝ)) (hN : n ≤ N) :
    prime N n = Real.log N / 2 * (if n.Prime then 1 else 0) := by
  by_cases hp : n.Prime
  · have hn : 2 < n := by exact_mod_cast h
    simp [prime, hN, hp, hp.odd_of_ne_two hn.ne']
  simp [prime, hp]

theorem pure_error : Tendsto (fun N : ℕ => mass N N (fun n => prime N n - pure.base N n))
    atTop (𝓝 0) := by
  refine mass_of_exceptional (α := 1 / 6) (by norm_num) (by norm_num)
    (fun N n => prime N n - pure.base N n) ?_ ?_
  · intro N _ n _
    have h := Real.log_natCast_nonneg N
    unfold base
    split
    · simp only [prime, pure]
      split <;> rw [abs_le] <;> constructor <;> linarith only [h]
    · unfold prime
      split <;> rw [abs_le] <;> constructor <;> linarith only [h]
  · intro N _ hX n hn ho
    have h := (regular hn ho).1
    have hu := (mem_Icc.mp hn).2
    rw [prime_large (hX.trans_lt h) hu]
    simp only [base, pure, mem_filter, Nat.mem_primesLE, hu, h.le, true_and, and_true]
    split <;> simp

private theorem rem_le {R : Tag.Row} (hR : R.Valid) {N : ℕ} (hN : 2 ≤ N)
    {n : ℕ} (hn : n ∈ Icc 1 N) :
    |R.residual N n - (rem R).base N n| ≤ 20000 * Real.log N := by
  have h := Real.log_natCast_nonneg N
  have hg := abs_le.mp (Tag.Row.g_bound hR hN (mem_Icc.mp hn).2)
  have hl := mul_le_mul_of_nonneg_left hg.1 h
  have hu := mul_le_mul_of_nonneg_left hg.2 h
  unfold base
  split
  · simp only [Tag.Row.residual, ite_eq_left hn, Trunc.sift, prime, rem]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith only [h, hl, hu]
  · simp only [Tag.Row.residual, ite_eq_left hn, Trunc.sift, prime]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith only [h, hl, hu]

private theorem rem_eq {R : Tag.Row} {N : ℕ} (hX : 2 ≤ (N : ℝ)^R.alpha)
    {n : ℕ} (hn : n ∈ Icc 1 N) (ho : n ∉ exceptional N ((N : ℝ)^R.alpha)) :
    R.residual N n - (rem R).base N n = 0 := by
  obtain ⟨hx, hsq⟩ := regular hn ho
  have h := hX.trans_lt hx
  have hn' := (mem_Icc.mp hn).2
  have hn2 : 2 < n := by exact_mod_cast h
  have hi : n ∈ Icc 2 N := mem_Icc.mpr ⟨hn2.le, hn'⟩
  simp only [Tag.Row.residual, ite_eq_left hn, prime_large h hn', Trunc.sift, Nat.ceil_le,
    rem, base, Tag.Row.orderSet, mem_filter, hi, true_and, and_true]
  by_cases hr : ∀ p ∈ n.primeFactors, (N : ℝ)^R.alpha ≤ p
  · rw [ite_eq_left hr, ite_eq_left (And.intro (hsq hr) hr)]
    ring
  have hp : ¬ n.Prime := by
    intro hp
    apply hr
    rw [hp.primeFactors]
    simpa using hx.le
  simp only [hr, hp, and_false, ↓reduceIte, mul_zero, sub_zero]

theorem rem_error {R : Tag.Row} (hR : R.Valid) :
    Tendsto (fun N : ℕ => mass N N (fun n => R.residual N n - (rem R).base N n))
      atTop (𝓝 0) :=
  mass_of_exceptional (Tag.Row.alpha_pos hR)
    ((Tag.Row.alpha_bounds hR).2.trans (by norm_num))
    (fun N n => R.residual N n - (rem R).base N n)
    (fun _ hN _ hn => rem_le hR hN hn) (fun _ _ hX _ hn ho => rem_eq hX hn ho)

end Lin2.Source

end
