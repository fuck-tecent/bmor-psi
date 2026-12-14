import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenMark

/-!
Adapted from CGandGameEngineLearner/goldbach-proofs, Apache-2.0,
at c6a5a42cd0b842eec733443a0beacaa839792dba, under lean/Conjectures/Goldbach/
PortWangSieveS7ThirdBandSingleMarkUpper.Marked, Mark and Distribution.
The small-prime and mark bounds depend on the cell. Large marks that
are outside the packing range have a shorter sieve level. Their
convolution vanishes on the whole high-modulus interval.
-/
noncomputable section
namespace ChenMass
open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
variable {N k : ℕ} {η z x y d t : ℝ} {w : ArithmeticFunction ℝ}

theorem mark_seed_bound (hN : 1 < N) (hη : η ≤ z) (hw : Seed η N w)
    (hx : z < x) (y : ℝ) (n : ℕ) : |(markWeight N x y * w) n| ≤ 1 := by
  let m := markWeight N x y
  have hp : HasPrimeSupport (primeSet z N) w :=
    prime_support_le hw.prime (primeSet_mono hN.le hη)
  rw [convolution_apply]
  by_cases hn : ∃ r ∈ n.divisors, m r * w (n/r) ≠ 0
  · obtain ⟨r,hr,ht⟩ := hn
    have hq := markWeight_mem (left_ne_zero_of_mul ht)
    rw [sum_eq_single_of_mem r hr]
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (markWeight_bound N x y r)).trans
        (hw.bounded (n/r))
    intro c hc hne
    by_contra he
    have hc' := markWeight_mem (left_ne_zero_of_mul he)
    have hprime := (mem_marks.mp hc').2.1
    have hdiv : c ∣ r*(n/r) := by
      rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hr).1]
      exact (Nat.mem_divisors.mp hc).1
    rcases hprime.dvd_mul.mp hdiv with hdvd|hdvd
    · exact hne ((Nat.prime_dvd_prime_iff_eq hprime (mem_marks.mp hq).2.1).mp hdvd)
    exact (hprime.coprime_iff_not_dvd.mp
      (Ordinary.mark_prime_coprime hN hx hc' hp (right_ne_zero_of_mul ht))) hdvd
  · push Not at hn
    rw [sum_eq_zero hn, abs_zero]
    norm_num

theorem mark_seed_length (hu : N ≤ 2^k) (hs : Seed η N w) (hy : 0 ≤ y) :
    ∀ n, ((markWeight N x y * w) n : ℂ) ≠ 0 → (n : ℝ) ≤ (2^k:ℝ)^(y+1/100000) := by
  intro n hn
  have he : (markWeight N x y * w) n ≠ 0 := fun h => hn (by
    rw [h,Complex.ofReal_zero])
  rw [convolution_apply] at he
  obtain ⟨p,hp,ht⟩ := exists_ne_zero_of_sum_ne_zero he
  have hm := markWeight_mem (left_ne_zero_of_mul ht)
  have h1 : (p:ℝ) < (N:ℝ)^y := (mem_marks.mp hm).2.2.2.2.2
  have h2 : n / p ≤ smallLevel N := by
    by_contra h
    exact right_ne_zero_of_mul ht (hs.support _ (fun e => h e.2))
  have h3 : (N:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hu
  have e1 := h1.le.trans (Real.rpow_le_rpow (by positivity) h3 hy)
  have e2 := (Nat.cast_le (α:=ℝ) |>.mpr h2).trans
    ((Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(1/100000:ℝ))).trans
      (Real.rpow_le_rpow (by positivity) h3 (by norm_num)))
  have eh : ((p * (n / p) : ℕ) : ℝ) ≤ (2^k:ℝ)^(y+1/100000) := by
    rw [Nat.cast_mul,Real.rpow_add (by positivity)]
    exact mul_le_mul e1 e2 (by positivity) (by positivity)
  rwa [Nat.mul_div_cancel' (Nat.mem_divisors.mp hp).1] at eh

theorem marked_coprime (hN : 1 ≤ N) (hs : Seed η N w) (hη : η ≤ z)
    {n : ℕ} (hn : upperWeight η z x y d N w n ≠ 0) : N.Coprime n := by
  have hp : HasPrimeSupport (marks N x y) (markWeight N x y) := by
    intro r hr p h
    have hm := markWeight_mem hr
    have he := (Nat.prime_dvd_prime_iff_eq (Nat.mem_primeFactors.mp h).1
      (mem_marks.mp hm).2.1).mp (Nat.mem_primeFactors.mp h).2.1
    rwa [he]
  have ha : ∀ p ∈ marks N x y ∪ primeSet z N, ¬ p ∣ N := fun p h =>
    (mem_union.mp h).elim (fun h' => (mem_marks.mp h').2.2.2.1)
      (fun h' => (primeSet_mem.mp h').2.2.1)
  exact prime_support_coprime ha (prime_support_mul (prime_support_le hp subset_union_left)
    (prime_support_le (Ordinary.upper_inner_prime hs hη hN _) subset_union_right)) hn

theorem marked_divisors (hs : Seed η N w) (x y : ℝ) {f : ArithmeticFunction ℝ}
    (hf : ∀ r, |f r| ≤ 1) (r : ℕ) :
    |(markWeight N x y * (w * f)) r| ≤ (r.divisors.card : ℝ)^2 := by
  refine convolution_abs_le_divisors_pow (J := 0) (K := 1)
    (fun n => by simpa only [pow_zero] using markWeight_bound N x y n) ?_ r
  exact convolution_abs_le_divisors_pow (J := 0) (K := 0)
    (fun n => by simpa only [pow_zero] using hs.bounded n)
    (fun n => by simpa only [pow_zero] using hf n)

theorem cell_levels (h : Cell z x y d t) : 0 < z ∧ 0 < y ∧ z < d := by
  have hz : 0 < z := lt_of_lt_of_le (by norm_num) h.pos
  have h1 : 1 < t := lt_of_lt_of_le (by norm_num) h.min_s
  exact ⟨hz, (hz.trans h.low).trans_le h.order, (lt_mul_of_one_lt_right hz h1).trans h.gap⟩

private theorem low_budget (hu : N ≤ 2^k) (hy : 0 ≤ y) (hd : 0 ≤ d)
    (h : y+d ≤ 4989/10000) :
    ⌊(N:ℝ)^y⌋₊ * (smallLevel N * ⌊(N:ℝ)^d⌋₊) ≤ lowCutoff k := by
  have h1 := dyadic_one k
  have h0 := zero_lt_one.trans_le h1
  have hn : (N:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast hu
  have hg (r : ℝ) (hr : 0 ≤ r) : (⌊(N:ℝ)^r⌋₊ : ℝ) ≤ ((2^k:ℕ):ℝ)^r :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow (by positivity) hn hr)
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_mul]
  refine le_trans (mul_le_mul (hg _ hy)
    (mul_le_mul (hg _ (by norm_num : (0:ℝ) ≤ 1/100000)) (hg _ hd)
      (by positivity) (by positivity)) (by positivity) (by positivity)) ?_
  rw [← Real.rpow_add h0, ← Real.rpow_add h0]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith only [h])

theorem low_support (hu : N ≤ 2^k) (hy : 0 ≤ y) (hd : 0 ≤ d)
    (h : y+d ≤ 4989/10000) (hs : Seed η N w) :
    Supported (lowCutoff k) (upperWeight η z x y d N w) :=
  oddSupport_convolution (low_budget hu hy hd h)
    (Ordinary.mark_support (x := x)) (Ordinary.tail_support (z := z) hs d)

end ChenMass
end
