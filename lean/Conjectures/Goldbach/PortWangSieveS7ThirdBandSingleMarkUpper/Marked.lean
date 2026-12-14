import Conjectures.Goldbach.PortWangSieveS7ThirdBandSingleMarkUpper.Split
import Conjectures.Goldbach.PortWangSieveS7ThirdBandSingleMarkUpper.Mark

/- The high-modulus argument follows WeakChenLi2026S1SieveLower.Distribution.Split
(Goldbach-Proofs, Apache-2.0). Here the initial seed has a variable extra
prime supported above the entire small-prime support. The convolution is
still bounded by one because the marked divisor is unique. -/
noncomputable section
namespace WangS7
open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1 (RawSplit565)
open WangS1.Mark565 (Frame raw)
open WangS1.Split (block_half rough_cut block_cost liftSeed size_mul)

variable {N k j : ℕ} {η : ℝ} {w : ArithmeticFunction ℝ}

theorem mark_seed_bound (hN : 1 < N) (hη : η ≤ 9/100) (hw : Seed η N w)
    (hj : j < 125) (n : ℕ) : |(markWeight N (a j) (b j) * w) n| ≤ 1 := by
  let m := markWeight N (a j) (b j)
  have hx : 9/100 < a j := by linarith [(interval_bounds hj).1]
  have hp : HasPrimeSupport (primeSet (9/100) N) w :=
    prime_support_le hw.prime (primeSet_mono hN.le hη)
  rw [convolution_apply]
  by_cases hn : ∃ d ∈ n.divisors, m d * w (n/d) ≠ 0
  · obtain ⟨d,hd,ht⟩ := hn
    have hq := markWeight_mem (left_ne_zero_of_mul ht)
    rw [sum_eq_single_of_mem d hd]
    · rw [abs_mul]
      exact mul_le_one₀ (markWeight_bound _ _ _ _) (abs_nonneg _) (hw.bounded _)
    intro c hc hne
    by_contra he
    have hc' := markWeight_mem (left_ne_zero_of_mul he)
    have hprime := (mem_marks.mp hc').2.1
    have hdiv : c ∣ d*(n/d) := by
      rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
      exact (Nat.mem_divisors.mp hc).1
    rcases hprime.dvd_mul.mp hdiv with hdvd|hdvd
    · exact hne ((Nat.prime_dvd_prime_iff_eq hprime (mem_marks.mp hq).2.1).mp hdvd)
    exact (hprime.coprime_iff_not_dvd.mp
      (Ordinary.mark_prime_coprime hN hx hc' hp (right_ne_zero_of_mul ht))) hdvd
  · push Not at hn
    rw [sum_eq_zero hn, abs_zero]; norm_num

theorem mark_seed_length (hu : N ≤ 2^k) (hs : Seed η N w) (hj : j < 125) :
    WangS1.Split.Length k (b j + 1/100000) (liftSeed (markWeight N (a j) (b j) * w)) := by
  intro n hn
  have he : (markWeight N (a j) (b j) * w) n ≠ 0 := fun h => hn (by
    change (↑((markWeight N (a j) (b j) * w) n):ℂ) = 0
    rw [h,Complex.ofReal_zero])
  rw [convolution_apply] at he
  obtain ⟨p,hp,ht⟩ := exists_ne_zero_of_sum_ne_zero he
  have hm := markWeight_mem (left_ne_zero_of_mul ht)
  have h1 : (p:ℝ) < (N:ℝ)^(b j) := (mem_marks.mp hm).2.2.2.2.2
  have h2 : n / p ≤ smallLevel N := by
    by_contra h
    exact right_ne_zero_of_mul ht (hs.support _ (fun e => h e.2))
  have h3 : (N:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hu
  have hb : 0 ≤ b j := by linarith [(interval_bounds hj).1,(interval_bounds hj).2.1]
  have e1 := h1.le.trans (Real.rpow_le_rpow (by positivity) h3 hb)
  have e2 := (Nat.cast_le (α:=ℝ) |>.mpr h2).trans
    ((Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(1/100000:ℝ))).trans
      (Real.rpow_le_rpow (by positivity) h3 (by norm_num)))
  have eh := size_mul e1 e2
  rwa [Nat.mul_div_cancel' (Nat.mem_divisors.mp hp).1] at eh

theorem marked_coprime (hN : 1 ≤ N) (hs : Seed η N w) (hη : η ≤ 9/100)
    {x y z : ℝ} {n : ℕ} (hn : upperWeight η x y z N w n ≠ 0) : N.Coprime n := by
  have hp : HasPrimeSupport (marks N x y) (markWeight N x y) := by
    intro r hr p h
    have hm := markWeight_mem hr
    have he := (Nat.prime_dvd_prime_iff_eq (Nat.mem_primeFactors.mp h).1
      (mem_marks.mp hm).2.1).mp (Nat.mem_primeFactors.mp h).2.1
    rwa [he]
  have ha : ∀ p ∈ marks N x y ∪ primeSet (9/100) N, ¬ p ∣ N := fun p h =>
    (mem_union.mp h).elim (fun h' => (mem_marks.mp h').2.2.2.1)
      (fun h' => (primeSet_mem.mp h').2.2.1)
  exact prime_support_coprime ha (prime_support_mul (prime_support_le hp subset_union_left)
    (prime_support_le (Ordinary.upper_inner_prime hs hη hN _) subset_union_right)) hn

theorem frame_mark (hj : j < 125) (η : ℝ) (h2 : 2 ≤ N) (hu : N ≤ 2^k)
    (hd : 2 ≤ ⌊(N:ℝ)^(d j)⌋₊) : Frame (b j) k ⌊(N:ℝ)^(d j)⌋₊ (largeQ η N) := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hm : (N:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hu
  have hle {x : ℝ} (hx : x ≤ 1) : (N:ℝ)^x ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le h1 hx).trans_eq (Real.rpow_one _)
  obtain ⟨hmin,hmax⟩ := d_bounds hj
  refine ⟨(interval_bounds hj).2.2,hd,?_,?_,fun p hp => (band_mem.mp hp).1,?_,?_⟩
  · exact (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(d j))).trans
      (Real.rpow_le_rpow (by positivity) hm (show 0 ≤ d j by linarith))
  · exact (Nat.floor_le_of_le (hle (show d j ≤ 1 by linarith))).trans hu
  · intro p hp
    exact (band_mem.mp hp).2.2.2.2.trans (Real.rpow_le_rpow (by positivity) hm (by norm_num))
  intro p hp
  exact (Nat.cast_le (α := ℝ) |>.mp ((band_mem.mp hp).2.2.2.2.trans (hle (by norm_num)))).trans hu

theorem window_data (hη : 0 < η) (hη' : η ≤ 9/100) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ seed : ArithmeticFunction ℝ, Seed η N seed → ∀ j < 125,
        RawSplit565 J k (↑(upperWeight η (a j) (b j) (d j) N seed) : ℕ → ℝ) := by
  let R := ⌈1/(η/2)⌉₊
  obtain ⟨J,hJ,hcost⟩ := block_cost R
  refine ⟨J,by omega,?_⟩
  have hη2 := half_pos hη
  have hd := Point.level_ready (by norm_num : (0:ℝ) ≤ 9/100)
    (by norm_num : (9:ℝ)/100 < 33/100)
  filter_upwards [hcost,rough_cut hη2, eventually_ge_atTop ((R+2)*100000),
    eventually_on_block hd] with k hc hr hk hd'
  intro N h2 hl hu seed hs j hj
  have hD := (hd' N hl η (d j) (d_bounds hj).1).1
  have hp (p : ℕ) (hm : p ∈ largeQ η N) : ((2^k:ℕ) : ℝ)^(η/2) < p :=
    (block_half h2 hl hη.le).trans_lt (band_mem.mp hm).2.2.2.1
  rw [upperWeight,← mul_assoc]
  apply raw (frame_mark hj η h2 hu hD) hk hη2 (le_refl R) (fun p hm => (hp p hm).le)
    _ hJ hc
  · intro n
    change ‖((markWeight N (a j) (b j) * seed) n:ℂ)‖ ≤ _
    simpa only [Complex.norm_real, Real.norm_eq_abs, pow_zero] using mark_seed_bound h2 hη' hs hj n
  · exact mark_seed_length hu hs hj
  intro p hm he
  exact (hr.trans_lt (hp p hm)).not_ge (Nat.cast_le.mpr (Nat.mem_primesLE.mp he).1)

end WangS7
end
