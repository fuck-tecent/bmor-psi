import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Foundations

/-! Normalized chord lengths on the roots of unity. -/

noncomputable section
namespace PosSplit.Hamming

def c (ζ : ℂ) (i : ℕ) : ℝ := ‖1 + ζ^i‖ / 2

def s (ζ : ℂ) (i : ℕ) : ℝ := ‖1 - ζ^i‖ / 2

theorem c_nonneg (ζ : ℂ) (i : ℕ) : 0 ≤ c ζ i := by unfold c; positivity

theorem s_nonneg (ζ : ℂ) (i : ℕ) : 0 ≤ s ζ i := by unfold s; positivity

variable {ζ : ℂ} {l : ℕ}

theorem c_sq_add_s_sq (hz : IsPrimitiveRoot ζ l) (hl : 0 < l) (i : ℕ) :
    c ζ i ^ 2 + s ζ i ^ 2 = 1 := by
  have h : ‖ζ^i‖ ^ 2 = 1 := by rw [norm_pow, hz.norm'_eq_one hl.ne', one_pow, one_pow]
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  rw [c, s, div_pow, div_pow, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im]
  linarith only [h]

theorem c_le_one (hz : IsPrimitiveRoot ζ l) (hl : 0 < l) (i : ℕ) : c ζ i ≤ 1 := by
  nlinarith [c_sq_add_s_sq hz hl i, sq_nonneg (s ζ i)]

theorem s_le_one (hz : IsPrimitiveRoot ζ l) (hl : 0 < l) (i : ℕ) : s ζ i ≤ 1 := by
  nlinarith [c_sq_add_s_sq hz hl i, sq_nonneg (c ζ i)]

/-- The two constant terms, four-block loss, and the two geometric tails. -/
def momentPacket (m : ℕ) (u v : ℝ) : ℝ :=
  u^m + v^m + 2*((m/8 : ℕ) : ℝ) *
    (v^4 * u^(m-4*(m/8)-2) + u^4 * v^(m-4*(m/8)-2)) +
    144*(2:ℝ)^(-(m:ℝ)/12) + 88*(2:ℝ)^(-(m:ℝ)/18)

end PosSplit.Hamming

end

/-! Exact finite Fourier averages for powers of the two chord lengths. -/

noncomputable section
namespace PosSplit.Hamming
open Finset
open scoped ComplexConjugate BigOperators

variable {ζ : ℂ} {l i j k : ℕ}

/-- Orthogonality for two frequencies in one complete period. -/
theorem expect_root_div (hz : IsPrimitiveRoot ζ l) (hi : i < l) (hj : j < l) :
    (𝔼 r ∈ range l, (ζ^r)^i / (ζ^r)^j) = if i = j then 1 else 0 := by
  have hl : 0 < l := lt_of_le_of_lt (Nat.zero_le _) hi
  have hz0 := hz.ne_zero hl.ne'
  by_cases h : i = j
  · subst j
    simp only [ite_true, div_self (pow_ne_zero _ (pow_ne_zero _ hz0))]
    exact expect_const (nonempty_range_iff.mpr hl.ne') _
  rw [ite_eq_right h, expect_eq_sum_div_card]
  have hd : ζ ^ i / ζ ^ j ≠ 1 := fun ha =>
    h (hz.pow_inj hi hj ((div_eq_one_iff_eq (pow_ne_zero _ hz0)).mp ha))
  have hp : (ζ ^ i / ζ ^ j)^l = 1 := by
    rw [div_pow, pow_right_comm, pow_right_comm ζ j, hz.pow_eq_one]
    simp
  simp_rw [pow_right_comm ζ _ i, pow_right_comm ζ _ j, ← div_pow]
  rw [geom_sum_eq hd, hp, sub_self, zero_div, zero_div]

/-- Normalized central binomial coefficient at order 2k. -/
def chordMoment (k : ℕ) : ℝ := (k.centralBinom : ℝ) / 4^k

private lemma chord_pow (z : ℂ) (hz : ‖z‖ = 1) (k : ℕ) :
    (‖1 + z‖ : ℂ)^(2*k) = (1 + z)^(2*k) / z^k := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hunit : z * conj z = 1 := by rw [Complex.mul_conj', hz]; norm_num
  have hh : (‖1 + z‖ : ℂ)^2 * z = (1 + z)^2 := by
    rw [← Complex.mul_conj', map_add, map_one]
    linear_combination (1 + z) * hunit
  rw [eq_div_iff (pow_ne_zero _ hz0), pow_mul, ← mul_pow, hh, pow_mul]

private lemma chord_expand (z : ℂ) (hz : ‖z‖ = 1) (k : ℕ) :
    (‖1 + z‖ : ℂ)^(2*k) =
      ∑ a ∈ range (2*k+1), (z^a / z^k) * ((2*k).choose a : ℂ) := by
  rw [chord_pow z hz, add_comm, add_pow, sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [one_pow, mul_one, div_mul_eq_mul_div]

private lemma root_chord_even (hz : IsPrimitiveRoot ζ l) (hk : 2*k < l)
    (u : ℂ) (hu : ‖u‖ = 1) :
    (𝔼 r ∈ range l, ‖1 + u*ζ^r‖^(2*k)) = (k.centralBinom : ℝ) := by
  have hl : l ≠ 0 := by omega
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  apply Complex.ofReal_injective
  rw [expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum]
  simp only [Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [← expect_eq_sum_div_card]
  have he (r : ℕ) : (‖1 + u * ζ^r‖ : ℂ)^(2*k) =
      ∑ a ∈ range (2*k+1), ((ζ^r)^a / (ζ^r)^k) *
        ((u^a / u^k) * ((2*k).choose a : ℂ)) := by
    rw [chord_expand _ (by rw [norm_mul, norm_pow, hz.norm'_eq_one hl, hu, one_pow, one_mul])]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_pow, mul_pow, mul_div_mul_comm]
    ring
  simp_rw [he]
  rw [expect_sum_comm, sum_eq_single k]
  · rw [← expect_mul, expect_root_div hz (by omega) (by omega),
      div_self (pow_ne_zero _ hu0), Nat.centralBinom_eq_two_mul_choose]
    simp
  · intro a ha hne
    rw [← expect_mul, expect_root_div hz (by have := mem_range.mp ha; omega) (by omega),
      ite_eq_right hne, zero_mul]
  · exact fun ha => False.elim (ha (mem_range.mpr (by omega)))

theorem expect_c_even (hz : IsPrimitiveRoot ζ l) (hk : 2*k < l) :
    (𝔼 r ∈ range l, c ζ r ^ (2*k)) = chordMoment k := by
  have h := root_chord_even hz hk 1 norm_one
  simp only [one_mul] at h
  simp only [c, div_pow, ← expect_div, h, chordMoment]
  rw [pow_mul]
  norm_num

theorem expect_s_even (hz : IsPrimitiveRoot ζ l) (hk : 2*k < l) :
    (𝔼 r ∈ range l, s ζ r ^ (2*k)) = chordMoment k := by
  have h := root_chord_even hz hk (-1) (by simp)
  simp only [neg_one_mul, ← sub_eq_add_neg] at h
  simp only [s, div_pow, ← expect_div, h, chordMoment]
  rw [pow_mul]
  norm_num

end PosSplit.Hamming

end

/-! Bounds for finite Hamming averages. The correction terms of fourth
degree can be evaluated by the recurrence of the central binomial
coefficient. No passage to a continuous measure is needed. -/

noncomputable section
namespace PosSplit.Hamming
open Finset
open scoped BigOperators

theorem chordMoment_rec (k : ℕ) :
    (2*(k:ℝ)+2)*chordMoment (k+1) = (2*(k:ℝ)+1)*chordMoment k := by
  have h : ((k:ℝ)+1) * (Nat.centralBinom (k+1) : ℝ) =
      2 * (2*(k:ℝ)+1) * (k.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  unfold chordMoment
  rw [pow_succ]
  field_simp
  linarith only [h]

private lemma chordMoment_base : 97 * chordMoment 48 ^ 2 ≤ (4 / 5 : ℝ)^2 := by
  have h : 97 * (Nat.centralBinom 48)^2 * 25 ≤ 16 * (4^48 : ℕ)^2 := by
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.choose_eq_factorial_div_factorial (by decide)]
    decide +kernel
  have hr : 97 * ((Nat.centralBinom 48 : ℝ))^2 * 25 ≤ 16 * (4^48 : ℝ)^2 := by
    exact_mod_cast h
  unfold chordMoment
  rw [div_pow, ← mul_div_assoc, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num at hr ⊢
  exact hr

private theorem chordMoment_mono (k : ℕ) :
    (2*((k+1:ℕ):ℝ)+1)*chordMoment (k+1)^2 ≤ (2*(k:ℝ)+1)*chordMoment k^2 := by
  have h := congrArg (fun t : ℝ => t^2) (chordMoment_rec k)
  have he : (2*(k:ℝ)+2)^2 * ((2*(k:ℝ)+1)*chordMoment k^2 -
      (2*(k:ℝ)+3)*chordMoment (k+1)^2) = (2*(k:ℝ)+1)*chordMoment k^2 := by
    linear_combination -(2*(k:ℝ)+3) * h
  rw [Nat.cast_add, Nat.cast_one, show 2*((k : ℝ)+1)+1 = 2*(k:ℝ)+3 by ring]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (he.symm ▸ (by positivity :
    0 ≤ (2*(k:ℝ)+1)*chordMoment k^2)) (by positivity))

theorem chordMoment_le {k : ℕ} (hk : 48 ≤ k) :
    chordMoment k ≤ (4 / 5 : ℝ) / Real.sqrt (2*(k:ℝ)+1) := by
  have h : (2*(k:ℝ)+1) * chordMoment k^2 ≤ (4/5:ℝ)^2 := by
    induction k, hk using Nat.le_induction with
    | base => simpa only [Nat.cast_ofNat, show (2:ℝ)*48+1 = 97 by norm_num] using
        chordMoment_base
    | succ k _ ih => exact (chordMoment_mono k).trans ih
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]
  exact h

private lemma chordMoment_mix (k : ℕ) :
    chordMoment k - 2*chordMoment (k+1) + chordMoment (k+2) =
      3 * chordMoment (k+2) / ((2*(k:ℝ)+1) * (2*(k:ℝ)+3)) := by
  rw [eq_div_iff (by positivity)]
  have h := chordMoment_rec (k+1)
  push_cast at h
  linear_combination -(2*(k:ℝ)+3) * chordMoment_rec k + 2*(k:ℝ) * h

private lemma chord_even_small {l m : ℕ} (hm : 255 ≤ m) (hl : m < l)
    (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i ≤ 1)
    (he : ∀ k : ℕ, 2*k < l → (𝔼 i ∈ range l, u i ^ (2*k)) = chordMoment k) :
    (𝔼 i ∈ range l, u i ^ m) ≤ (4/5:ℝ)/Real.sqrt m := by
  calc
    _ ≤ 𝔼 i ∈ range l, u i ^ (2*(m/2)) := expect_le_expect fun i _ =>
        pow_le_pow_of_le_one (hu i) (hu' i) (by omega)
    _ = _ := he _ (by omega)
    _ ≤ _ := (chordMoment_le (by omega : 48 ≤ m/2)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (Real.sqrt_le_sqrt (by exact_mod_cast (show m ≤ 2*(m/2)+1 by omega))))

/-- Evaluate the mixed fourth moment after lowering the other exponent
to an even integer. -/
private lemma chord_mixed {l d k : ℕ} (hd : 2*k ≤ d) (hl : 2*(k+2) < l)
    (u v : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i ≤ 1)
    (huv : ∀ i, u i ^ 2 + v i ^ 2 = 1)
    (he : ∀ j : ℕ, 2*j < l → (𝔼 i ∈ range l, u i ^ (2*j)) = chordMoment j) :
    (𝔼 i ∈ range l, v i ^ 4 * u i ^ d) ≤
      3 * chordMoment (k+2) / ((2*(k:ℝ)+1) * (2*(k:ℝ)+3)) := by
  calc
    _ ≤ 𝔼 i ∈ range l, v i ^ 4 * u i ^ (2*k) := expect_le_expect fun i _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (hu i) (hu' i) hd) (by positivity)
    _ = 𝔼 i ∈ range l, (u i ^ (2*k) - 2*u i ^ (2*(k+1)) + u i ^ (2*(k+2))) := by
      refine expect_congr rfl fun i _ => ?_
      rw [show v i^4 = (v i^2)^2 by ring, show v i^2 = 1 - u i^2 by linarith [huv i]]
      ring
    _ = _ := by
      rw [expect_add_distrib, expect_sub_distrib, ← mul_expect,
        he k (by omega), he (k+1) (by omega), he _ hl, chordMoment_mix]

private lemma mixed_small {m k r : ℕ} (hm : 255 ≤ m) (hk : m ≤ 4*k+5) (hr : 8*r ≤ m) :
    4*(r:ℝ) * (3 * chordMoment (k+2) / ((2*(k:ℝ)+1) * (2*(k:ℝ)+3))) ≤
      (3/100:ℝ) / Real.sqrt m := by
  have hm' : (255:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hk' : (m:ℝ) ≤ 4*(k:ℝ)+5 := by exact_mod_cast hk
  have hr' : 8*(r:ℝ) ≤ (m:ℝ) := by exact_mod_cast hr
  have hs : Real.sqrt m ≤ 3/2 * Real.sqrt (2*((k+2:ℕ):ℝ)+1) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    push_cast
    linarith
  have hP : chordMoment (k+2) * Real.sqrt m ≤ 6/5 := by
    apply (mul_le_mul_of_nonneg_right (chordMoment_le (by omega : 48 ≤ k+2))
      (Real.sqrt_nonneg m)).trans
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [hs]
  have hD : (6/25:ℝ) * (m:ℝ)^2 ≤ (2*(k:ℝ)+1) * (2*(k:ℝ)+3) := by
    calc
      _ ≤ ((m:ℝ)/2-2)*((m:ℝ)/2) := by nlinarith
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  rw [le_div_iff₀ (by positivity), ← mul_div_assoc, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg r), hD, hr',
    (show 255*(m:ℝ) ≤ (m:ℝ)^2 by nlinarith), hm']

private lemma packet_tail {m p a : ℕ} (hp : 0 < p) (ha : a ≤ m/p)
    (hpa : p*(a+1) ≤ 270) :
    Real.sqrt m * (2:ℝ)^(-(m:ℝ)/(p:ℝ)) ≤ (33/2:ℝ)/(2:ℝ)^a := by
  let k := m/p-a
  have hk : m/p = a+k := by unfold k; omega
  have hm : m ≤ 270 * 2^k := by
    calc
      _ ≤ p * (m / p + 1) := by nlinarith [Nat.mod_lt m hp, Nat.div_add_mod m p]
      _ ≤ p * (a+1) * (k+1) := by rw [hk]; nlinarith [Nat.zero_le (p*a*k)]
      _ ≤ _ := Nat.mul_le_mul hpa (show k < 2^k from Nat.lt_two_pow_self)
  have hm' : (m:ℝ) ≤ 270 * (2:ℝ)^k := by exact_mod_cast hm
  have hs : Real.sqrt m ≤ 33/2 * (2:ℝ)^k := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity), mul_pow]
    have ht : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
    nlinarith
  have hpp : (2:ℝ)^(a+k) ≤ (2:ℝ)^((m:ℝ)/p) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [le_div_iff₀ (by positivity), ← hk]
    exact_mod_cast Nat.div_mul_le_self m p
  rw [neg_div, Real.rpow_neg (by positivity), ← div_eq_mul_inv]
  calc
    _ ≤ (33/2 * (2:ℝ)^k) / (2:ℝ)^(a+k) :=
      (div_le_div_of_nonneg_right hs (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hpp)
    _ = _ := by rw [pow_add]; field_simp

private lemma packet_tails {m : ℕ} (hm : 255 ≤ m) :
    144*(2:ℝ)^(-(m:ℝ)/12) + 88*(2:ℝ)^(-(m:ℝ)/18) ≤
      (92/1000:ℝ) / Real.sqrt m := by
  have h₁ := packet_tail (m := m) (a := 21) (p := 12) (by decide) (by omega) (by decide)
  have h₂ := packet_tail (m := m) (a := 14) (p := 18) (by decide) (by omega) (by decide)
  norm_num at h₁ h₂
  rw [le_div_iff₀ (by positivity)]
  linarith only [h₁, h₂]

/-- The uniform finite group estimate, including the range 255 ≤ m
through the first complete blocks. -/
theorem momentPacket_le {ζ : ℂ} {m : ℕ} (hm : 255 ≤ m)
    (hz : IsPrimitiveRoot ζ (2*(m+1))) :
    (𝔼 i ∈ range (2*(m+1)), momentPacket m (c ζ i) (s ζ i)) ≤
      (1722/1000:ℝ) / Real.sqrt m := by
  have hl : 0 < 2*(m+1) := by omega
  have hml : m < 2*(m+1) := by omega
  have hc := chord_even_small hm hml (c ζ) (c_nonneg ζ) (c_le_one hz hl)
    (fun _ => expect_c_even hz)
  have hs := chord_even_small hm hml (s ζ) (s_nonneg ζ) (s_le_one hz hl)
    (fun _ => expect_s_even hz)
  let k := (m-4*(m/8)-2)/2
  have hd : 2*k ≤ m-4*(m/8)-2 := by unfold k; omega
  have hkl : 2*(k+2) < 2*(m+1) := by unfold k; omega
  have hsc := chord_mixed hd hkl (c ζ) (s ζ) (c_nonneg ζ) (c_le_one hz hl)
    (c_sq_add_s_sq hz hl) (fun _ => expect_c_even hz)
  have hcs := chord_mixed hd hkl (s ζ) (c ζ) (s_nonneg ζ) (s_le_one hz hl)
    (fun i => by rw [add_comm]; exact c_sq_add_s_sq hz hl i) (fun _ => expect_s_even hz)
  have hmix := mul_le_mul_of_nonneg_left (add_le_add hsc hcs)
    (show (0:ℝ) ≤ 2*((m/8:ℕ):ℝ) by positivity)
  have hlim := mixed_small hm (show m ≤ 4*k+5 by unfold k; omega)
    (show 8*(m/8) ≤ m by omega)
  simp only [momentPacket, expect_add_distrib, ← mul_expect,
    expect_const (nonempty_range_iff.mpr hl.ne')]
  rw [add_assoc _ (144 * _)]
  apply (add_le_add (add_le_add (add_le_add hc hs) hmix) (packet_tails hm)).trans
  rw [show (1722/1000:ℝ) / Real.sqrt m = 4/5 / Real.sqrt m + 4/5 / Real.sqrt m +
      3/100 / Real.sqrt m + 92/1000 / Real.sqrt m by ring]
  gcongr
  convert hlim using 1
  ring

end PosSplit.Hamming

end

/-! Improved finite Hamming estimates for degrees starting at 128.
The overlap term is bounded by the sum of two rotated chord moments. -/

noncomputable section
namespace PosSplit.Hamming
open Finset
open scoped BigOperators

private lemma rotated_expect {ζ : ℂ} {l k : ℕ} (hz : IsPrimitiveRoot ζ l)
    (hk : 2*k < l) (u : ℂ) (hu : ‖u‖ = 1) :
    (𝔼 i ∈ range l, (‖1 + u*ζ^i‖ / 2)^(2*k)) = chordMoment k := by
  have h := PosSplit.Hamming.root_chord_even hz hk u hu
  simp only [div_pow, ← expect_div, h, chordMoment]
  rw [pow_mul]
  norm_num

private lemma shifted_sq (z : ℂ) (hu : ‖z‖ = 1) :
    (‖1 + z‖/2)^2 = (1+z.re)/2 := by
  have h : ‖z‖^2 = 1 := by rw [hu, one_pow]
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  rw [div_pow, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
  linarith only [h]

private lemma rotated_bound (z : ℂ) (hu : ‖z‖ = 1) (k : ℕ) :
    ((‖1+z‖/2 + ‖1-z‖/2) / Real.sqrt 2)^(2*k) ≤
      (‖1+Complex.I*z‖/2)^(2*k) + (‖1+(-Complex.I)*z‖/2)^(2*k) := by
  have h : ‖z‖^2 = 1 := by rw [hu, one_pow]
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  have hc := shifted_sq z hu
  have hs := shifted_sq (-z) (by simp [hu])
  have hp := shifted_sq (Complex.I*z) (by simp [hu])
  have hn := shifted_sq (-Complex.I*z) (by simp [hu])
  simp only [← sub_eq_add_neg, Complex.neg_re] at hs
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.neg_re,
    Complex.neg_im, neg_zero, zero_mul, one_mul, zero_sub, neg_one_mul, neg_neg] at hp hn
  have hcs : 2*(‖1+z‖/2)*(‖1-z‖/2) = |z.im| := by
    apply (sq_eq_sq₀ (by positivity) (abs_nonneg _)).mp
    rw [mul_pow, mul_pow, hc, hs, sq_abs]
    linarith only [h]
  rw [pow_mul, pow_mul, pow_mul, div_pow, Real.sq_sqrt (by norm_num)]
  rcases le_total z.im 0 with hsign | hsign
  · rw [abs_of_nonpos hsign] at hcs
    have he : (‖1+z‖/2 + ‖1-z‖/2)^2 / 2 = (‖1+Complex.I*z‖/2)^2 := by
      linarith only [hcs, hc, hs, hp]
    rw [he]
    exact le_add_of_nonneg_right (by positivity)
  · rw [abs_of_nonneg hsign] at hcs
    have he : (‖1+z‖/2 + ‖1-z‖/2)^2 / 2 = (‖1+(-Complex.I)*z‖/2)^2 := by
      linarith only [hcs, hc, hs, hn]
    rw [he]
    exact le_add_of_nonneg_left (by positivity)

private lemma chord_twice_le {k y : ℕ} (h : 2000 * k.centralBinom ≤ y * 4^k) :
    chordMoment k + chordMoment k ≤ (y:ℝ)/1000 := by
  have hr : 2000 * (k.centralBinom:ℝ) ≤ (y:ℝ) * 4^k := by exact_mod_cast h
  unfold chordMoment
  rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hr]

theorem packet_overlap {m : ℕ} (hm : 127 ≤ m) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*(m+1))) :
    (𝔼 i ∈ range (2*(m+1)), ((c ζ i + s ζ i) / Real.sqrt 2)^20) ≤ (353/1000:ℝ) := by
  have hk : 2*10 < 2*(m+1) := by omega
  have h : 2000 * Nat.centralBinom 10 ≤ 353 * (4 ^ 10 : ℕ) := by
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.choose_eq_factorial_div_factorial (by decide)]
    decide +kernel
  have hi := expect_le_expect (s := range (2*(m+1))) (fun i _ =>
      rotated_bound (ζ^i) (by rw [norm_pow, hz.norm'_eq_one (by omega), one_pow]) 10)
  rw [expect_add_distrib, rotated_expect hz hk _ (by simp), rotated_expect hz hk _ (by simp)] at hi
  exact hi.trans (by simpa using chord_twice_le h)

theorem packet_max {m : ℕ} (hm : 127 ≤ m) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*(m+1))) :
    (𝔼 i ∈ range (2*(m+1)), (max (c ζ i) (s ζ i))^40) ≤ (251/1000:ℝ) := by
  have hk : 2*20 < 2*(m+1) := by omega
  have h : 2000 * Nat.centralBinom 20 ≤ 251 * (4 ^ 20 : ℕ) := by
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.choose_eq_factorial_div_factorial (by decide)]
    decide +kernel
  calc
    _ ≤ 𝔼 i ∈ range (2*(m+1)), ((c ζ i)^(2*20) + (s ζ i)^(2*20)) := by
      refine expect_le_expect fun i _ => ?_
      rcases le_total (c ζ i) (s ζ i) with hi|hi
      · rw [max_eq_right hi]
        exact le_add_of_nonneg_left (pow_nonneg (c_nonneg ζ i) _)
      · rw [max_eq_left hi]
        exact le_add_of_nonneg_right (pow_nonneg (s_nonneg ζ i) _)
    _ ≤ _ := by
      rw [expect_add_distrib, expect_c_even hz hk, expect_s_even hz hk]
      simpa using chord_twice_le h

private lemma chordMoment_base32 : 65 * chordMoment 32 ^ 2 ≤ (5 / 6 : ℝ)^2 := by
  have h : 65 * (Nat.centralBinom 32)^2 * 36 ≤ 25 * (4^32 : ℕ)^2 := by
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.choose_eq_factorial_div_factorial (by decide)]
    decide +kernel
  have hr : 65 * ((Nat.centralBinom 32 : ℝ))^2 * 36 ≤ 25 * (4^32 : ℝ)^2 := by
    exact_mod_cast h
  unfold chordMoment
  rw [div_pow, ← mul_div_assoc, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num at hr ⊢
  exact hr

private lemma chordMoment_le32 {k : ℕ} (hk : 32 ≤ k) :
    chordMoment k ≤ (5 / 6 : ℝ) / Real.sqrt (2*(k:ℝ)+1) := by
  have h : (2*(k:ℝ)+1) * chordMoment k^2 ≤ (5/6:ℝ)^2 := by
    induction k, hk using Nat.le_induction with
    | base => simpa only [Nat.cast_ofNat, show (2:ℝ)*32+1 = 65 by norm_num] using
        chordMoment_base32
    | succ k _ ih => exact (PosSplit.Hamming.chordMoment_mono k).trans ih
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]
  exact h

private lemma chord_even_refined {l m : ℕ} (hm : 127 ≤ m) (hl : m < l)
    (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i ≤ 1)
    (he : ∀ k : ℕ, 2*k < l → (𝔼 i ∈ range l, u i ^ (2*k)) = chordMoment k) :
    (𝔼 i ∈ range l, u i ^ m) ≤ (4/5:ℝ)/Real.sqrt m := by
  calc
    _ ≤ 𝔼 i ∈ range l, u i ^ (2*(m/2)) := expect_le_expect fun i _ =>
        pow_le_pow_of_le_one (hu i) (hu' i) (by omega)
    _ = _ := he _ (by omega)
    _ ≤ _ := (chordMoment_le (by omega : 48 ≤ m/2)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (Real.sqrt_le_sqrt (by exact_mod_cast (show m ≤ 2*(m/2)+1 by omega))))

private lemma mixed_refined {m k r : ℕ} (hm : 127 ≤ m) (hk : m ≤ 4*k+5) (hr : 8*r ≤ m) :
    4*(r:ℝ) * (3 * chordMoment (k+2) / ((2*(k:ℝ)+1) * (2*(k:ℝ)+3))) ≤
      (6/100:ℝ) / Real.sqrt m := by
  have hm' : (127:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hk' : (m:ℝ) ≤ 4*(k:ℝ)+5 := by exact_mod_cast hk
  have hr' : 8*(r:ℝ) ≤ (m:ℝ) := by exact_mod_cast hr
  have hs : Real.sqrt m ≤ 10/7 * Real.sqrt (2*((k+2:ℕ):ℝ)+1) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    push_cast
    linarith
  have hP : chordMoment (k+2) * Real.sqrt m ≤ 6/5 := by
    apply (mul_le_mul_of_nonneg_right (chordMoment_le32 (by omega : 32 ≤ k+2))
      (Real.sqrt_nonneg m)).trans
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [hs, Real.sqrt_nonneg (2*((k+2:ℕ):ℝ)+1)]
  have hD : (6/25:ℝ) * (m:ℝ)^2 ≤ (2*(k:ℝ)+1) * (2*(k:ℝ)+3) := by
    calc
      _ ≤ ((m:ℝ)/2-2)*((m:ℝ)/2) := by nlinarith
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  rw [le_div_iff₀ (by positivity), ← mul_div_assoc, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg r), hD, hr',
    (show 127*(m:ℝ) ≤ (m:ℝ)^2 by nlinarith), hm']

theorem packet_low {m : ℕ} (hm : 127 ≤ m) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*(m+1))) :
    (𝔼 i ∈ range (2*(m+1)), (c ζ i^m + s ζ i^m + 2*((m/8 : ℕ) : ℝ) *
      (s ζ i^4 * c ζ i^(m-4*(m/8)-2) + c ζ i^4 * s ζ i^(m-4*(m/8)-2)))) ≤
      (166/100:ℝ) / Real.sqrt m := by
  have hl : 0 < 2*(m+1) := by omega
  have hml : m < 2*(m+1) := by omega
  have hc := chord_even_refined hm hml (c ζ) (c_nonneg ζ) (c_le_one hz hl)
    (fun _ => expect_c_even hz)
  have hs := chord_even_refined hm hml (s ζ) (s_nonneg ζ) (s_le_one hz hl)
    (fun _ => expect_s_even hz)
  let k := (m-4*(m/8)-2)/2
  have hd : 2*k ≤ m-4*(m/8)-2 := by unfold k; omega
  have hkl : 2*(k+2) < 2*(m+1) := by unfold k; omega
  have hsc := PosSplit.Hamming.chord_mixed hd hkl (c ζ) (s ζ) (c_nonneg ζ) (c_le_one hz hl)
    (c_sq_add_s_sq hz hl) (fun _ => expect_c_even hz)
  have hcs := PosSplit.Hamming.chord_mixed hd hkl (s ζ) (c ζ) (s_nonneg ζ) (s_le_one hz hl)
    (fun i => by rw [add_comm]; exact c_sq_add_s_sq hz hl i) (fun _ => expect_s_even hz)
  have hmix := mul_le_mul_of_nonneg_left (add_le_add hsc hcs)
    (show (0:ℝ) ≤ 2*((m/8:ℕ):ℝ) by positivity)
  have hlim := mixed_refined hm (show m ≤ 4*k+5 by unfold k; omega)
    (show 8*(m/8) ≤ m by omega)
  simp only [expect_add_distrib, ← mul_expect]
  apply (add_le_add (add_le_add hc hs) hmix).trans
  rw [show (166/100:ℝ) / Real.sqrt m = 4/5 / Real.sqrt m + 4/5 / Real.sqrt m +
      6/100 / Real.sqrt m by ring]
  gcongr
  convert hlim using 1
  ring

end PosSplit.Hamming

end
