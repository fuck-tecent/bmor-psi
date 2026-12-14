import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ROrbitControl
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ROrbitDivisors
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RTableHeadBound
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RTailOrbit

/-! Short-shift estimates adapted from BlueLinnikSubpowerTripleVariance.MomentLarge
(Goldbach-Proofs, d602db3e9). -/

/- AliasMertens -/
section

/-! An explicit upper bound for products over large primes of restricted binary
order. We retain all prime powers in the logarithmic sum. This makes the
factorial identity exact before the integer parts are removed. -/

noncomputable section
namespace GBLin.Alias
open Finset
open scoped ArithmeticFunction.vonMangoldt

namespace Mertens

private theorem small_log {x : ℝ} (hx : 30000000 ≤ x) :
    Real.log x ≤ 0.01 * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hs : 5000 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx0.le]
    linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt x / 1000 by positivity)
  rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt hx0.le] at h
  have h10 : Real.log 1000 ≤ 7 := by
    rw [show (1000 : ℝ) = (2 * 5) ^ 3 by norm_num, Real.log_pow,
      Real.log_mul (by norm_num) (by norm_num)]
    norm_num
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  linarith

private theorem psi_error {x : ℝ} (hx : 30000000 ≤ x) :
    Chebyshev.psi x + Real.log x + 1 ≤ 1.45 * x := by
  have hx0 : 0 ≤ x := by linarith
  have hs := Real.sqrt_nonneg x
  have he := Real.sq_sqrt hx0
  have h := Chebyshev.psi_le (show 1 ≤ x by linarith)
  have h4 : Real.log 4 ≤ 1.4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have h1 : Real.sqrt x ≤ x := by nlinarith [sq_nonneg (Real.sqrt x - 1)]
  nlinarith [mul_le_mul_of_nonneg_right h4 hx0, small_log hx,
    mul_le_mul_of_nonneg_left (small_log hx) hs]

private def A (N : ℕ) := ∑ n ∈ Ioc 0 N, Λ n / (n : ℝ)

private theorem factorial_identity (N : ℕ) :
    ∑ n ∈ Ioc 0 N, Real.log n =
      ∑ n ∈ Ioc 0 N, Λ n * ((N / n : ℕ) : ℝ) := by
  simpa only [ArithmeticFunction.vonMangoldt_mul_zeta, ArithmeticFunction.log_apply]
    using ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum ArithmeticFunction.vonMangoldt N

private theorem first_lower {N : ℕ} (hN : 0 < N) : Real.log N - 1 ≤ A N := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sub, mul_one]
  refine (Real.le_sum_log_nat N).trans ?_
  rw [factorial_identity, A, mul_sum]
  apply sum_le_sum
  intro n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
  have h : ((N / n : ℕ) : ℝ) ≤ (N : ℝ) / n := by
    rw [le_div_iff₀ hn']
    exact_mod_cast Nat.div_mul_le_self N n
  exact (mul_le_mul_of_nonneg_left h ArithmeticFunction.vonMangoldt_nonneg).trans_eq
    (by ring)

private theorem first_upper {N : ℕ} (hN : 30000000 ≤ N) :
    A N ≤ Real.log N + 0.45 := by
  have hs : (30000000 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < N := by linarith
  have hl := Real.sum_log_le (show (1 : ℝ) ≤ N by linarith)
  rw [Nat.floor_natCast] at hl
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ (∑ n ∈ Ioc 0 N, Real.log n) + Chebyshev.psi N := by
      rw [factorial_identity, Chebyshev.psi, Nat.floor_natCast, ← sum_add_distrib, A, mul_sum]
      apply sum_le_sum
      intro n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
      have h : (N : ℝ) / n ≤ ((N / n : ℕ) : ℝ) + 1 := by
        rw [div_le_iff₀ hn', add_mul, one_mul]
        exact_mod_cast (Nat.lt_div_mul_add (a := N) (mem_Ioc.mp hn).1).le
      calc
        _ = Λ n * ((N : ℝ) / n) := by ring
        _ ≤ Λ n * (((N / n : ℕ) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left h ArithmeticFunction.vonMangoldt_nonneg
        _ = _ := by ring
    _ ≤ _ := by linarith [psi_error hs]


/-- The unused part of the first logarithmic bound. Keeping it in the
induction allows a direct discrete summation by parts. -/
private def gap (P N : ℕ) : ℝ :=
  1.45 + Real.log N - Real.log P - (A N - A P)

private theorem gap_nonneg {P N : ℕ} (hP : 30000000 ≤ P) (hN : P ≤ N) :
    0 ≤ gap P N := by
  unfold gap
  linarith [first_lower (N := P) (by omega), first_upper (hP.trans hN)]

private theorem log_increment {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b-a)/b ≤ Real.log b - Real.log a := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  rw [sub_div, div_self hb.ne']
  linarith

private theorem second_bound {P N : ℕ} (hP : 30000000 ≤ P) (hN : P ≤ N) :
    (∑ n ∈ Ioc P N, (Λ n / (n : ℝ)) / Real.log n) + gap P N / Real.log N ≤
      Real.log (Real.log N) - Real.log (Real.log P) + 1.45 / Real.log P := by
  induction N, hN using Nat.le_induction with
  | base => simp [gap]
  | succ N hn ih =>
    have hp : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hlog : 0 < Real.log N := Real.log_pos hp
    have hlog' : Real.log N ≤ Real.log (↑(N+1 : ℕ)) :=
      Real.log_le_log (by linarith) (by simp)
    have hstep := log_increment hlog (hlog.trans_le hlog')
    have hd := div_le_div_of_nonneg_left (gap_nonneg hP hn) hlog hlog'
    have hg : gap P (N + 1) = gap P N + (Real.log (↑(N+1 : ℕ)) - Real.log N) -
        Λ (N+1) / (↑(N+1 : ℕ) : ℝ) := by
      unfold gap A
      rw [sum_Ioc_succ_top (Nat.zero_le N)]
      ring
    rw [sum_Ioc_succ_top hn, add_assoc, ← add_div, hg, add_sub_cancel, add_div]
    linarith

private theorem reciprocal_bound {P N : ℕ} (hP : 30000000 ≤ P) (hN : P ≤ N)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ P < p ∧ p ≤ N) :
    (∑ p ∈ S, 1 / (p : ℝ)) ≤
      Real.log (Real.log N) - Real.log (Real.log P) + 1.45 / Real.log P := by
  have hsub : S ⊆ Ioc P N := fun p hp => mem_Ioc.mpr (hS p hp).2
  calc
    _ = ∑ p ∈ S, (Λ p / (p : ℝ)) / Real.log p := by
      apply sum_congr rfl
      intro p hp
      have h := (hS p hp).1
      have hp' : 0 < Real.log p := Real.log_pos (by exact_mod_cast h.one_lt)
      rw [ArithmeticFunction.vonMangoldt_apply_prime h, div_right_comm, div_self hp'.ne']
    _ ≤ ∑ p ∈ Ioc P N, (Λ p / (p : ℝ)) / Real.log p := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      exact fun p _ _ => div_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (Nat.cast_nonneg p)) (Real.log_natCast_nonneg p)
    _ ≤ _ := (le_add_of_nonneg_right (div_nonneg (gap_nonneg hP hN)
      (Real.log_natCast_nonneg N))).trans (second_bound hP hN)


private def extra (p : ℕ) : ℝ := 3 / ((p : ℝ) - 1) - 3 / (p : ℝ)

private theorem extra_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ extra p := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp
  unfold extra
  exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith))

private theorem weight_le {p : ℕ} (hp : p.Prime) :
    tailWeight p ≤ 1 / (p : ℝ) + extra p := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp' : (0 : ℝ) < p := by linarith
  have h1 : 0 < (p : ℝ) - 1 := by linarith
  rw [tailWeight, Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one, extra]
  field_simp
  linarith

private theorem extra_sum {P N : ℕ} (hN : P ≤ N) :
    (∑ p ∈ Ioc P N, extra p) = 3 / (P : ℝ) - 3 / (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [sum_Ioc_succ_top hN, ih, extra, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    ring

private theorem weight_sum {P : ℕ} (hP : 30000000 ≤ P) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ P < p) :
    (∑ p ∈ S, tailWeight p) ≤ (∑ p ∈ S, 1 / (p : ℝ)) + 3 / (P : ℝ) := by
  let N := P + ∑ p ∈ S, p
  have hN : P ≤ N := Nat.le_add_right _ _
  have hsub : S ⊆ Ioc P N := by
    intro p hp
    have h : p ≤ ∑ n ∈ S, n := single_le_sum (f := fun n : ℕ => n) (fun n _ => Nat.zero_le n) hp
    exact mem_Ioc.mpr ⟨(hS p hp).2, h.trans (Nat.le_add_left _ _)⟩
  calc
    _ ≤ ∑ p ∈ S, (1 / (p : ℝ) + extra p) := sum_le_sum fun p hp => weight_le (hS p hp).1
    _ = (∑ p ∈ S, 1 / (p : ℝ)) + ∑ p ∈ S, extra p := sum_add_distrib
    _ ≤ _ := by
      apply add_le_add_right
      refine (sum_le_sum_of_subset_of_nonneg hsub ?_).trans ?_
      · intro p hp _
        have := (mem_Ioc.mp hp).1
        exact extra_nonneg (by omega)
      rw [extra_sum hN]
      exact sub_le_self _ (by positivity)

private theorem log_cut : 17.2 ≤ Real.log 30000000 := by
  rw [show (30000000 : ℝ) = 3 * (2 * 5) ^ 7 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow,
    Real.log_mul (by norm_num) (by norm_num)]
  norm_num
  linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]

private theorem log_start {x : ℝ} (hx : 150000 ≤ x) : 11 ≤ Real.log x := by
  have h : (2 : ℝ)^16 ≤ x := by linarith
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at hl
  norm_num at hl
  linarith [Real.log_two_gt_d9]

private theorem small_primes {x : ℝ} (hx : 150000 ≤ x) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ 30000000 < p ∧ (p : ℝ) ≤ x^2) :
    (∑ p ∈ S, 1 / (p : ℝ)) ≤
      Real.log (2 * Real.log x) - Real.log 17.2 + 0.085 := by
  have hn : 30000000 ≤ ⌊x^2⌋₊ := by
    rw [Nat.le_floor_iff (sq_nonneg x)]
    norm_num
    nlinarith
  have hm : (30000000 : ℝ) ≤ ⌊x^2⌋₊ := by exact_mod_cast hn
  have hl : Real.log (↑⌊x^2⌋₊) ≤ 2 * Real.log x := by
    have h := Real.log_le_log (show (0 : ℝ) < ⌊x^2⌋₊ by linarith)
      (Nat.floor_le (sq_nonneg x))
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have hge : 0 < Real.log (↑⌊x^2⌋₊) := Real.log_pos (by linarith)
  have hS' : ∀ p ∈ S, p.Prime ∧ 30000000 < p ∧ p ≤ ⌊x^2⌋₊ :=
    fun p hp => ⟨(hS p hp).1, (hS p hp).2.1, Nat.le_floor (hS p hp).2.2⟩
  refine (reciprocal_bound (le_refl 30000000) hn hS').trans ?_
  push_cast
  have h := log_cut
  have he : 1.45 / Real.log 30000000 ≤ 0.085 := by
    rw [div_le_iff₀ (by linarith : 0 < Real.log 30000000)]
    linarith
  exact add_le_add (sub_le_sub (Real.log_le_log hge hl)
    (Real.log_le_log (by norm_num) h)) he


private theorem order_dvd_pow_sub {p : ℕ} :
    p ∣ 2 ^ tailOrder p - 1 := by
  have hmod : 1 ≡ 2 ^ tailOrder p [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact (pow_orderOf_eq_one (2 : ZMod p)).symm
  exact (Nat.modEq_iff_dvd' (show 1 ≤ 2 ^ tailOrder p from one_le_pow₀ (by norm_num))).mp hmod

/-- Every prime involved occurs in one of the positive integers
  2^i - 1. Distinctness is necessary to take the product. -/
private theorem order_product {N : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ tailOrder p ≤ N) :
    (∏ p ∈ S, p) ≤ 2 ^ (∑ i ∈ Ioc 0 N, i) := by
  have hd : (∏ p ∈ S, p) ∣ ∏ i ∈ Ioc 0 N, (2 ^ i - 1 : ℕ) := by
    apply prod_primes_dvd _ (fun p hp => (hS p hp).1.prime)
    intro p hp
    obtain ⟨hpr, hpt, hn⟩ := hS p hp
    have hpos := tailOrder_pos (hpr.odd_of_ne_two hpt.ne')
    exact dvd_trans order_dvd_pow_sub (dvd_prod_of_mem _ (mem_Ioc.mpr ⟨hpos, hn⟩))
  have hpos : 0 < ∏ i ∈ Ioc 0 N, (2 ^ i - 1 : ℕ) := by
    refine prod_pos (fun i hi => ?_)
    exact Nat.sub_pos_of_lt (one_lt_pow₀ (by norm_num) (mem_Ioc.mp hi).1.ne')
  refine (Nat.le_of_dvd hpos hd).trans ?_
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod fun _ _ => Nat.sub_le _ _

private theorem triangle (N : ℕ) :
    2 * ((∑ i ∈ Ioc 0 N, i : ℕ) : ℝ) = (N : ℝ) * (N + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n), Nat.cast_add, mul_add, ih, Nat.cast_succ]
    ring

private theorem order_log_sum {x : ℝ} (hx : 150000 ≤ x) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ 30000000 < p ∧ (tailOrder p : ℝ) ≤ x) :
    (∑ p ∈ S, Real.log p) ≤ 0.35 * x^2 := by
  have hp : ∀ p ∈ S, (0 : ℝ) < p := fun p hin => Nat.cast_pos.mpr (hS p hin).1.pos
  have hS' : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ tailOrder p ≤ ⌊x⌋₊ := by
    intro p hin
    obtain ⟨hpr, hpt, ho⟩ := hS p hin
    exact ⟨hpr, by omega, Nat.le_floor ho⟩
  have h : (∏ p ∈ S, (p : ℝ)) ≤ 2 ^ (∑ i ∈ Ioc 0 ⌊x⌋₊, i) := by
    rw [← Nat.cast_prod]
    exact_mod_cast order_product hS'
  have hl := Real.log_le_log (prod_pos hp) h
  rw [Real.log_prod (fun p hin => (hp p hin).ne'), Real.log_pow] at hl
  have hc := Nat.floor_le (show 0 ≤ x by linarith)
  have ht : 2 * ((∑ i ∈ Ioc 0 ⌊x⌋₊, i : ℕ) : ℝ) ≤ x * (x + 1) := by
    rw [triangle]
    gcongr
  calc
    _ ≤ _ := hl
    _ ≤ (x * (x + 1) / 2) * 0.694 := by
      exact mul_le_mul (by linarith) (by linarith [Real.log_two_lt_d9])
        (Real.log_nonneg (by norm_num)) (by nlinarith)
    _ ≤ _ := by nlinarith

private theorem large_primes {x : ℝ} (hx : 150000 ≤ x) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ 30000000 < p ∧ (tailOrder p : ℝ) ≤ x)
    (hb : ∀ p ∈ S, x^2 < (p : ℝ)) :
    (∑ p ∈ S, 1 / (p : ℝ)) ≤ 0.016 := by
  have hx0 : 0 < x := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 22 * x^2 by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ S, Real.log p := by
      apply sum_le_sum
      intro p hp
      have h := hb p hp
      have hlog := Real.log_le_log (by positivity) h.le
      rw [Real.log_pow] at hlog
      norm_num at hlog
      have hp' : (0 : ℝ) < p := (sq_pos_of_pos hx0).trans h
      rw [← mul_div_assoc, mul_one, div_le_iff₀ hp']
      nlinarith [log_start hx]
    _ ≤ _ := order_log_sum hx hS
    _ ≤ _ := by nlinarith [sq_nonneg x]

private theorem final_log {y : ℝ} (hy : 0 < y) :
    Real.log (2 * y) - Real.log 17.2 + 0.102 ≤ Real.log (0.13024 * y) := by
  have h : 0.102 ≤ Real.log (0.13024 * 17.2 / 2) := by
    have h0 := log_increment (a := 1) (b := 0.13024 * 17.2 / 2) (by norm_num) (by norm_num)
    rw [Real.log_one, sub_zero] at h0
    exact le_trans (by norm_num) h0
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)] at h
  rw [Real.log_mul (by norm_num) hy.ne', Real.log_mul (by norm_num) hy.ne']
  linarith

end Mertens

open Mertens in
theorem tail_prod_large (x : ℝ) (hx : 150000 ≤ x) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ 30000000 < p ∧ (tailOrder p : ℝ) ≤ x) :
    (∏ p ∈ S, (1 + tailWeight p)) ≤ 0.13024 * Real.log x := by
  have hp : ∀ p ∈ S, 0 < 1 + tailWeight p :=
    fun p _ => add_pos_of_pos_of_nonneg zero_lt_one (tailWeight_nonneg p)
  have hl : 0 < Real.log x := by linarith [log_start hx]
  rw [← Real.log_le_log_iff (prod_pos hp) (by positivity),
    Real.log_prod (fun p hin => (hp p hin).ne')]
  calc
    _ ≤ ∑ p ∈ S, tailWeight p := by
      apply sum_le_sum
      intro p hin
      linarith [Real.log_le_sub_one_of_pos (hp p hin)]
    _ ≤ (∑ p ∈ S, 1 / (p : ℝ)) + 3 / (30000000 : ℝ) := by
      simpa only [Nat.cast_ofNat] using weight_sum (le_refl 30000000) (S := S)
        (fun p hin => ⟨(hS p hin).1, (hS p hin).2.1⟩)
    _ ≤ Real.log (2 * Real.log x) - Real.log 17.2 + 0.102 := by
      rw [← sum_filter_add_sum_filter_not S (fun p => (p : ℝ) ≤ x^2)]
      have hs := small_primes hx (S := S.filter (fun p => (p : ℝ) ≤ x^2)) (by
        intro p hin
        obtain ⟨hpS, hle⟩ := mem_filter.mp hin
        exact ⟨(hS p hpS).1, (hS p hpS).2.1, hle⟩)
      have hb := large_primes hx (S := S.filter (fun p => ¬ (p : ℝ) ≤ x^2))
        (fun p hin => hS p (mem_filter.mp hin).1) (fun _ hin => lt_of_not_ge (mem_filter.mp hin).2)
      linarith
    _ ≤ _ := final_log hl

end GBLin.Alias

end

end

/- AliasK11Euler -/
section

/-!
Separating primes above the tabulation cutoff, for both of the positive
weights. The small part keeps its order constraint. The large part is
bounded by the Euler product over the union of all its prime factors.
-/

noncomputable section
namespace GBLin.Alias
open Finset

def kH (q : ℕ) : ℝ := 1 / (q.totient:ℝ)
def kHead (T : ℕ) : Finset ℕ := knownQ.filter (fun q => tailOrder q ≤ T)

theorem kH_nonneg (q : ℕ) : 0 ≤ kH q := by unfold kH; positivity

theorem kH_mul {a b : ℕ} (h : a.Coprime b) : kH (a*b) = kH a * kH b := by
  rw [kH, kH, kH, Nat.totient_mul h, Nat.cast_mul, div_mul_div_comm, one_mul]

theorem kH_le (q : ℕ) : kH q ≤ tailWeight q := by
  rcases eq_or_ne q 0 with rfl | h
  · simp [kH, tailWeight]
  have ht : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero h)
  have hq : (q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  rw [kH, tailWeight]
  field_simp
  exact hq

theorem kHead_A (T : ℕ) :
    ∑ q ∈ kHead T, tailWeight q = ∑ n ∈ Icc 1 T, A n := by
  simp only [kHead, A, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  have hh := tailOrder_pos (mem_knownQ.mp hq).1
  simp [sum_ite_eq, Nat.one_le_iff_ne_zero.mpr hh.ne']

private theorem prod_weight {f : ℕ → ℝ} (h1 : f 1 = 1)
    (hm : ∀ {a b : ℕ}, a.Coprime b → f (a*b) = f a * f b)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) : f (∏ p ∈ s, p) = ∏ p ∈ s, f p := by
  induction s using Finset.induction_on with
  | empty => simpa using h1
  | @insert p s hp ih =>
    have hs' (r) (hr : r ∈ s) := hs r (mem_insert_of_mem hr)
    have hc : p.Coprime (∏ r ∈ s, r) := Nat.Coprime.prod_right fun r hr =>
      (Nat.coprime_primes (hs p (mem_insert_self _ _)) (hs' r hr)).mpr
        fun h => hp (h ▸ hr)
    rw [prod_insert hp, prod_insert hp, hm hc, ih hs']

theorem known_euler {f : ℕ → ℝ} (h1 : f 1 = 1)
    (hm : ∀ {a b : ℕ}, a.Coprime b → f (a*b) = f a * f b) :
    ∑ q ∈ knownQ, f q = ∏ p ∈ knownPrimes, (1 + f p) := by
  rw [prod_one_add]
  symm
  have hp {s : Finset ℕ} (hs : s ∈ knownPrimes.powerset) :
      ∀ p ∈ s, p.Prime := fun _ h => (mem_knownPrimes.mp (mem_powerset.mp hs h)).2.1
  refine sum_nbij (fun s => ∏ p ∈ s, p) ?_ ?_ ?_ fun s hs => (prod_weight h1 hm s (hp hs)).symm
  · intro s hs
    refine Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hs),?_⟩
    exact (prod_ne_zero_iff.mpr fun _ hx => (mem_knownPrimes.mp hx).2.1.ne_zero)
  · intro s hs t ht he
    have h := congrArg Nat.primeFactors he
    rwa [Nat.primeFactors_prod (hp hs), Nat.primeFactors_prod (hp ht)] at h
  · intro q hq
    obtain ⟨ho,hs,hk⟩ := mem_knownQ.mp hq
    refine ⟨q.primeFactors, mem_powerset.mpr ?_, Nat.prod_primeFactors_of_squarefree hs⟩
    intro p hp
    exact mem_knownPrimes.mpr ⟨hk _ hp, Nat.prime_of_mem_primeFactors hp,
      Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors hp)⟩

private def kPair (q : ℕ) : ℕ × Finset ℕ :=
  (∏ p ∈ q.primeFactors.filter (fun p => p ≤ 30000000), p,
    q.primeFactors.filter (fun p => ¬p ≤ 30000000))

private theorem kPair_eq {q : ℕ} (hs : Squarefree q) :
    (kPair q).1 * ∏ p ∈ (kPair q).2, p = q :=
  (prod_filter_mul_prod_filter_not q.primeFactors (fun p => p ≤ 30000000) id).trans
    (Nat.prod_primeFactors_of_squarefree hs)

private theorem kPair_mem {q : ℕ} (ho : Odd q) (hs : Squarefree q) :
    (kPair q).1 ∈ knownQ := by
  have hd : (kPair q).1 ∣ q := ⟨_,(kPair_eq hs).symm⟩
  refine mem_knownQ.mpr ⟨Odd.of_dvd_nat ho hd, hs.squarefree_of_dvd hd, ?_⟩
  intro p hp
  dsimp only [kPair] at hp
  rw [Nat.primeFactors_prod (fun _ h => Nat.prime_of_mem_primeFactors
    (mem_filter.mp h).1)] at hp
  exact (mem_filter.mp hp).2

private theorem kPair_weight {f : ℕ → ℝ} (h1 : f 1 = 1)
    (hm : ∀ {a b : ℕ}, a.Coprime b → f (a*b) = f a * f b)
    {q : ℕ} (hs : Squarefree q) :
    f q = f (kPair q).1 * ∏ p ∈ (kPair q).2, f p := by
  have h := prod_weight h1 hm q.primeFactors fun _ h => Nat.prime_of_mem_primeFactors h
  rw [Nat.prod_primeFactors_of_squarefree hs] at h
  dsimp only [kPair]
  rw [h, prod_weight h1 hm _ (fun _ h => Nat.prime_of_mem_primeFactors (mem_filter.mp h).1),
    prod_filter_mul_prod_filter_not]

theorem k11_euler {f : ℕ → ℝ} (h1 : f 1 = 1)
    (hm : ∀ {a b : ℕ}, a.Coprime b → f (a*b) = f a * f b)
    (hf : ∀ q, 0 ≤ f q) (hw : ∀ q, f q ≤ tailWeight q)
    (x : ℝ) (hx : 150000 ≤ x) (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ Squarefree q)
    (ht : ∀ q ∈ S, (tailOrder q:ℝ) ≤ x)
    (R : Finset ℕ) (hR : ∀ a ∈ knownQ, (tailOrder a:ℝ) ≤ x → a ∈ R) :
    ∑ q ∈ S, f q ≤ (∑ q ∈ R, f q) * (0.13024 * Real.log x) := by
  let P := S.biUnion fun q => (kPair q).2
  have hP : ∀ p ∈ P, Nat.Prime p ∧ 30000000 < p ∧ (tailOrder p:ℝ) ≤ x := by
    intro p hp
    obtain ⟨q,hq,hp⟩ := mem_biUnion.mp hp
    obtain ⟨hfp,hp'⟩ := mem_filter.mp hp
    have hd := tailOrder_dvd (Nat.dvd_of_mem_primeFactors hfp)
    exact ⟨Nat.prime_of_mem_primeFactors hfp, lt_of_not_ge hp',
      (Nat.cast_le.mpr (Nat.le_of_dvd (tailOrder_pos (hS q hq).1) hd)).trans (ht q hq)⟩
  have hi : Set.InjOn kPair ↑S := by
    intro q hq r hr he
    have h1 := kPair_eq (hS q hq).2
    have h2 := kPair_eq (hS r hr).2
    rwa [he, h2, eq_comm] at h1
  have hsub : S.image kPair ⊆ R ×ˢ P.powerset := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    obtain ⟨ho,hs⟩ := hS q hq
    have hd : (kPair q).1 ∣ q := ⟨_,(kPair_eq hs).symm⟩
    refine mem_product.mpr ⟨hR _ (kPair_mem ho hs) ?_,mem_powerset.mpr ?_⟩
    · exact (Nat.cast_le.mpr (Nat.le_of_dvd (tailOrder_pos ho) (tailOrder_dvd hd))).trans (ht q hq)
    · exact fun _ hp => mem_biUnion.mpr ⟨q,hq,hp⟩
  let F (z : ℕ × Finset ℕ) : ℝ := f z.1 * ∏ p ∈ z.2, f p
  calc
    _ = ∑ z ∈ S.image kPair, F z := by
      rw [sum_image hi]
      exact sum_congr rfl fun q hq => kPair_weight h1 hm (hS q hq).2
    _ ≤ ∑ z ∈ R ×ˢ P.powerset, F z :=
      sum_le_sum_of_subset_of_nonneg hsub fun z _ _ =>
        mul_nonneg (hf _) (prod_nonneg fun _ _ => hf _)
    _ = (∑ q ∈ R, f q) * ∏ p ∈ P, (1 + f p) := by
      rw [sum_product, sum_mul, prod_one_add]
      exact sum_congr rfl fun _ _ => (mul_sum P.powerset (fun s => ∏ p ∈ s, f p) (f _)).symm
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (tail_prod_large x hx P hP))
        (sum_nonneg fun _ _ => hf _)
      exact prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (hf p))
        (fun p _ => add_le_add_right (hw p) _)

end GBLin.Alias

end

end

/- AliasK11Small -/
section

/-!
Use the complete divisor orbit of 15 to avoid a second order table.
Attaching divisors of 15 raises the order by a factor of at most four.
On the resulting union of disjoint orbits the harmonic weight costs
at most 40 / 49 times the first-moment weight.
-/

noncomputable section
namespace GBLin.Alias
open Finset

section
variable (K : Finset ℕ)
private def base : Finset ℕ :=
  K.filter (fun a => a.Coprime 15)

private def orbit : Finset ℕ :=
  ((base K) ×ˢ (15:ℕ).divisors).image (fun z => z.1 * z.2)

private theorem div15 {r : ℕ} (hr : r ∈ (15:ℕ).divisors) : r ∣ 15 :=
  (Nat.mem_divisors.mp hr).1

private theorem orbit_inj :
    Set.InjOn (fun z : ℕ × ℕ => z.1 * z.2) ↑((base K) ×ˢ (15:ℕ).divisors) := by
  have aux (a r : ℕ) (ha : a ∈ (base K)) (hr : r ∈ (15:ℕ).divisors) :
      (a * r).gcd 15 = r := by
    rw [(mem_filter.mp ha).2.gcd_mul_left_cancel r, Nat.gcd_eq_left (div15 hr)]
  rintro ⟨a,r⟩ h₁ ⟨b,s⟩ h₂ he
  simp only [mem_coe, mem_product] at h₁ h₂
  have ha := h₁.1
  have hr := h₁.2
  have hb := h₂.1
  have hs := h₂.2
  change a*r = b*s at he
  have hrs : r = s := (aux a r ha hr).symm.trans ((congrArg (fun x : ℕ => x.gcd 15) he).trans
    (aux b s hb hs))
  subst s
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mem_divisors hr) he) rfl

private theorem orbit_subset (hK : ∀ q, q ∈ K ↔ (Odd q ∧ Squarefree q ∧ tailKnown q) ∧ tailOrder q ≤ 37500) : (orbit K) ⊆ kHead 150000 := by
  intro n hn
  simp only [orbit, mem_image] at hn
  rcases hn with ⟨⟨a,r⟩,hz,rfl⟩
  rw [mem_product, base, mem_filter, hK] at hz
  rcases hz with ⟨⟨⟨⟨ho,hs,hk⟩,ht⟩,hcop⟩,hr⟩
  have hd := div15 hr
  have hc := Nat.Coprime.coprime_dvd_right hd hcop
  have hor : Odd r := Odd.of_dvd_nat (by decide : Odd 15) hd
  have hsr : Squarefree r := Squarefree.squarefree_of_dvd hd ((Nat.squarefree_mul (by decide : Nat.Coprime 3 5)).mpr ⟨(by decide : Nat.Prime 3).squarefree,(by decide : Nat.Prime 5).squarefree⟩)
  refine mem_filter.mpr ⟨mem_knownQ.mpr ⟨ho.mul hor, (Nat.squarefree_mul hc).mpr ⟨hs,hsr⟩,?_⟩,?_⟩
  · intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    rcases hpr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with h | h
    · exact hk _ (Nat.mem_primeFactors.mpr ⟨hpr,h,ho.pos.ne'⟩)
    · exact (Nat.le_of_dvd (by decide : 0 < 15) (dvd_trans h hd)).trans (by decide)
  · change tailOrder (a*r) ≤ 150000
    have h4 : tailOrder r ∣ 4 := (tailOrder_dvd_iff _ _).mpr hd
    rw [tailOrder_mul hc]
    exact (Nat.le_of_dvd (Nat.mul_pos (tailOrder_pos ho) (tailOrder_pos hor))
      (Nat.lcm_dvd_mul _ _)).trans (Nat.mul_le_mul ht (Nat.le_of_dvd (by decide) h4))

private theorem subset_orbit (hK : ∀ q, q ∈ K ↔ (Odd q ∧ Squarefree q ∧ tailKnown q) ∧ tailOrder q ≤ 37500) : K ⊆ (orbit K) := by
  intro q hq
  rw [hK] at hq
  rcases hq with ⟨⟨ho,hs,hk⟩,ht⟩
  let r := Nat.gcd q 15
  let a := q / r
  have hd : r ∣ q := Nat.gcd_dvd_left _ _
  have hr : r ∣ 15 := Nat.gcd_dvd_right _ _
  have he : a*r = q := Nat.div_mul_cancel hd
  have ha : a ∣ q := ⟨r,he.symm⟩
  have hc : a.Coprime r := Nat.coprime_of_squarefree_mul (he.symm ▸ hs : Squarefree (a*r))
  have hag : a.Coprime 15 := by
    have hdiv : a.gcd 15 ∣ r :=
      Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) ha) (Nat.gcd_dvd_right _ _)
    have hh : a.gcd 15 ∣ a.gcd r := Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hdiv
    rw [hc.gcd_eq_one] at hh
    exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one hh)
  refine mem_image.mpr ⟨(a,r),mem_product.mpr ⟨?_,Nat.mem_divisors.mpr ⟨hr,by decide⟩⟩,he⟩
  refine mem_filter.mpr ⟨(hK _).mpr ⟨⟨Odd.of_dvd_nat ho ha,
    hs.squarefree_of_dvd ha,fun p hp => hk p (Nat.primeFactors_mono ha ho.pos.ne' hp)⟩,?_⟩,hag⟩
  exact (Nat.le_of_dvd (tailOrder_pos ho) (tailOrder_dvd ha)).trans ht

private theorem orbit_sum {f : ℕ → ℝ}
    (hm : ∀ {a b : ℕ}, a.Coprime b → f (a*b) = f a * f b) :
    ∑ q ∈ orbit K, f q = (∑ a ∈ (base K), f a) * ∑ r ∈ (15:ℕ).divisors, f r := by
  rw [orbit, sum_image (orbit_inj K), sum_product, sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum]
  exact sum_congr rfl fun r hr => hm (Nat.Coprime.coprime_dvd_right (div15 hr)
    (mem_filter.mp ha).2)

end
private theorem sums15 :
    (∑ r ∈ (15:ℕ).divisors, kH r) = 15/8 ∧
    (∑ r ∈ (15:ℕ).divisors, tailWeight r) = 147/64 := by
  rw [show (15:ℕ).divisors = {1,3,5,15} by decide]
  norm_num [kH, tailWeight, show Nat.totient 1 = 1 by decide, show Nat.totient 3 = 2 by decide,
    show Nat.totient 5 = 4 by decide, show Nat.totient 15 = 8 by decide]

theorem k11_small_cost (hA : ∑ n ∈ Icc 1 150000, A n ≤ 10.88)
    (hB : 9.83 ≤ ∑ n ∈ Icc 1 37500, A n) :
    (∑ q ∈ kHead 150000, kH q) ≤ 9.08 := by
  rw [← kHead_A] at hA hB
  have hK (q : ℕ) : q ∈ kHead 37500 ↔ (Odd q ∧ Squarefree q ∧ tailKnown q) ∧ tailOrder q ≤ 37500 := by
    rw [kHead, mem_filter, mem_knownQ]
  have hsub := hB.trans (sum_le_sum_of_subset_of_nonneg (subset_orbit _ hK)
    (fun _ _ _ => tailWeight_nonneg _))
  have hdiff := sum_le_sum_of_subset_of_nonneg (f := fun q => tailWeight q - kH q)
    (orbit_subset _ hK) (fun _ _ _ => sub_nonneg.mpr (kH_le _))
  rw [sum_sub_distrib, sum_sub_distrib] at hdiff
  have hk := sum_le_sum (s := base (kHead 37500)) (fun q _ => kH_le q)
  rw [orbit_sum _ tailWeight_mul, sums15.2] at hsub hdiff
  rw [orbit_sum _ kH_mul, sums15.1] at hdiff
  linarith only [hA, hsub, hdiff, hk]

end GBLin.Alias

end

end

/- AliasK11Abel -/
section

/-!
Finite Abel summation on the logarithmic scale. The remainder at the last
support point is retained through the induction. Its monotonicity needs
only the supporting line to the exponential at the origin.
-/

namespace GBLin.Alias
open Finset
noncomputable section

private theorem rem_le {A B M x y s : ℝ} (hs : 0 < s) (hB : 0 ≤ B)
    (hxy : x ≤ y) (hx : M ≤ A + B*x) :
    (A + B*y - M + B/s) * Real.exp (-s*y) ≤
    (A + B*x - M + B/s) * Real.exp (-s*x) := by
  have hh : 0 ≤ A + B*x - M := sub_nonneg.mpr hx
  have hc : 0 ≤ A + B*x - M + B/s := add_nonneg hh (by positivity)
  have hk := mul_nonneg hh (mul_nonneg hs.le (sub_nonneg.mpr hxy))
  calc
    _ ≤ (A + B*x - M + B/s) * (s*(y-x)+1) * Real.exp (-s*y) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      have he : B/s*s = B := div_mul_cancel₀ B hs.ne'
      nlinarith only [hk, congrArg (fun z => z * (y-x)) he]
    _ ≤ (A + B*x - M + B/s) * Real.exp (s*(y-x)) * Real.exp (-s*y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hc)
        (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add, show s*(y-x)+ -s*y = -s*x by ring]

private theorem exp_sum_remainder (S : Finset ℕ) (f u : ℕ → ℝ) {A B s : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 < s) (hf : ∀ i, 0 ≤ f i)
    (hu : ∀ i ∈ S, 0 ≤ u i)
    (hb : ∀ y : ℝ, 0 ≤ y → (∑ i ∈ S.filter (fun i => u i ≤ y), f i) ≤ A + B*y)
    (y : ℝ) (hy : 0 ≤ y) (hm : ∀ i ∈ S, u i ≤ y) :
    (∑ i ∈ S, f i * Real.exp (-s*u i)) + (A + B*y - ∑ i ∈ S, f i + B/s) * Real.exp (-s*y)
      ≤ A + B/s := by
  induction S using Finset.strongInductionOn generalizing y with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · have aux := rem_le (M := 0) (A := A) hs hB hy (by simpa using hA)
      simpa using aux
    obtain ⟨j,hj,hjmax⟩ := S.exists_max_image u hne
    have hj0 := hu j hj
    have hm' := hb (u j) hj0
    rw [filter_true_of_mem hjmax] at hm'
    have ha := ih (S.erase j) (erase_ssubset hj) (fun i hi => hu i (mem_of_mem_erase hi))
      (fun z hz => le_trans (sum_le_sum_of_subset_of_nonneg
        (filter_subset_filter _ (erase_subset j S)) (fun i _ _ => hf i)) (hb z hz))
      (u j) hj0 (fun i hi => hjmax i (mem_of_mem_erase hi))
    have hc := rem_le hs hB (hm j hj) hm'
    refine le_trans (add_le_add_right hc _) ?_
    rw [← add_sum_erase _ _ hj, ← add_sum_erase S f hj]
    linarith only [ha]

theorem alias_exp_sum (S : Finset ℕ) (f u : ℕ → ℝ) {A B s : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 < s) (hf : ∀ i, 0 ≤ f i)
    (hu : ∀ i ∈ S, 0 ≤ u i)
    (hb : ∀ y : ℝ, 0 ≤ y → (∑ i ∈ S.filter (fun i => u i ≤ y), f i) ≤ A + B*y) :
    (∑ i ∈ S, f i * Real.exp (-s*u i)) ≤ A + B/s := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [sum_empty]
    positivity
  obtain ⟨j,hj,hmax⟩ := S.exists_max_image u hne
  have h := exp_sum_remainder S f u hA hB hs hf hu hb (u j) (hu j hj) hmax
  have hm := hb (u j) (hu j hj)
  rw [filter_true_of_mem hmax] at hm
  exact (le_add_of_nonneg_right (mul_nonneg (add_nonneg (sub_nonneg.mpr hm)
    (div_nonneg hB hs.le)) (Real.exp_pos _).le)).trans h

def aliasHeight (q : ℕ) : ℝ := max 0 (Real.log ((tailOrder q : ℝ) / 150000))

theorem aliasHeight_nonneg (q : ℕ) : 0 ≤ aliasHeight q := le_max_left _ _

theorem aliasHeight_le {q : ℕ} {y : ℝ} (ho : Odd q) (hy : aliasHeight q ≤ y) :
    (tailOrder q:ℝ) ≤ 150000 * Real.exp y := by
  have hh : (0:ℝ) < tailOrder q := by exact_mod_cast tailOrder_pos ho
  have h := Real.exp_le_exp.mpr ((le_max_right _ _).trans hy)
  rw [Real.exp_log (by positivity)] at h
  linarith

theorem aliasHeight_discount {q : ℕ} (s : ℝ) (h : 150000 < tailOrder q) :
    Real.exp (-s * aliasHeight q) =
      ((tailOrder q:ℝ) / 150000) ^ (-s) := by
  have hx : (150000:ℝ) < tailOrder q := by exact_mod_cast h
  have hp : 1 ≤ (tailOrder q:ℝ) / 150000 := by linarith
  rw [aliasHeight, max_eq_right (Real.log_nonneg hp), Real.rpow_def_of_pos (by linarith),
    mul_comm]

theorem k11_logD : Real.log 150000 ≤ 11.92 := by
  have ht : (150000:ℝ) ≤ 2 ^ 17 * Real.exp 0.136 := by
    rw [show (0.136:ℝ) = (16:ℕ) * 0.0085 by norm_num, Real.exp_nat_mul]
    refine le_trans (by norm_num : (150000:ℝ) ≤ 2^17 * (0.0085 + 1) ^ 16) ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
      (Real.add_one_le_exp _) 16) (by norm_num)
  have hl := Real.log_le_log (by norm_num) ht
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at hl
  push_cast at hl
  linarith [Real.log_two_lt_d9]

end
end GBLin.Alias

end

/- AliasK11Budget -/
section

/-!
Large order tails and the harmonic comparison. Remove the tabulated
subset before applying the exponential summation lemma.
-/

noncomputable section
namespace GBLin.Alias
open Finset

private theorem k11_high_part (hprod : (∏ p ∈ knownPrimes, (1 + tailWeight p)) ≤ 20)
    (hA : 10.87 ≤ ∑ n ∈ Icc 1 150000, A n) (S : Finset ℕ)
    (hS : ∀ q ∈ S, Odd q ∧ Squarefree q) (ht : ∀ q ∈ S, 150000 < tailOrder q)
    (y : ℝ) (hy : 0 ≤ y) :
    (∑ q ∈ S.filter (fun q => aliasHeight q ≤ y), tailWeight q) ≤
      (20 * (0.13024 * 11.92) - 10.87) + 20 * 0.13024 * y := by
  let U := S.filter (fun q => aliasHeight q ≤ y)
  have hx : (150000:ℝ) ≤ 150000 * Real.exp y :=
    le_mul_of_one_le_right (by norm_num) (Real.one_le_exp hy)
  have hU : Disjoint U (kHead 150000) := by
    refine disjoint_left.mpr fun q hu hq => ?_
    exact (ht q (mem_filter.mp hu).1).not_ge (mem_filter.mp hq).2
  have hs (q : ℕ) (hq : q ∈ U ∪ kHead 150000) : Odd q ∧ Squarefree q := by
    rcases mem_union.mp hq with h | h
    · exact hS q (mem_filter.mp h).1
    · have hh := mem_knownQ.mp (mem_filter.mp h).1
      exact ⟨hh.1,hh.2.1⟩
  have hu (q : ℕ) (hq : q ∈ U ∪ kHead 150000) :
      (tailOrder q:ℝ) ≤ 150000 * Real.exp y := by
    rcases mem_union.mp hq with h | h
    · exact aliasHeight_le (hS q (mem_filter.mp h).1).1 (mem_filter.mp h).2
    · exact le_trans (by exact_mod_cast (mem_filter.mp h).2 : (tailOrder q:ℝ) ≤ 150000) hx
  have h1 : tailWeight 1 = 1 := by simp [tailWeight]
  have hh := k11_euler h1 tailWeight_mul tailWeight_nonneg (fun _ => le_rfl)
    _ hx _ hs hu knownQ (fun _ h _ => h)
  rw [sum_union hU, kHead_A, known_euler h1 tailWeight_mul,
    Real.log_mul (by norm_num) (Real.exp_pos y).ne', Real.log_exp] at hh
  have hm := mul_le_mul hprod
    (mul_le_mul_of_nonneg_left (add_le_add_left k11_logD y) (by norm_num : (0:ℝ) ≤ 0.13024))
    (by have : 0 ≤ Real.log 150000 := Real.log_nonneg (by norm_num); positivity)
    (by norm_num)
  change (∑ q ∈ U, tailWeight q) ≤ _
  linarith only [hh,hm,hA]

theorem k11_high_bound (hprod : (∏ p ∈ knownPrimes, (1 + tailWeight p)) ≤ 20)
    (hA : 10.87 ≤ ∑ n ∈ Icc 1 150000, A n) (S : Finset ℕ)
    (hS : ∀ q ∈ S, Odd q ∧ Squarefree q) (ht : ∀ q ∈ S, 150000 < tailOrder q)
    (r : ℝ) (hr : r < 1) :
    (∑ q ∈ S, tailWeight q / tailOrder q * ((tailOrder q:ℝ) / 150000)^r) ≤
      (20 * (0.13024 * 11.92) - 10.87 + 20 * 0.13024 / (1-r)) / 150000 := by
  have hh := alias_exp_sum S tailWeight aliasHeight (s := 1-r)
    (by norm_num : (0:ℝ) ≤ 20 * (0.13024 * 11.92) - 10.87)
    (by norm_num : (0:ℝ) ≤ 20 * 0.13024) (sub_pos.mpr hr) tailWeight_nonneg
    (fun q _ => aliasHeight_nonneg q) (k11_high_part hprod hA S hS ht)
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 150000))
  rw [sum_div]
  refine sum_congr rfl fun q hq => ?_
  have hp : (0:ℝ) < tailOrder q := by exact_mod_cast tailOrder_pos (hS q hq).1
  rw [aliasHeight_discount _ (ht q hq), neg_sub, Real.rpow_sub (by positivity), Real.rpow_one]
  field_simp

private theorem k11_mild (hprod : (∏ p ∈ knownPrimes, (1 + kH p)) ≤ 15.34)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ Squarefree q) :
    (∑ q ∈ S, kH q * Real.exp (-(1/4) * aliasHeight q)) ≤
      15.34 * (0.13024 * 11.92) + 15.34 * 0.13024 / (1/4) := by
  refine alias_exp_sum S kH aliasHeight (by norm_num) (by norm_num) (by norm_num)
    kH_nonneg (fun q _ => aliasHeight_nonneg q) fun y hy => ?_
  have hx : (150000:ℝ) ≤ 150000 * Real.exp y :=
    le_mul_of_one_le_right (by norm_num) (Real.one_le_exp hy)
  have h1 : kH 1 = 1 := by simp [kH]
  have hh := k11_euler h1 kH_mul kH_nonneg kH_le _ hx (S.filter (fun q => aliasHeight q ≤ y))
    (fun q h => hS q (mem_filter.mp h).1)
    (fun q h => aliasHeight_le (hS q (mem_filter.mp h).1).1 (mem_filter.mp h).2)
    knownQ (fun _ h _ => h)
  rw [known_euler h1 kH_mul, Real.log_mul (by norm_num) (Real.exp_pos y).ne', Real.log_exp] at hh
  have hm := mul_le_mul hprod
    (mul_le_mul_of_nonneg_left (add_le_add_left k11_logD y) (by norm_num : (0:ℝ) ≤ 0.13024))
    (by have : 0 ≤ Real.log 150000 := Real.log_nonneg (by norm_num); positivity)
    (by norm_num)
  linarith only [hh,hm]

theorem k11_harmonic_bound (hprod : (∏ p ∈ knownPrimes, (1 + kH p)) ≤ 15.34)
    (hA : ∑ n ∈ Icc 1 150000, A n ≤ 10.88)
    (hB : 9.83 ≤ ∑ n ∈ Icc 1 37500, A n) (S : Finset ℕ)
    (hS : ∀ q ∈ S, Odd q ∧ Squarefree q) :
    (∑ q ∈ S, tailLambda q / (q.totient:ℝ)) ≤ 23.0 := by
  have hh := k11_euler (by simp [kH] : kH 1 = 1) kH_mul kH_nonneg kH_le
    150000 le_rfl (S.filter (fun q => tailOrder q ≤ 150000))
    (fun q h => hS q (mem_filter.mp h).1)
    (fun _ h => by exact_mod_cast (mem_filter.mp h).2)
    (kHead 150000) (fun _ h ht => mem_filter.mpr ⟨h,by exact_mod_cast ht⟩)
  have hx := hh.trans (mul_le_mul (k11_small_cost hA hB)
    (mul_le_mul_of_nonneg_left k11_logD (by norm_num : (0:ℝ) ≤ 0.13024))
    (by have : 0 ≤ Real.log 150000 := Real.log_nonneg (by norm_num); positivity)
    (by norm_num))
  have he : 2 * (∑ q ∈ S, tailLambda q / (q.totient:ℝ)) =
      (∑ q ∈ S.filter (fun q => tailOrder q ≤ 150000), kH q) +
      ∑ q ∈ S, kH q * Real.exp (-(1/4) * aliasHeight q) := by
    rw [sum_filter, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun q hq => ?_
    have hp : (0:ℝ) < tailOrder q := by exact_mod_cast tailOrder_pos (hS q hq).1
    by_cases ht : tailOrder q ≤ 150000
    · have hx' : (tailOrder q:ℝ) ≤ 150000 := by exact_mod_cast ht
      have hz : aliasHeight q = 0 :=
        max_eq_left (Real.log_nonpos (by positivity) (by linarith))
      rw [tailLambda, ite_eq_left ht, ite_eq_left ht, hz, mul_zero, Real.exp_zero, kH]
      ring
    · rw [tailLambda, ite_eq_right ht, ite_eq_right ht, aliasHeight_discount _ (lt_of_not_ge ht),
        Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div, kH]
      ring
  linarith only [he,hx,k11_mild hprod S hS]

end GBLin.Alias

end

end

/- AliasK11Unknown -/
section

/-!
The unknown prime contribution to the first moment. Adapt the
prime-removal injection from the companion AliasTailUnknown module,
but close the estimate under removal at each fixed multiple of the order.
The small factor permits an elementary geometric bound.
-/

noncomputable section
namespace GBLin.Alias
open Finset
open scoped Classical

private def badDivs (n : ℕ) : Finset ℕ :=
  (2^n-1:ℕ).divisors.filter (fun q => Odd q ∧ Squarefree q ∧ ¬tailKnown q)

private theorem mem_badDivs {q n : ℕ} (hn : 0 < n) :
    q ∈ badDivs n ↔ (tailOrder q ∣ n) ∧ Odd q ∧ Squarefree q ∧ ¬tailKnown q := by
  have h : 0 < 2^n-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hn.ne')
  rw [badDivs, mem_filter, Nat.mem_divisors, and_iff_left h.ne', tailOrder_dvd_iff]

private theorem badDivs_sum {n : ℕ} (hn : n ∈ Icc 1 150000) :
    ∑ q ∈ badDivs n, tailWeight q ≤ (0.696 / (17 * 30000000)) * n * J n := by
  have hn₀ : 0 < n := (mem_Icc.mp hn).1
  have hS (q : ℕ) (hq : q ∈ badDivs n) := (mem_badDivs hn₀).mp hq
  have hex (q : ℕ) : ∃ p : ℕ, q ∈ badDivs n → p.Prime ∧ 30000000 < p ∧ p ∣ q := by
    by_cases hq : q ∈ badDivs n
    · have h := (hS q hq).2.2.2
      unfold tailKnown at h
      push Not at h
      obtain ⟨p,hp,htp⟩ := h
      exact ⟨p, fun _ => ⟨Nat.prime_of_mem_primeFactors hp,htp,Nat.dvd_of_mem_primeFactors hp⟩⟩
    · exact ⟨0, fun h => (hq h).elim⟩
  choose pick hp using hex
  let rest := fun q => q / pick q
  let tap := fun q => (pick q, rest q)
  let P := (badDivs n).image pick
  let K := knownQ.filter (fun q => tailOrder q ∣ n)
  let V := badDivs n ∪ K
  have he (q : ℕ) (h : q ∈ badDivs n) : pick q * rest q = q :=
    Nat.mul_div_cancel' (hp q h).2.2
  have hi : Set.InjOn tap ↑(badDivs n) := by
    intro x hx y hy hxy
    have hm := congrArg (fun t : ℕ × ℕ => t.1 * t.2) hxy
    exact (he x hx).symm.trans (hm.trans (he y hy))
  have hs : (badDivs n).image tap ⊆ P ×ˢ V := by
    intro t h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    refine mem_product.mpr ⟨mem_image_of_mem pick hq,?_⟩
    have hd : rest q ∣ q := ⟨pick q, by rw [mul_comm, he q hq]⟩
    have ht := dvd_trans (tailOrder_dvd hd) (hS q hq).1
    have ho := (hS q hq).2.1.of_dvd_nat hd
    have hsq := (hS q hq).2.2.1.squarefree_of_dvd hd
    by_cases hk : tailKnown (rest q)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_knownQ.mpr ⟨ho,hsq,hk⟩,ht⟩)
    · exact mem_union_left _ ((mem_badDivs hn₀).mpr ⟨ht,ho,hsq,hk⟩)
  have hP (p : ℕ) (h : p ∈ P) : Nat.Prime p ∧ 30000000 < p ∧ tailOrder p ∣ n := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact ⟨(hp q hq).1,(hp q hq).2.1,dvd_trans (tailOrder_dvd (hp q hq).2.2) (hS q hq).1⟩
  have hK : ∑ q ∈ K, tailWeight q = J n :=
    (A_group n hn₀).symm.trans (A_sum n hn₀)
  have hdisj : Disjoint (badDivs n) K :=
    disjoint_left.mpr fun q hq hq' => (hS q hq).2.2.2 (mem_knownQ.mp (mem_filter.mp hq').1).2.2
  have hb : (∑ q ∈ badDivs n, tailWeight q) ≤ (0.695 / (17 * 30000000)) * n *
      ((∑ q ∈ badDivs n, tailWeight q) + J n) := by
    calc
      _ = ∑ t ∈ (badDivs n).image tap, tailWeight t.1 * tailWeight t.2 := by
        rw [sum_image hi]
        refine sum_congr rfl fun q hq => ?_
        have hq' : Squarefree (pick q * rest q) := by rw [he q hq]; exact (hS q hq).2.2.1
        exact (congrArg tailWeight (he q hq)).symm.trans
          (tailWeight_mul (Nat.coprime_of_squarefree_mul hq'))
      _ ≤ ∑ t ∈ P ×ˢ V, tailWeight t.1 * tailWeight t.2 :=
        sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
          mul_nonneg (tailWeight_nonneg _) (tailWeight_nonneg _)
      _ = (∑ p ∈ P, tailWeight p) * ∑ q ∈ V, tailWeight q := by
        rw [sum_product, sum_mul]
        exact sum_congr rfl fun p _ => (mul_sum V tailWeight (tailWeight p)).symm
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (tail_prime_weight_dvd P n hn₀ hP)
          (show 0 ≤ ∑ q ∈ V, tailWeight q from sum_nonneg fun _ _ => tailWeight_nonneg _)
        dsimp only [V] at h
        rw [sum_union hdisj, hK] at h
        rw [show V = badDivs n ∪ K by rfl, sum_union hdisj, hK]
        exact h
  have hh : (0.695 / (17 * 30000000)) * (n:ℝ) ≤ 0.001 := by
    have : (n:ℝ) ≤ 150000 := by exact_mod_cast (mem_Icc.mp hn).2
    linarith
  have hu := mul_le_mul_of_nonneg_right hh
    (show 0 ≤ ∑ q ∈ badDivs n, tailWeight q from sum_nonneg fun _ _ => tailWeight_nonneg _)
  have hJ : 0 ≤ J n := hK ▸ sum_nonneg fun _ _ => tailWeight_nonneg _
  linarith only [hb,hu,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hJ]

theorem k11_unknown_of_J (hJ : (∑ n ∈ Icc 1 150000, J n) ≤ 262111)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ Squarefree q)
    (ht : ∀ q ∈ S, tailOrder q ≤ 150000) (hk : ∀ q ∈ S, ¬tailKnown q) :
    (∑ q ∈ S, tailMoment q 1) ≤ 0.00036 := by
  have hm (q : ℕ) (hq : q ∈ S) : tailOrder q ∈ Icc 1 150000 :=
    mem_Icc.mpr ⟨tailOrder_pos (hS q hq).1,ht q hq⟩
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ n ∈ Icc 1 150000, (0.696 / (17 * 30000000)) * J n := by
      refine sum_le_sum fun n hn => ?_
      have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n from (mem_Icc.mp hn).1)
      have hs : S.filter (fun q => tailOrder q = n) ⊆ badDivs n := by
        intro q hq
        obtain ⟨hq,htq⟩ := mem_filter.mp hq
        exact (mem_badDivs (mem_Icc.mp hn).1).mpr
          ⟨htq ▸ dvd_refl _,(hS q hq).1,(hS q hq).2,hk q hq⟩
      calc
        _ ≤ ∑ q ∈ S.filter (fun q => tailOrder q = n), tailWeight q / (n:ℝ) := by
          refine sum_le_sum fun q hq => ?_
          obtain ⟨hq,htq⟩ := mem_filter.mp hq
          simpa only [htq] using tailMoment_first (hS q hq).1
        _ ≤ _ := by
          rw [← sum_div, div_le_iff₀ hn', mul_right_comm]
          exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => tailWeight_nonneg _)).trans
            (badDivs_sum hn)
    _ ≤ _ := by rw [← mul_sum]; linarith only [hJ]

end GBLin.Alias

end

end
