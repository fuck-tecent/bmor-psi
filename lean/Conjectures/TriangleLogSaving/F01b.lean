import Conjectures.TriangleLogSaving.F01b.PrimeGap186Packing
import Mathlib

section
namespace TriangleF

noncomputable section

def g (a : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun q => if q = 0 then 0
    else (if Squarefree q then 1 else 0) *
      ((q : ℝ) / (Nat.totient q : ℝ)) ^ 4 *
      (if Nat.Coprime q a then 1 else 0), by simp⟩

def h (a : ℕ) : ArithmeticFunction ℝ :=
  g a * (ArithmeticFunction.moebius : ArithmeticFunction ℝ)

def w (a : ℕ) (σ : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => |h a n| / (n : ℝ)^σ, by simp⟩

theorem h_apply (a n : ℕ) : h a n =
    ∑ d ∈ Nat.divisors n, g a d * (ArithmeticFunction.moebius (n/d) : ℝ) := by
  rw [h, ArithmeticFunction.mul_apply]
  exact Nat.sum_divisorsAntidiagonal (fun d b => g a d * (ArithmeticFunction.moebius b : ℝ))

theorem w_nn (a : ℕ) (σ : ℝ) (n : ℕ) : 0 ≤ w a σ n := by
  change 0 ≤ |h a n| / (n : ℝ)^σ
  positivity

theorem g_mul (a : ℕ) : (g a).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [g], ?_⟩
  intro m n hm hn hmn
  simp only [g, ArithmeticFunction.coe_mk, mul_ne_zero hm hn, hm, hn, ↓reduceIte,
    Nat.squarefree_mul hmn, Nat.coprime_mul_iff_left, Nat.totient_mul hmn, Nat.cast_mul,
    mul_div_mul_comm, mul_pow]
  split_ifs <;> first | ring1 | grind

theorem h_mul (a : ℕ) : (h a).IsMultiplicative :=
  (g_mul a).mul ArithmeticFunction.isMultiplicative_moebius.intCast

theorem w_mul (a : ℕ) (σ : ℝ) : (w a σ).IsMultiplicative := by
  constructor
  · change |h a 1| / ((1 : ℕ) : ℝ)^σ = 1
    simp [(h_mul a).map_one]
  intro m n hmn
  change |h a (m*n)| / ((m*n : ℕ) : ℝ)^σ =
    (|h a m| / (m : ℝ)^σ) * (|h a n| / (n : ℝ)^σ)
  rw [(h_mul a).map_mul_of_coprime hmn, abs_mul, Nat.cast_mul,
    Real.mul_rpow (by positivity) (by positivity), div_mul_div_comm]

end
end TriangleF
end

section
namespace TriangleF

theorem local_real {x σ : ℝ} (h : 2 ≤ x) (hs : 1/2 < σ) :
    1 + |(x / (x-1))^4 - 1| / x^σ + |-(x / (x-1))^4| / (x^2)^σ ≤
      Real.exp (30 / x^(1+σ) + 16 / x^(σ+σ)) := by
  have hx : 0 < x := by linarith
  have hd : 0 < x - 1 := by linarith
  let y := x / (x - 1)
  have hy1 : 1 ≤ y := by
    change 1 ≤ x / (x - 1)
    rw [le_div_iff₀ hd]
    linarith
  have hy2 : y ≤ 2 := by
    change x / (x - 1) ≤ 2
    rw [div_le_iff₀ hd]
    linarith
  have hy0 : 0 ≤ y := by linarith
  have hsq : y^2 ≤ 4 := by
    calc
      y^2 ≤ (2 : ℝ)^2 := pow_le_pow_left₀ hy0 hy2 2
      _ = 4 := by norm_num
  have hfour : y^4 ≤ 16 := by
    calc
      y^4 ≤ (2 : ℝ)^4 := pow_le_pow_left₀ hy0 hy2 4
      _ = 16 := by norm_num
  have ha : 0 ≤ y^4 - 1 := by
    have h : (1 : ℝ)^4 ≤ y^4 := pow_le_pow_left₀ (by norm_num) hy1 4
    norm_num at h
    linarith
  have hdy : y - 1 ≤ 2 / x := by
    calc
      y - 1 = 1 / (x - 1) := by
        dsimp [y]
        field_simp
        ring
      _ ≤ 2 / x := by
        rw [div_le_div_iff₀ hd hx]
        linarith
  have hb : y^4 - 1 ≤ 30 / x := by
    calc
      y^4 - 1 = (y - 1) * ((y + 1) * (y^2 + 1)) := by ring
      _ ≤ (2 / x) * ((3 : ℝ) * 5) := by
        gcongr
        · linarith
        · linarith
      _ = 30 / x := by ring
  have hp : 0 < x^σ :=
    zero_lt_one.trans_le (Real.one_le_rpow (by linarith) (by linarith))
  have hq : 0 < (x^2)^σ := Real.rpow_pos_of_pos (by positivity) _
  have he₁ : x^(1+σ) = x * x^σ := by rw [Real.rpow_add hx, Real.rpow_one]
  have he₂ : (x^2)^σ = x^(σ+σ) := by
    rw [pow_two, Real.mul_rpow hx.le hx.le, Real.rpow_add hx]
  change 1 + |y^4 - 1| / x^σ + |-y^4| / (x^2)^σ ≤ _
  rw [abs_of_nonneg ha, abs_neg, abs_of_nonneg (pow_nonneg hy0 4)]
  calc
    _ ≤ 1 + (30 / x) / x^σ + 16 / (x^2)^σ :=
      by linarith only [div_le_div_of_nonneg_right hb hp.le,
        div_le_div_of_nonneg_right hfour hq.le]
    _ = (30 / x^(1+σ) + 16 / x^(σ+σ)) + 1 := by
      rw [he₁, ← he₂, div_div]
      ring
    _ ≤ _ := Real.add_one_le_exp _

end TriangleF
end

section
namespace TriangleF

open Finset

theorem sum_h (a n : ℕ) : ∑ d ∈ n.divisors, h a d = g a n := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply, h, mul_assoc,
    ArithmeticFunction.coe_moebius_mul_coe_zeta, mul_one]

/-- Möbius inversion reduces a prime power to two adjacent coefficients. -/
theorem h_succ (a : ℕ) {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    h a (p^(k+1)) = g a (p^(k+1)) - g a (p^k) := by
  rw [← sum_h a (p^(k+1)), ← sum_h a (p^k),
    Nat.sum_divisors_prime_pow hp, Nat.sum_divisors_prime_pow hp,
    sum_range_succ, add_sub_cancel_left]

theorem g_large (a : ℕ) {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    g a (p^(k+2)) = 0 := by
  have hs : ¬ Squarefree (p^(k+2)) := by
    rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
    omega
  simp [g, hs]

theorem w_large (a : ℕ) (σ : ℝ) {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    w a σ (p^(k+3)) = 0 := by
  change |h a (p^((k+2)+1))| / ((p^(k+3) : ℕ) : ℝ)^σ = 0
  rw [h_succ a hp, show k+2+1=k+1+2 by omega, g_large a hp, g_large a hp]
  simp

theorem local_sum (a : ℕ) (σ : ℝ) {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    (∑ j ∈ range (k+1), w a σ (p^j)) ≤
      1 + |g a p - 1| / (p:ℝ)^σ + |-(g a p)| / ((p:ℝ)^2)^σ := by
  have h1 := h_succ a hp 0
  rw [pow_zero, (g_mul a).map_one, pow_one] at h1
  have h2 := h_succ a hp 1
  rw [show 1+1=0+2 by rfl, g_large a hp, zero_sub, pow_one] at h2
  calc
    _ ≤ ∑ j ∈ range (k+3), w a σ (p^j) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => w_nn _ _ _)
    _ = ∑ j ∈ range 3, w a σ (p^j) := by
      rw [add_comm k, sum_range_add, add_eq_left]
      apply sum_eq_zero
      intro i _
      rw [add_comm]
      exact w_large a σ hp i
    _ = _ := by
      rw [sum_range_succ, sum_range_succ, sum_range_one, pow_zero, (w_mul a σ).map_one,
        pow_one]
      change 1 + |h a p| / (p:ℝ)^σ + |h a (p^2)| / ((p^2 : ℕ):ℝ)^σ = _
      rw [h1, h2, Nat.cast_pow]

theorem local_bound (a : ℕ) (σ : ℝ) (hs : 1/2 < σ) {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    (∑ j ∈ Finset.range (k+1), w a σ (p^j)) ≤
      Real.exp (30 / (p:ℝ)^(1+σ) + 16 / (p:ℝ)^(σ+σ)) * (if p ∣ a then 2 else 1) := by
  apply (local_sum a σ hp k).trans
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hg : g a p = (if p ∣ a then 0 else ((p : ℝ) / (p-1))^4) := by
    simp only [g, ArithmeticFunction.coe_mk, hp.ne_zero, hp.squarefree,
      Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one,
      hp.coprime_iff_not_dvd, ↓reduceIte]
    split_ifs <;> simp_all
  by_cases hpa : p ∣ a
  · rw [hg, ite_eq_left hpa, ite_eq_left hpa]
    have h1 : 1 ≤ (p : ℝ)^σ := Real.one_le_rpow (by linarith) (by linarith)
    have h2 : 1 ≤ Real.exp (30 / (p:ℝ)^(1+σ) + 16 / (p:ℝ)^(σ+σ)) :=
      Real.one_le_exp (by positivity)
    have h3 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) h1
    simp only [zero_sub, abs_neg, abs_one, neg_zero, abs_zero, zero_div, add_zero]
    linarith
  · rw [hg, ite_eq_right hpa, ite_eq_right hpa, mul_one]
    exact local_real hp2 hs

end TriangleF
end

section
namespace TriangleF
open Finset

private theorem count_primes (a : ℕ) (ha : 0 < a) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p) :
    (∏ p ∈ s, if p ∣ a then (2 : ℝ) else 1) ≤ (a.divisors.card : ℝ) := by
  rw [← prod_filter (fun p => p ∣ a) (fun _ => (2:ℝ))]
  have hu : s.filter (fun p => p ∣ a) ⊆ a.primeFactors := by
    intro p hp
    obtain ⟨hps,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hs p hps, hd, ha.ne'⟩
  have h : (∏ _p ∈ s.filter (fun p => p ∣ a), (2:ℕ)) ≤ a.divisors.card := by
    rw [Nat.card_divisors ha.ne']
    apply le_trans (b := ∏ _p ∈ a.primeFactors, (2:ℕ))
    · exact prod_le_prod_of_subset_of_one_le hu (fun _ _ _ => by decide)
    · refine prod_le_prod fun p hp => ?_
      obtain ⟨hpr,hdiv,hne⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.succ_le_succ (hpr.factorization_pos_of_dvd hne hdiv)
  exact_mod_cast h

private theorem partial_sum (n a : ℕ) (σ : ℝ) :
    (∑ i ∈ range n, w a σ (i+1)) ≤ ∑ d ∈ n.factorial.divisors, w a σ d := by
  have hsub : Ico 1 (n+1) ⊆ n.factorial.divisors := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial h1 (Nat.le_of_lt_succ h2), Nat.factorial_ne_zero _⟩
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun i => w a σ i)
    hsub (fun i _ _ => w_nn a σ i)
  simpa only [sum_Ico_eq_sum_range, Nat.add_sub_cancel, Nat.add_comm 1] using h

private theorem product_identity (m a : ℕ) (σ : ℝ) (hm : m ≠ 0) :
    (∑ d ∈ m.divisors, w a σ d) =
      ∏ p ∈ m.primeFactors, ∑ j ∈ range (m.factorization p + 1), w a σ (p^j) := by
  have hmultip := (w_mul a σ).mul ArithmeticFunction.isMultiplicative_zeta.natCast
  rw [← ArithmeticFunction.coe_mul_zeta_apply, hmultip.multiplicative_factorization _ hm,
    Finsupp.prod, Nat.support_factorization]
  refine prod_congr rfl fun p hp => ?_
  rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp)]

theorem global_estimate
    (localBound : ∀ (a : ℕ) (σ : ℝ), 1 / 2 < σ → ∀ {p : ℕ}, Nat.Prime p → ∀ k : ℕ,
      (∑ j ∈ range (k+1), w a σ (p^j)) ≤
        Real.exp (30 / (p:ℝ)^(1+σ) + 16 / (p:ℝ)^(σ+σ)) * (if p ∣ a then 2 else 1)) :
    ∀ σ : ℝ, 1 / 2 < σ → ∃ B : ℝ, 0 < B ∧ ∀ a : ℕ, 0 < a →
      Summable (fun n : ℕ => w a σ (n + 1)) ∧
        (∑' n : ℕ, w a σ (n + 1)) ≤ B * (a.divisors.card : ℝ) := by
  intro σ hs
  let f := fun p : ℕ => 30 / (p:ℝ)^(1+σ) + 16 / (p:ℝ)^(σ+σ)
  have hsum : Summable f := by
    have h1 := Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + σ)
    have h2 := Real.summable_nat_rpow_inv.mpr (by linarith : 1 < σ + σ)
    simpa only [f, div_eq_mul_inv] using (h1.mul_left 30).add (h2.mul_left 16)
  refine ⟨Real.exp (∑' p, f p), Real.exp_pos _, ?_⟩
  intro a ha
  have bound (n : ℕ) : (∑ i ∈ range n, w a σ (i+1)) ≤
      Real.exp (∑' p, f p) * (a.divisors.card : ℝ) := by
    refine (partial_sum n a σ).trans ?_
    rw [product_identity _ _ _ (Nat.factorial_ne_zero _)]
    let s := n.factorial.primeFactors
    have hpr : ∀ p ∈ s, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactors hp
    apply le_trans (b := ∏ p ∈ s, Real.exp (f p) * (if p ∣ a then 2 else 1))
    · apply prod_le_prod₀
      · exact fun p _ => sum_nonneg fun j _ => w_nn a σ _
      · exact fun p hp => localBound a σ hs (hpr p hp) _
    rw [prod_mul_distrib, ← Real.exp_sum]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (count_primes a ha s hpr) ?_ (Real.exp_pos _).le
    · exact hsum.sum_le_tsum s fun p _ => by unfold f; positivity
    · exact prod_nonneg fun p _ => by split <;> norm_num
  have hsumw := summable_of_sum_range_le (f:=fun i => w a σ (i+1)) (fun i => w_nn a σ _) bound
  exact ⟨hsumw,hsumw.tsum_le_of_sum_range_le bound⟩

end TriangleF
end

section
namespace TriangleF

open Finset Filter

noncomputable section

def normalized (a : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => h a n / (n : ℝ), by simp⟩

theorem normalized_mul (a : ℕ) : (normalized a).IsMultiplicative := by
  constructor
  · simp [normalized, (h_mul a).map_one]
  intro m n hmn
  simp only [normalized, ArithmeticFunction.coe_mk,
    (h_mul a).map_mul_of_coprime hmn, Nat.cast_mul, div_mul_div_comm]

theorem normalized_sum (a : ℕ) (ha : 0 < a) : Summable (fun n : ℕ => ‖normalized a n‖) := by
  obtain ⟨_, _, hs⟩ := global_estimate local_bound 1 (by norm_num)
  rw [← summable_nat_add_iff 1]
  simpa only [w, normalized, ArithmeticFunction.coe_mk, Real.rpow_one, Real.norm_eq_abs,
    abs_div, Nat.abs_cast] using (hs a ha).1

/-- The local series has precisely three potentially nonzero terms. -/
theorem signed_factor (a : ℕ) {p : ℕ} (hp : Nat.Prime p) :
    (∑' e : ℕ, normalized a (p^e)) = (1 - 1 / (p:ℝ)) * (1 + g a p / (p:ℝ)) := by
  have h1 := h_succ a hp 0
  rw [pow_zero, (g_mul a).map_one, pow_one] at h1
  have h2 := h_succ a hp 1
  rw [show 1+1 = 0+2 by rfl, g_large a hp, zero_sub, pow_one] at h2
  rw [tsum_eq_sum (s:=range 3)]
  · rw [sum_range_succ, sum_range_succ, sum_range_one, pow_zero, (normalized_mul a).map_one,
      pow_one]
    change 1 + h a p / (p:ℝ) + h a (p^2) / ((p^2 : ℕ) : ℝ) = _
    rw [h1, h2, Nat.cast_pow]
    ring
  intro e he
  rw [mem_range, not_lt] at he
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
  rw [add_comm]
  change h a (p^((k+2)+1)) / _ = 0
  rw [h_succ a hp, show k+2+1=k+1+2 by omega, g_large a hp, g_large a hp]
  simp

theorem signed_factor_pos (a : ℕ) {p : ℕ} (hp : Nat.Prime p) :
    0 < ∑' e : ℕ, normalized a (p^e) := by
  have hu : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hg : 0 ≤ g a p := by
    simp only [g, ArithmeticFunction.coe_mk]
    split_ifs <;> positivity
  rw [signed_factor a hp]
  exact mul_pos (sub_pos.mpr ((div_lt_one (by linarith)).mpr hu)) (by positivity)

theorem signed_factor_ge_one (a : ℕ) {p : ℕ} (hp : Nat.Prime p) (hpa : ¬ p ∣ a) :
    1 ≤ ∑' e : ℕ, normalized a (p^e) := by
  have hu : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hd : 0 < (p:ℝ) - 1 := by linarith
  have hp0 : 0 < (p:ℝ) := by linarith
  have hg : g a p = ((p : ℝ) / (p-1))^4 := by
    simp [g, hp.ne_zero, hp.squarefree, Nat.totient_prime hp, Nat.cast_sub hp.one_le,
      hp.coprime_iff_not_dvd, hpa]
  have h1 : 1 ≤ (p:ℝ) / (p-1) := (le_div_iff₀ hd).mpr (by linarith)
  have h2 : (p:ℝ) / (p-1) ≤ ((p:ℝ) / (p-1))^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ h1 (by decide : 1 ≤ 4)
  rw [signed_factor a hp, hg]
  calc
    1 = (1 - 1 / (p:ℝ)) * (1 + ((p:ℝ) / (p-1)) / (p:ℝ)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add_right (div_le_div_of_nonneg_right h2 hp0.le) 1)
      (sub_nonneg.mpr ((div_le_one hp0).mpr hu.le))

theorem constant_pos (a : ℕ) (ha : 0 < a) :
    Summable (fun n : ℕ => h a (n+1) / ((n+1:ℕ):ℝ)) ∧
      0 < ∑' n : ℕ, h a (n+1) / ((n+1:ℕ):ℝ) := by
  have hc := normalized_sum a ha
  refine ⟨(summable_nat_add_iff (f:=normalized a) 1).mpr hc.of_norm, ?_⟩
  have ht := (normalized_mul a).eulerProduct hc
  rw [hc.of_norm.tsum_eq_zero_add, ArithmeticFunction.map_zero, zero_add] at ht
  have hl : 0 < ∏ p ∈ (a+1).primesBelow, ∑' e : ℕ, normalized a (p^e) :=
    prod_pos fun _ hp => signed_factor_pos a (Nat.prime_of_mem_primesBelow hp)
  apply hl.trans_le
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop (a+1)] with n hn
  refine prod_le_prod_of_subset_of_one_le₀ (Nat.primesBelow_mono hn)
    (fun _ hp => (signed_factor_pos a (Nat.prime_of_mem_primesBelow hp)).le) ?_
  intro p hp hnp
  have hpr := Nat.prime_of_mem_primesBelow hp
  apply signed_factor_ge_one a hpr
  exact fun hpa => hnp (Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le (Nat.le_of_dvd ha hpa), hpr⟩)

end
end TriangleF
end

section
namespace TriangleF

open Finset

noncomputable section

def weight4 (Q x : ℝ) : ℝ := if Q ≤ x then 1 / x ^ 4 else 0

def tailKernel (Q : ℝ) (d : ℕ) : ℝ := ∑' k : ℕ, weight4 Q ((d:ℝ) * k)

def lifted (a : ℕ) (Q : ℝ) (p : ℕ × ℕ) : ℝ :=
  h a p.1 * weight4 Q ((p.1:ℝ) * p.2)

theorem lifted_summable (a : ℕ) (ha : 0 < a) (Q : ℝ) : Summable (lifted a Q) := by
  obtain ⟨_, _, hs⟩ := global_estimate local_bound 4 (by norm_num)
  have h4 : Summable (w a 4) := (summable_nat_add_iff 1).mp (hs a ha).1
  have hx := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 4)
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun ⟨d,k⟩ => ?_) (summable_mul_of_summable_norm h4.norm hx.norm)
  simp only [lifted, weight4, norm_mul, Real.norm_eq_abs, w, ArithmeticFunction.coe_mk,
    show (4:ℝ) = (4:ℕ) by norm_num, Real.rpow_natCast]
  split
  · rw [mul_pow, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / ((d:ℝ)^4 * k^4)),
      div_mul_div_comm, mul_one, mul_one_div]
  · simp only [abs_zero,mul_zero]
    positivity

theorem lifted_fiber (a : ℕ) (Q : ℝ) (n : ℕ) :
    (∑' p : (fun v : ℕ × ℕ => v.1 * v.2) ⁻¹' {n}, lifted a Q p.val) =
      g a n * weight4 Q n := by
  rcases eq_or_ne n 0 with rfl|hn
  · have hz : ∀ p : (fun v : ℕ × ℕ => v.1 * v.2) ⁻¹' {0}, lifted a Q p.val = 0 := by
      rintro ⟨⟨d,k⟩, hp⟩
      change d * k = 0 at hp
      rcases mul_eq_zero.mp hp with rfl | rfl <;> simp [lifted,weight4]
    simp [hz]
  rw [show (fun v : ℕ × ℕ => v.1 * v.2) ⁻¹' {n} = n.divisorsAntidiagonal by ext; simp [hn],
    Finset.tsum_subtype' _ (lifted a Q), ← sum_h a n, sum_mul,
    ← Nat.sum_divisorsAntidiagonal (fun d _ => h a d * weight4 Q n)]
  refine sum_congr rfl (fun p hp => ?_)
  simp only [lifted, ← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp hp).1]

theorem lifted_row (a d : ℕ) (Q : ℝ) :
    (∑' k : ℕ, lifted a Q (d,k)) = h a d * tailKernel Q d := by
  simp only [lifted,tailKernel,tsum_mul_left]

theorem lifted_exchange (a : ℕ) (ha : 0 < a) (Q : ℝ) :
    Summable (fun d : ℕ => h a d * tailKernel Q d) ∧
    HasSum (fun n : ℕ => g a n * weight4 Q n)
      (∑' d : ℕ, h a d * tailKernel Q d) := by
  have hs := lifted_summable a ha Q
  constructor
  · simpa only [lifted_row] using hs.prod
  · have ht := hs.hasSum.tsum_fiberwise (fun v : ℕ × ℕ => v.1 * v.2)
    simpa only [lifted_fiber, hs.tsum_prod, lifted_row] using ht

theorem tail_exchange (a : ℕ) (ha : 0 < a) (Q : ℝ) :
    Summable (fun n : ℕ => h a (n+1) * tailKernel Q (n+1)) ∧
    HasSum (fun n : ℕ => if Q ≤ ((n+1:ℕ):ℝ) then g a (n+1) / ((n+1:ℕ):ℝ) ^ 4 else 0)
      (∑' n : ℕ, h a (n+1) * tailKernel Q (n+1)) := by
  obtain ⟨hd, ht⟩ := lifted_exchange a ha Q
  refine ⟨(summable_nat_add_iff (f:=fun d => h a d * tailKernel Q d) 1).mpr hd, ?_⟩
  rw [hd.tsum_eq_zero_add, ArithmeticFunction.map_zero, zero_mul, zero_add] at ht
  have ht' := (hasSum_nat_add_iff' (f:=fun n => g a n * weight4 Q n) 1).mpr ht
  simp only [sum_range_one, ArithmeticFunction.map_zero, zero_mul, sub_zero] at ht'
  simpa only [weight4,
    mul_ite, mul_zero, mul_one_div] using ht'

end
end TriangleF
end

section
namespace TriangleF

open Set MeasureTheory

noncomputable def P (x : ℝ) : ℝ :=
  ∑' k : ℕ, if x ≤ ((k+1:ℕ):ℝ) then 1 / (((k+1:ℕ):ℝ)^4) else 0

private noncomputable def pterm (t : ℝ) : ℝ := 1 / t^4

private theorem pterm_summable : Summable (fun k : ℕ => pterm k) :=
  Real.summable_one_div_nat_pow.mpr (by decide)

theorem P_summable (x : ℝ) :
    Summable (fun k : ℕ => if x ≤ ((k+1:ℕ):ℝ) then 1 / (((k+1:ℕ):ℝ)^4) else 0) := by
  refine Summable.of_nonneg_of_le (f := fun k : ℕ => pterm ↑(k+1)) ?_ ?_
    ((summable_nat_add_iff 1).mpr pterm_summable)
  · intro k
    split_ifs <;> positivity
  · intro k
    split_ifs
    · exact le_rfl
    · unfold pterm
      positivity

private theorem pterm_as_rpow (t : ℝ) (ht : 0 ≤ t) : pterm t = t ^ (-4 : ℝ) := by
  rw [Real.rpow_neg ht, show (4 : ℝ) = (4 : ℕ) by norm_cast, Real.rpow_natCast, pterm, one_div]

private theorem pterm_bounds (n : ℕ) (hn : 0 < n) :
    1 / (3 * (n:ℝ)^3) ≤ (∑' k : ℕ, pterm ↑(k+n)) ∧
    (∑' k : ℕ, pterm ↑(k+n)) ≤ 1 / (3 * (n:ℝ)^3) + pterm n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hanti : AntitoneOn pterm (Ici (n:ℝ)) := by
    intro s hs t ht hst
    have hs' : 0 < s := hn'.trans_le hs
    have ht' : 0 < t := hn'.trans_le ht
    unfold pterm
    exact one_div_le_one_div_of_le (pow_pos hs' 4) (pow_le_pow_left₀ hs'.le hst 4)
  have hnon : ∀ t ∈ Ioi (n:ℝ), 0 ≤ pterm t := by
    intro t _
    unfold pterm
    positivity
  have hint : IntegrableOn pterm (Ioi (n:ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4:ℝ) < -1) hn').congr_fun
      (fun t ht => (pterm_as_rpow t (hn'.trans ht).le).symm) measurableSet_Ioi
  have hval : (∫ t in Ioi (n:ℝ), pterm t) = 1 / (3 * (n:ℝ)^3) := by
    calc
      _ = ∫ t in Ioi (n:ℝ), t ^ (-4:ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        exact pterm_as_rpow t (hn'.trans ht).le
      _ = _ := by
        rw [integral_Ioi_rpow_of_lt (by norm_num : (-4:ℝ) < -1) hn']
        norm_num
        ring
  refine ⟨?_, ?_⟩
  · rw [← hval]
    exact AntitoneOn.integral_le_tsum_comp_add n hanti pterm_summable hnon
  · have hs : Summable (fun k : ℕ => pterm ↑(k+n)) := (summable_nat_add_iff n).mpr pterm_summable
    have htail := AntitoneOn.tsum_comp_add_le_integral n hanti hint hnon
    rw [hval] at htail
    have heq : (∑' k : ℕ, pterm ↑(k+n)) =
        pterm n + ∑' k : ℕ, pterm ↑(k+n+1) := by
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, add_assoc, add_left_comm, add_comm]
        using hs.tsum_eq_zero_add
    rw [heq, add_comm (1 / (3 * (n:ℝ)^3))]
    exact add_le_add_right htail _

private theorem P_eq_tail {x : ℝ} (hx : 1 ≤ x) :
    P x = ∑' k : ℕ, pterm ↑(k+⌈x⌉₊) := by
  let n := ⌈x⌉₊
  have hn : 1 ≤ n := Nat.one_le_ceil_iff.mpr (by linarith)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n = m+1 := ⟨n-1, by omega⟩
  let f (k : ℕ) : ℝ := if x ≤ ((k+1:ℕ):ℝ) then pterm ↑(k+1) else 0
  have hs : Summable f := P_summable x
  have hpart : ∑ k ∈ Finset.range m, f k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hkn : k+1 < n := by have := Finset.mem_range.mp hk; omega
    have hkx : ¬ x ≤ ((k+1:ℕ):ℝ) := fun h => (Nat.not_le_of_gt hkn) (Nat.ceil_le.mpr h)
    change (if x ≤ ((k+1:ℕ):ℝ) then pterm ↑(k+1) else 0) = 0
    exact ite_eq_right hkx
  change (∑' k : ℕ, f k) = ∑' k : ℕ, pterm ↑(k+n)
  rw [← hs.sum_add_tsum_nat_add m, hpart, zero_add]
  apply tsum_congr
  intro k
  have hkm : k+m+1 = k+n := by omega
  have hkn : n ≤ k+m+1 := by omega
  have hkx : x ≤ ((k+m+1:ℕ):ℝ) := Nat.ceil_le.mp hkn
  change (if x ≤ ((k+m+1:ℕ):ℝ) then pterm ↑(k+m+1) else 0) = pterm ↑(k+n)
  rw [ite_eq_left hkx, hkm]

theorem P_close {x : ℝ} (hx : 1 ≤ x) :
    |P x - 1/(3*x^3)| ≤ 2/x^4 := by
  let n := ⌈x⌉₊
  have hx0 : 0 < x := by linarith
  have hn : 0 < n := Nat.one_le_ceil_iff.mpr hx0
  have hxn : x ≤ (n:ℝ) := Nat.le_ceil x
  have hnx : (n:ℝ) ≤ x+1 := (Nat.ceil_lt_add_one hx0.le).le
  have hn0 : 0 < (n:ℝ) := hx0.trans_le hxn
  obtain ⟨hl, hu⟩ := pterm_bounds n hn
  rw [← P_eq_tail hx] at hl hu
  have hi : 1 / (3*(n:ℝ)^3) ≤ 1 / (3*x^3) := by
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  have hp : pterm (n:ℝ) ≤ 1 / x^4 := by
    unfold pterm
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hx0.le hxn 4)
  have hdiff : 1 / (3*x^3) - 1 / (3*(n:ℝ)^3) ≤ 1 / x^4 := by
    have hsub : (n:ℝ)^3 - x^3 ≤ 3*(n:ℝ)^2 := by
      have hxx : x^2 ≤ (n:ℝ)^2 := pow_le_pow_left₀ hx0.le hxn 2
      have hnx' : (n:ℝ)*x ≤ (n:ℝ)^2 := by
        simpa [pow_two] using mul_le_mul_of_nonneg_left hxn hn0.le
      calc
        _ = ((n:ℝ)-x) * ((n:ℝ)^2 + (n:ℝ)*x + x^2) := by ring
        _ ≤ 1 * (3*(n:ℝ)^2) := by
          gcongr
          · linarith
          · linarith
        _ = _ := one_mul _
    have hmul : x * ((n:ℝ)^3 - x^3) ≤ 3*(n:ℝ)^3 := by
      calc
        _ ≤ x * (3*(n:ℝ)^2) := mul_le_mul_of_nonneg_left hsub hx0.le
        _ ≤ (n:ℝ) * (3*(n:ℝ)^2) := mul_le_mul_of_nonneg_right hxn (by positivity)
        _ = _ := by ring
    have he : 1 / (3*x^3) - 1 / (3*(n:ℝ)^3) =
        ((n:ℝ)^3 - x^3) / (3*x^3*(n:ℝ)^3) := by
      field_simp
    rw [he, div_le_div_iff₀ (by positivity) (by positivity)]
    have h' := mul_le_mul_of_nonneg_right hmul (show 0 ≤ x^3 by positivity)
    convert h' using 1 <;> ring
  have ht : 0 ≤ 1 / x^4 := by positivity
  rw [abs_le]
  constructor
  · rw [show 2 / x^4 = 2 * (1 / x^4) by ring]
    linarith
  · rw [show 2 / x^4 = 2 * (1 / x^4) by ring]
    linarith

theorem P_small {x : ℝ} (hx : x ≤ 1) : |P x| ≤ 2 := by
  have hP : P x = ∑' k : ℕ, pterm ↑(k+1) := by
    unfold P
    apply tsum_congr
    intro k
    have hk : (1:ℝ) ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ k+1 by omega)
    rw [ite_eq_left (hx.trans hk)]
    rfl
  rw [hP, abs_of_nonneg (tsum_nonneg (fun k => by unfold pterm; positivity))]
  calc
    _ ≤ 1 / (3 * (1:ℝ)^3) + pterm (1:ℕ) := (pterm_bounds 1 (by decide)).2
    _ ≤ 2 := by norm_num [pterm]

end TriangleF
end

section
namespace TriangleF

open Finset

theorem tailKernel_eq {Q : ℝ} (hq : 1 ≤ Q) {d : ℕ} (hd : 0 < d) :
    tailKernel Q d = P (Q / (d:ℝ)) / (d:ℝ)^4 := by
  have hpd : 0 < (d:ℝ) := by exact_mod_cast hd
  have hs : Summable (fun k : ℕ => weight4 Q ((d:ℝ) * k)) := by
    apply (summable_nat_add_iff 1).mp
    have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 4)).div_const ((d:ℝ)^4)
    refine Summable.of_nonneg_of_le ?_ ?_ ((summable_nat_add_iff 1).mpr h)
    · intro k
      unfold weight4
      split <;> positivity
    · intro k
      unfold weight4
      split
      · rw [mul_pow, mul_comm ((d:ℝ)^4), div_div]
      · positivity
  unfold tailKernel
  rw [hs.tsum_eq_zero_add]
  have h0 : weight4 Q ((d:ℝ) * ((0:ℕ):ℝ)) = 0 := by
    simp [weight4, show ¬ Q ≤ 0 by linarith]
  rw [h0, zero_add, P, ← tsum_div_const]
  refine tsum_congr (fun k => ?_)
  unfold weight4
  simp only [div_le_iff₀ hpd, mul_comm _ (d:ℝ)]
  split <;> simp [mul_pow, div_eq_mul_inv, mul_comm]

end TriangleF
end

section
namespace TriangleF
section Scale

variable {σ : ℝ}

private theorem scaled_error {x y : ℝ} (hx : 0 < x) (hs : 1/2 < σ) (ht : σ < 1)
    (hbig : 1 ≤ x → |y - 1/(3*x^3)| ≤ 2 / x^4)
    (hsmall : x ≤ 1 → |y| ≤ 2) : |x^4*y - x/3| ≤ 3 * x^σ := by
  rcases le_total 1 x with h|h
  · have he : x^4*y - x/3 = x^4 * (y - 1/(3*x^3)) := by field_simp
    rw [he,abs_mul,abs_of_pos (pow_pos hx 4)]
    calc
      _ ≤ x^4 * (2 / x^4) := mul_le_mul_of_nonneg_left (hbig h) (by positivity)
      _ = 2 := by field_simp
      _ ≤ _ := by linarith [Real.one_le_rpow h (show 0 ≤ σ by linarith)]
  · have hp : x^4 ≤ x := by
      simpa using pow_le_pow_of_le_one hx.le h (show 1 ≤ 4 by decide)
    have hl : x ≤ x^σ := by simpa using Real.rpow_le_rpow_of_exponent_ge hx h ht.le
    have hi := mul_le_mul hp (hsmall h) (abs_nonneg _) hx.le
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos (pow_pos hx 4),abs_of_pos (by positivity : 0 < x/3)]
    linarith

theorem scale_error {d Q y z : ℝ} (hd : 0 < d) (hq : 0 < Q) (hs : 1/2 < σ) (ht : σ < 1)
    (hbig : 1 ≤ Q/d → |y - 1/(3*(Q/d)^3)| ≤ 2 / (Q/d)^4)
    (hsmall : Q/d ≤ 1 → |y| ≤ 2) :
    |z * (y/d^4) - z/d / (3*Q^3)| ≤ |z| / d^σ * (3 * Q^(σ - 4)) := by
  have hx := scaled_error (div_pos hq hd) hs ht hbig hsmall
  have he : z * (y/d^4) - z/d / (3*Q^3) =
      (z / Q^4) * ((Q/d)^4*y - (Q/d)/3) := by field_simp
  rw [he,abs_mul,abs_div,abs_of_pos (pow_pos hq 4)]
  calc
    _ ≤ |z| / Q^4 * (3 * (Q/d)^σ) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = _ := by
      rw [Real.div_rpow hq.le hd.le,Real.rpow_sub hq,
        show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      ring

end Scale
end TriangleF
end

section
namespace TriangleF

theorem final_tail (σ : ℝ) (hs : 1/2 < σ) (ht : σ < 1)
    (hk : ∀ (Q : ℝ), 1 ≤ Q → ∀ (d : ℕ), 0 < d → ∀ z : ℝ,
      |z * tailKernel Q d - z/(d:ℝ) / (3*Q^3)| ≤
        |z| / (d:ℝ)^σ * (3 * Q^(σ - 4))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ) (Q : ℝ), 0 < a → 1 ≤ Q →
      Summable (fun d : ℕ => h a (d+1) / ((d+1:ℕ):ℝ)) ∧
      0 < (∑' d : ℕ, h a (d+1) / ((d+1:ℕ):ℝ)) ∧
      Summable (fun q : ℕ => if Q ≤ ((q+1:ℕ):ℝ) then g a (q+1) / ((q+1:ℕ):ℝ)^4 else 0) ∧
      |(∑' q : ℕ, if Q ≤ ((q+1:ℕ):ℝ) then g a (q+1) / ((q+1:ℕ):ℝ)^4 else 0) -
        (∑' d : ℕ, h a (d+1) / ((d+1:ℕ):ℝ)) / (3*Q^3)| ≤
        C * (a.divisors.card : ℝ) * Q^(σ - 4) := by
  obtain ⟨B,hB,hbound⟩ := global_estimate local_bound σ hs
  refine ⟨3*B,by positivity,?_⟩
  intro a Q ha hQ
  have hq : 0 < Q := by linarith
  obtain ⟨hc,hpos⟩ := constant_pos a ha
  obtain ⟨hf,hg⟩ := tail_exchange a ha Q
  obtain ⟨hw,hb⟩ := hbound a ha
  refine ⟨hc,hpos,hg.summable,?_⟩
  rw [hg.tsum_eq, ← tsum_div_const, ← hf.tsum_sub (hc.div_const (3*Q^3))]
  have hu := hf.sub (hc.div_const (3*Q^3))
  have hnorm := norm_tsum_le_tsum_norm hu.norm
  simp only [Real.norm_eq_abs] at hnorm
  refine hnorm.trans ?_
  refine (hu.abs.tsum_le_tsum (g:=fun n => w a σ (n+1) * (3 * Q^(σ-4)))
    (fun n => hk Q hQ (n+1) (by omega) _) (hw.mul_right _)).trans ?_
  rw [tsum_mul_right]
  exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 3 * Q^(σ-4))).trans_eq (by ring)

end TriangleF
end

theorem Conjectures.TriangleLogSaving.F01b : (∀ σ : ℝ, 1 / 2 < σ → σ < 1 →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ) (Q : ℝ), 0 < a → 1 ≤ Q →
    let g : ℕ → ℝ := fun q =>
      if q = 0 then 0
      else (if Squarefree q then 1 else 0) *
        ((q : ℝ) / (Nat.totient q : ℝ)) ^ 4 *
        (if Nat.Coprime q a then 1 else 0)
    let h : ℕ → ℝ := fun n =>
      ∑ d ∈ Nat.divisors n, g d * (ArithmeticFunction.moebius (n / d) : ℝ)
    let ca : ℝ := ∑' d : ℕ, h (d + 1) / ((d + 1 : ℕ) : ℝ)
    Summable (fun d : ℕ => h (d + 1) / ((d + 1 : ℕ) : ℝ)) ∧
    0 < ca ∧
    Summable (fun q : ℕ =>
      if Q ≤ ((q + 1 : ℕ) : ℝ) then g (q + 1) / ((q + 1 : ℕ) : ℝ) ^ 4 else 0) ∧
    |(∑' q : ℕ,
        if Q ≤ ((q + 1 : ℕ) : ℝ) then g (q + 1) / ((q + 1 : ℕ) : ℝ) ^ 4 else 0) -
      ca / (3 * Q ^ 3)|
      ≤ C * ((Nat.divisors a).card : ℝ) * Real.rpow Q (σ - 4)) := by
  intro σ hs ht
  have hk (Q : ℝ) (hQ : 1 ≤ Q) (d : ℕ) (hd : 0 < d) (z : ℝ) :
      |z * TriangleF.tailKernel Q d - z/(d:ℝ) / (3*Q^3)| ≤
        |z| / (d:ℝ)^σ * (3 * Q^(σ - 4)) := by
    rw [TriangleF.tailKernel_eq hQ hd]
    exact TriangleF.scale_error (by positivity) (by linarith) hs ht
      (fun h => TriangleF.P_close h) (fun h => TriangleF.P_small h)
  obtain ⟨C,hC,hC'⟩ := TriangleF.final_tail σ hs ht hk
  refine ⟨C,hC,fun a Q ha hQ => ?_⟩
  have he : Real.rpow Q (σ - 4) = Q ^ (σ - 4) := rfl
  simpa only [he, TriangleF.h_apply, TriangleF.g, ArithmeticFunction.coe_mk]
    using hC' a Q ha hQ
