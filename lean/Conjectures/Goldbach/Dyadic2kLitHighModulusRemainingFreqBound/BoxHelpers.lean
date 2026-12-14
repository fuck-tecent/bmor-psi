import Conjectures.Goldbach.Dyadic2kLitHighModulusRemainingFreqReduction
import Conjectures.Goldbach.Dyadic2kLitHighModulusRemainingFreqBound.SubrootBilinear

open Finset Filter ArithmeticFunction
open scoped Classical ArithmeticFunction.zeta

namespace Goldbach.Dyadic2k.HighModulus.RemFreq
noncomputable section

/-- `w k <= ablRoughPrimeBound (2 ^ k)` for all `k >= 2`. -/
theorem w_le_ablRoughPrimeBound {k : ℕ} (hk : 2 ≤ k) :
    RemainingFreqReduction.Task3.Boxes.w k ≤ ablRoughPrimeBound ((2 ^ k : ℕ) : ℝ) := by
  unfold RemainingFreqReduction.Task3.Boxes.w ablRoughPrimeBound ablRoughCutoff
  apply Nat.le_floor
  let H : ℝ := ((2 ^ k : ℕ) : ℝ)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hlogH : Real.log H = (k : ℝ) * Real.log 2 := by
    dsimp only [H]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlogH_gt1 : 1 < Real.log H := by
    rw [hlogH]
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hll_pos : 0 < Real.log (Real.log H) := Real.log_pos hlogH_gt1
  let M : ℕ := 16 + Nat.log 2 (k + 1)
  have hMpos : (0 : ℝ) < M := by dsimp only [M]; positivity
  have hll_le_M : Real.log (Real.log H) ≤ (M : ℝ) := by
    have h1 : Real.log H ≤ (k : ℝ) := by rw [hlogH]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : (k : ℝ) < (2 : ℝ) ^ (Nat.log 2 (k + 1) + 1) := by
      have hnat : k + 1 < 2 ^ (Nat.log 2 (k + 1) + 1) :=
        Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k + 1)
      have hcast : ((k + 1 : ℕ) : ℝ) < ((2 ^ (Nat.log 2 (k + 1) + 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      linarith
    have h3 : Real.log (Real.log H) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 (k + 1) + 1)) :=
      Real.log_le_log (zero_lt_one.trans hlogH_gt1) (h1.trans h2.le)
    rw [Real.log_pow] at h3
    have h4 : ((Nat.log 2 (k + 1) + 1 : ℕ) : ℝ) * Real.log 2 ≤ (Nat.log 2 (k + 1) : ℝ) + 1 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (k + 1))]
    dsimp only [M]
    push_cast
    linarith
  have hsq : Real.log (Real.log H) ^ 2 ≤ (M : ℝ) ^ 2 :=
    pow_le_pow_left₀ hll_pos.le hll_le_M 2
  have hexp : (((k / M ^ 2 : ℕ) : ℝ) * Real.log 2) ≤ Real.log H / Real.log (Real.log H) ^ 2 := by
    have hdiv : ((k / M ^ 2 : ℕ) : ℝ) ≤ (k : ℝ) / (M : ℝ) ^ 2 := by
      rw [le_div_iff₀ (pow_pos hMpos 2)]
      exact_mod_cast Nat.div_mul_le_self k (M ^ 2)
    calc
      ((k / M ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ ((k : ℝ) / (M : ℝ) ^ 2) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hdiv hlog2_pos.le
      _ = Real.log H / (M : ℝ) ^ 2 := by rw [hlogH]; ring
      _ ≤ Real.log H / Real.log (Real.log H) ^ 2 :=
        div_le_div_of_nonneg_left (zero_le_one.trans hlogH_gt1.le) (pow_pos hll_pos 2) hsq
  have hpow : (((2 ^ (k / M ^ 2) : ℕ) : ℝ)) = Real.exp (((k / M ^ 2 : ℕ) : ℝ) * Real.log 2) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  rw [hpow]
  exact Real.exp_le_exp.mpr hexp

theorem rough_coprime_smallPrimeProduct {k n : ℕ} (hk : 2 ≤ k)
    (hr : ∀ q ∈ r3Primes (2 ^ k), ¬ q ∣ n) :
    n.Coprime (RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k) := by
  by_contra hnc
  obtain ⟨p, hp, hpn, hpf⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hple : p ≤ RemainingFreqReduction.Task3.Boxes.w k :=
    (hp.dvd_factorial).mp hpf
  have hmem : p ∈ r3Primes (2 ^ k) :=
    Nat.mem_primesLE.mpr ⟨hple.trans (w_le_ablRoughPrimeBound hk), hp⟩
  exact hr p hmem hpn

/-! ### Exact 8-slot divisor bound: `(sqfree^4 * zeta^4) n <= tau(n)^4` -/

def sqfreeNat : ArithmeticFunction ℕ :=
  ⟨fun n => if Squarefree n then 1 else 0, by simp⟩

theorem sqfreeNat_isMultiplicative : sqfreeNat.IsMultiplicative := by
  constructor
  · simp [sqfreeNat]
  · intro m n hcop
    simp only [sqfreeNat, ArithmeticFunction.coe_mk, Nat.squarefree_mul hcop]
    by_cases hm : Squarefree m <;> by_cases hn : Squarefree n <;> simp [hm, hn]

def tauPow4Nat : ArithmeticFunction ℕ :=
  ⟨fun n => n.divisors.card ^ 4, by simp⟩

theorem tauPow4Nat_isMultiplicative : tauPow4Nat.IsMultiplicative := by
  constructor
  · simp [tauPow4Nat]
  · intro m n hcop
    simp only [tauPow4Nat, ArithmeticFunction.coe_mk, hcop.card_divisors_mul, mul_pow]

theorem mul_apply_prime_pow (f g : ArithmeticFunction ℕ) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (f * g) (p ^ a) = ∑ i ∈ range (a + 1), f (p ^ i) * g (p ^ (a - i)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => f x * g y),
    Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : i ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hdiv : p ^ a / p ^ i = p ^ (a - i) := by
    rw [Nat.pow_div hle hp.pos]
  simp only [Function.Embedding.coeFn_mk, hdiv]

theorem zeta_sq_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ((ζ : ArithmeticFunction ℕ) * ζ) (p ^ a) = a + 1 := by
  rw [mul_apply_prime_pow _ _ hp a]
  have hterm : ∀ i ∈ range (a + 1), (ζ : ArithmeticFunction ℕ) (p ^ i) * (ζ : ArithmeticFunction ℕ) (p ^ (a - i)) = 1 := by
    intro i _
    simp only [ArithmeticFunction.zeta_apply, (pow_pos hp.pos _).ne', ite_false, mul_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

theorem six_mul_zeta_pow4_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    6 * ((ζ : ArithmeticFunction ℕ) ^ 4) (p ^ a) = (a + 1) * (a + 2) * (a + 3) := by
  have h4 : ((ζ : ArithmeticFunction ℕ) ^ 4) = ((ζ : ArithmeticFunction ℕ) * ζ) * (ζ * ζ) := by
    ring
  rw [h4, mul_apply_prime_pow _ _ hp a]
  simp only [zeta_sq_prime_pow hp]
  clear hp p
  induction a with
  | zero => simp
  | succ n ih =>
    have hsum : (∑ i ∈ range (n + 2), (i + 1) * (n + 1 - i + 1)) =
        (∑ i ∈ range (n + 1), (i + 1) * (n - i + 1)) + ∑ i ∈ range (n + 2), (i + 1) := by
      rw [Finset.sum_range_succ (fun i => (i + 1) * (n + 1 - i + 1)) (n + 1)]
      have hsub : (∑ i ∈ range (n + 1), (i + 1) * (n + 1 - i + 1)) =
          (∑ i ∈ range (n + 1), (i + 1) * (n - i + 1)) + ∑ i ∈ range (n + 1), (i + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hle : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
        have : n + 1 - i + 1 = (n - i + 1) + 1 := by omega
        rw [this]; ring
      rw [hsub, Finset.sum_range_succ (fun i => i + 1) (n + 1)]
      simp only [Nat.sub_self, zero_add, mul_one]
      omega
    have htri : 2 * ∑ i ∈ range (n + 2), (i + 1) = (n + 2) * (n + 3) := by
      clear ih hsum
      induction n with
      | zero => decide
      | succ m ihm =>
        rw [Finset.sum_range_succ, mul_add, ihm]
        ring
    rw [hsum, mul_add, ih]
    have h3 : 6 * ∑ i ∈ range (n + 2), (i + 1) = 3 * ((n + 2) * (n + 3)) := by omega
    rw [h3]
    ring

theorem sqfreeNat_mul_prime_pow (h : ArithmeticFunction ℕ) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (sqfreeNat * h) (p ^ a) = h (p ^ a) + if 1 ≤ a then h (p ^ (a - 1)) else 0 := by
  rw [mul_apply_prime_pow _ _ hp a]
  have hsq : ∀ i : ℕ, sqfreeNat (p ^ i) = if i ≤ 1 then 1 else 0 := by
    intro i
    unfold sqfreeNat
    simp only [ArithmeticFunction.coe_mk]
    cases i with
    | zero => simp
    | succ j =>
      cases j with
      | zero => simp [hp.squarefree]
      | succ m =>
        have hnsq : ¬ Squarefree (p ^ (m + 2)) := by
          intro hsf
          have hd : p * p ∣ p ^ (m + 2) := by
            rw [show m + 2 = 2 + m by omega, pow_add, pow_two]
            exact dvd_mul_right _ _
          exact hp.not_isUnit (hsf p hd)
        simp [hnsq]
  cases a with
  | zero => simp [hsq]
  | succ m =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest : ∑ i ∈ range m, sqfreeNat (p ^ (i + 1 + 1)) * h (p ^ (m + 1 - (i + 1 + 1))) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hsq]; simp
    rw [hrest, zero_add, hsq, hsq]
    simp [add_comm]

theorem sqfree_pow4_zeta_pow4_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (sqfreeNat ^ 4 * (ζ : ArithmeticFunction ℕ) ^ 4) (p ^ a) ≤ (a + 1) ^ 4 := by
  let u0 : ℕ → ℕ := fun n => ((ζ : ArithmeticFunction ℕ) ^ 4) (p ^ n)
  let u1 : ℕ → ℕ := fun n => (sqfreeNat * (ζ : ArithmeticFunction ℕ) ^ 4) (p ^ n)
  let u2 : ℕ → ℕ := fun n => (sqfreeNat ^ 2 * (ζ : ArithmeticFunction ℕ) ^ 4) (p ^ n)
  let u3 : ℕ → ℕ := fun n => (sqfreeNat ^ 3 * (ζ : ArithmeticFunction ℕ) ^ 4) (p ^ n)
  let u4 : ℕ → ℕ := fun n => (sqfreeNat ^ 4 * (ζ : ArithmeticFunction ℕ) ^ 4) (p ^ n)
  have hu0 : ∀ n, 6 * u0 n = (n + 1) * (n + 2) * (n + 3) := six_mul_zeta_pow4_prime_pow hp
  have hu1 : ∀ n, u1 n = u0 n + if 1 ≤ n then u0 (n - 1) else 0 :=
    fun n => sqfreeNat_mul_prime_pow _ hp n
  have hu2 : ∀ n, u2 n = u1 n + if 1 ≤ n then u1 (n - 1) else 0 := by
    intro n
    have : sqfreeNat ^ 2 * (ζ : ArithmeticFunction ℕ) ^ 4 =
        sqfreeNat * (sqfreeNat * (ζ : ArithmeticFunction ℕ) ^ 4) := by ring
    dsimp only [u2, u1]; rw [this]; exact sqfreeNat_mul_prime_pow _ hp n
  have hu3 : ∀ n, u3 n = u2 n + if 1 ≤ n then u2 (n - 1) else 0 := by
    intro n
    have : sqfreeNat ^ 3 * (ζ : ArithmeticFunction ℕ) ^ 4 =
        sqfreeNat * (sqfreeNat ^ 2 * (ζ : ArithmeticFunction ℕ) ^ 4) := by ring
    dsimp only [u3, u2]; rw [this]; exact sqfreeNat_mul_prime_pow _ hp n
  have hu4 : ∀ n, u4 n = u3 n + if 1 ≤ n then u3 (n - 1) else 0 := by
    intro n
    have : sqfreeNat ^ 4 * (ζ : ArithmeticFunction ℕ) ^ 4 =
        sqfreeNat * (sqfreeNat ^ 3 * (ζ : ArithmeticFunction ℕ) ^ 4) := by ring
    dsimp only [u4, u3]; rw [this]; exact sqfreeNat_mul_prime_pow _ hp n
  change u4 a ≤ (a + 1) ^ 4
  by_cases ha : a < 4
  · have h0 := hu0 0; have h1 := hu0 1; have h2 := hu0 2; have h3 := hu0 3
    have h21 : 2 - 1 = 1 := rfl
    have h31 : 3 - 1 = 2 := rfl
    have h10 := hu1 0; simp only [show ¬(1 ≤ 0) by decide, ite_false] at h10
    have h11 := hu1 1; simp only [show (1 ≤ 1) by decide, ite_true, Nat.sub_self] at h11
    have h12 := hu1 2; simp only [show (1 ≤ 2) by decide, ite_true, h21] at h12
    have h13 := hu1 3; simp only [show (1 ≤ 3) by decide, ite_true, h31] at h13
    have h20 := hu2 0; simp only [show ¬(1 ≤ 0) by decide, ite_false] at h20
    have h21' := hu2 1; simp only [show (1 ≤ 1) by decide, ite_true, Nat.sub_self] at h21'
    have h22 := hu2 2; simp only [show (1 ≤ 2) by decide, ite_true, h21] at h22
    have h23 := hu2 3; simp only [show (1 ≤ 3) by decide, ite_true, h31] at h23
    have h30 := hu3 0; simp only [show ¬(1 ≤ 0) by decide, ite_false] at h30
    have h31' := hu3 1; simp only [show (1 ≤ 1) by decide, ite_true, Nat.sub_self] at h31'
    have h32 := hu3 2; simp only [show (1 ≤ 2) by decide, ite_true, h21] at h32
    have h33 := hu3 3; simp only [show (1 ≤ 3) by decide, ite_true, h31] at h33
    have h40 := hu4 0; simp only [show ¬(1 ≤ 0) by decide, ite_false] at h40
    have h41 := hu4 1; simp only [show (1 ≤ 1) by decide, ite_true, Nat.sub_self] at h41
    have h42 := hu4 2; simp only [show (1 ≤ 2) by decide, ite_true, h21] at h42
    have h43 := hu4 3; simp only [show (1 ≤ 3) by decide, ite_true, h31] at h43
    interval_cases a <;> omega
  · have hm0 : ∀ n m, n ≤ m → u0 n ≤ u0 m := by
      intro n m hnm
      have h1 := hu0 n; have h2 := hu0 m
      have h3 : (n + 1) * (n + 2) * (n + 3) ≤ (m + 1) * (m + 2) * (m + 3) := by gcongr
      omega
    have hle1 : ∀ n, u1 n ≤ 2 * u0 n := by
      intro n; rw [hu1 n]; split_ifs
      · have := hm0 (n - 1) n (by omega); omega
      · omega
    have hle2 : ∀ n, u2 n ≤ 4 * u0 n := by
      intro n; rw [hu2 n]; split_ifs
      · have := hle1 n; have := hle1 (n - 1); have := hm0 (n - 1) n (by omega); omega
      · have := hle1 n; omega
    have hle3 : ∀ n, u3 n ≤ 8 * u0 n := by
      intro n; rw [hu3 n]; split_ifs
      · have := hle2 n; have := hle2 (n - 1); have := hm0 (n - 1) n (by omega); omega
      · have := hle2 n; omega
    have hle4 : u4 a ≤ 16 * u0 a := by
      rw [hu4 a]; split_ifs
      · have := hle3 a; have := hle3 (a - 1); have := hm0 (a - 1) a (by omega); omega
      · have := hle3 a; omega
    have hpoly : 16 * ((a + 1) * (a + 2) * (a + 3)) ≤ 6 * (a + 1) ^ 4 := by
      obtain ⟨b, rfl⟩ : ∃ b, a = b + 4 := ⟨a - 4, by omega⟩
      have h1 : 16 * ((b + 4 + 1) * (b + 4 + 2) * (b + 4 + 3)) ≤ 6 * (b + 4 + 1) ^ 4 := by
        zify
        nlinarith [sq_nonneg (b : ℤ), mul_nonneg (Nat.cast_nonneg (α := ℤ) b) (sq_nonneg (b : ℤ))]
      exact h1
    have h6 := hu0 a
    omega

theorem sqfree_pow4_zeta_pow4_le_tau_pow4 (n : ℕ) :
    (sqfreeNat ^ 4 * (ζ : ArithmeticFunction ℕ) ^ 4) n ≤ n.divisors.card ^ 4 := by
  let f : ArithmeticFunction ℕ := sqfreeNat ^ 4 * (ζ : ArithmeticFunction ℕ) ^ 4
  have hf : f.IsMultiplicative := by
    have hsq : (sqfreeNat ^ 4).IsMultiplicative := by
      have h2 := sqfreeNat_isMultiplicative.mul sqfreeNat_isMultiplicative
      have h4 := h2.mul h2
      simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using h4
    have hz : ((ζ : ArithmeticFunction ℕ) ^ 4).IsMultiplicative := by
      have h2 := ArithmeticFunction.isMultiplicative_zeta.mul ArithmeticFunction.isMultiplicative_zeta
      have h4 := h2.mul h2
      simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using h4
    exact hsq.mul hz
  change f n ≤ tauPow4Nat n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [f, tauPow4Nat]
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [hf.map_one, tauPow4Nat_isMultiplicative.map_one]
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn1
    have hpd : p ∣ n := Nat.minFac_dvd n
    let a := n.factorization p
    have ha : 0 < a := hp.factorization_pos_of_dvd hn0 hpd
    have hpa_dvd : p ^ a ∣ n := Nat.ordProj_dvd n p
    let m := n / p ^ a
    have hm_mul : p ^ a * m = n := Nat.mul_div_cancel' hpa_dvd
    have hcop : (p ^ a).Coprime m := by
      refine Nat.Coprime.pow_left a ?_
      rw [hp.coprime_iff_not_dvd]
      exact Nat.not_dvd_ordCompl hp hn0
    have hm_lt : m < n := by
      have hpa_gt1 : 1 < p ^ a := one_lt_pow₀ hp.one_lt ha.ne'
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpa_dvd) (pow_pos hp.pos a)
      calc
        m = 1 * m := (one_mul m).symm
        _ < p ^ a * m := Nat.mul_lt_mul_of_pos_right hpa_gt1 hm_pos
        _ = n := hm_mul
    rw [← hm_mul, hf.map_mul_of_coprime hcop, tauPow4Nat_isMultiplicative.map_mul_of_coprime hcop]
    have hcard : tauPow4Nat (p ^ a) = (a + 1) ^ 4 := by
      simp [tauPow4Nat, Nat.divisors_prime_pow hp]
    rw [hcard]
    exact Nat.mul_le_mul (sqfree_pow4_zeta_pow4_prime_pow hp a) (ih m hm_lt)

/-! ### Slot-product divisor envelope for `j <= 3` -/

theorem mul_abs_le_of_bounds {f g : ArithmeticFunction ℝ} {F G : ArithmeticFunction ℕ}
    {C D : ℝ} (hC : 0 ≤ C) (_hD : 0 ≤ D)
    (hf : ∀ n, |f n| ≤ C * (F n : ℝ)) (hg : ∀ n, |g n| ≤ D * (G n : ℝ)) (n : ℕ) :
    |(f * g) n| ≤ (C * D) * (((F * G) n : ℕ) : ℝ) := by
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Nat.cast_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [abs_mul, Nat.cast_mul]
  calc
    |f p.1| * |g p.2| ≤ (C * (F p.1 : ℝ)) * (D * (G p.2 : ℝ)) :=
      mul_le_mul (hf p.1) (hg p.2) (abs_nonneg _) (by positivity)
    _ = C * D * ((F p.1 : ℝ) * (G p.2 : ℝ)) := by ring

theorem prod_abs_le_of_bounds {ι : Type*} (s : Finset ι)
    (f : ι → ArithmeticFunction ℝ) (F : ι → ArithmeticFunction ℕ) (C : ι → ℝ)
    (hC : ∀ i ∈ s, 0 ≤ C i) (hf : ∀ i ∈ s, ∀ n, |f i n| ≤ C i * (F i n : ℝ)) (n : ℕ) :
    |(∏ i ∈ s, f i) n| ≤ (∏ i ∈ s, C i) * (((∏ i ∈ s, F i) n : ℕ) : ℝ) := by
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Finset.prod_empty, one_mul]
    simp only [ArithmeticFunction.one_apply]
    split_ifs <;> norm_num
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_abs_le_of_bounds (hC a (mem_insert_self a s))
      (Finset.prod_nonneg fun i hi => hC i (mem_insert_of_mem hi))
      (hf a (mem_insert_self a s))
      (ih (fun i hi => hC i (mem_insert_of_mem hi)) (fun i hi => hf i (mem_insert_of_mem hi))) n

theorem slot_prod_le_log_tau4 {j H : ℕ} (hj : j ≤ 3) (hL : 1 ≤ Real.log H)
    (t : Finset (RemainingFreqReduction.Task3.Boxes.slots j))
    (f : RemainingFreqReduction.Task3.Boxes.slots j → ArithmeticFunction ℝ)
    (hf : ∀ i ∈ t, ∀ n,
      |f i n| ≤
        (match i with
         | .inl _ => Real.log H * ((ζ : ArithmeticFunction ℕ) n : ℝ)
         | .inr (.inl _) => 1 * (sqfreeNat n : ℝ)
         | .inr (.inr _) => 1 * ((ζ : ArithmeticFunction ℕ) n : ℝ))) (n : ℕ) :
    |(∏ i ∈ t, f i) n| ≤ Real.log H * (n.divisors.card : ℝ) ^ 4 := by
  let C : RemainingFreqReduction.Task3.Boxes.slots j → ℝ := fun i =>
    match i with
    | .inl _ => Real.log H
    | .inr (.inl _) => 1
    | .inr (.inr _) => 1
  let F : RemainingFreqReduction.Task3.Boxes.slots j → ArithmeticFunction ℕ := fun i =>
    match i with
    | .inl _ => ζ
    | .inr (.inl _) => sqfreeNat
    | .inr (.inr _) => ζ
  have hbase := prod_abs_le_of_bounds t f F C
    (fun i _ => by rcases i with _ | _ | _ <;> dsimp only [C] <;> positivity)
    (fun i hi m => by rcases i with _ | _ | _ <;> exact hf _ hi m) n
  have hCprod : (∏ i ∈ t, C i) ≤ Real.log H := by
    by_cases hinl : (Sum.inl () : RemainingFreqReduction.Task3.Boxes.slots j) ∈ t
    · rw [← Finset.mul_prod_erase t C hinl]
      have hrest : (∏ i ∈ t.erase (Sum.inl ()), C i) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hne := (mem_erase.mp hi).1
        rcases i with ⟨⟩ | _ | _
        · exact absurd rfl hne
        · rfl
        · rfl
      rw [hrest, mul_one]
    · have hall : (∏ i ∈ t, C i) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        rcases i with ⟨⟩ | _ | _
        · exact absurd hi hinl
        · rfl
        · rfl
      rw [hall]; exact hL
  -- Count sqfree and zeta factors in t
  let tMu := t.filter (fun i => match i with | .inr (.inl _) => True | _ => False)
  let tZ := t.filter (fun i => match i with | .inr (.inl _) => False | _ => True)
  have hdisj : Disjoint tMu tZ := by
    refine Finset.disjoint_left.mpr fun i h1 h2 => ?_
    have hm := (mem_filter.mp h1).2
    have hz := (mem_filter.mp h2).2
    rcases i with _ | _ | _ <;> simp at hm hz
  have hunion : t = tMu ∪ tZ := by
    ext i; simp only [tMu, tZ, mem_union, mem_filter]
    rcases i with _ | _ | _ <;> tauto
  have hFprod : (∏ i ∈ t, F i) = sqfreeNat ^ tMu.card * (ζ : ArithmeticFunction ℕ) ^ tZ.card := by
    rw [hunion, Finset.prod_union hdisj]
    congr 1
    · calc
        ∏ i ∈ tMu, F i = ∏ _i ∈ tMu, sqfreeNat := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hm := (mem_filter.mp hi).2
          rcases i with _ | _ | _ <;> simp at hm ⊢; rfl
        _ = sqfreeNat ^ tMu.card := Finset.prod_const _
    · calc
        ∏ i ∈ tZ, F i = ∏ _i ∈ tZ, (ζ : ArithmeticFunction ℕ) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hz := (mem_filter.mp hi).2
          rcases i with _ | _ | _ <;> simp at hz ⊢ <;> rfl
        _ = (ζ : ArithmeticFunction ℕ) ^ tZ.card := Finset.prod_const _
  have hcardMu : tMu.card ≤ 4 := by
    have hsub : tMu ⊆ (univ : Finset (Fin (j + 1))).image (fun a => Sum.inr (Sum.inl a)) := by
      intro i hi
      have hm := (mem_filter.mp hi).2
      rcases i with _ | a | _
      · simp at hm
      · exact mem_image.mpr ⟨a, mem_univ a, rfl⟩
      · simp at hm
    calc
      tMu.card ≤ ((univ : Finset (Fin (j + 1))).image (fun a => Sum.inr (Sum.inl a))).card :=
        card_le_card hsub
      _ ≤ (univ : Finset (Fin (j + 1))).card := card_image_le
      _ = j + 1 := by simp
      _ ≤ 4 := by omega
  have hcardZ : tZ.card ≤ 4 := by
    have hsub : tZ ⊆ insert (Sum.inl ()) ((univ : Finset (Fin j)).image (fun a => Sum.inr (Sum.inr a))) := by
      intro i hi
      have hz := (mem_filter.mp hi).2
      rcases i with ⟨⟩ | _ | a
      · exact mem_insert_self _ _
      · simp at hz
      · exact mem_insert_of_mem (mem_image.mpr ⟨a, mem_univ a, rfl⟩)
    calc
      tZ.card ≤ (insert (Sum.inl ()) ((univ : Finset (Fin j)).image (fun a => Sum.inr (Sum.inr a)))).card :=
        card_le_card hsub
      _ ≤ 1 + ((univ : Finset (Fin j)).image (fun a => Sum.inr (Sum.inr a))).card := by
        have := card_insert_le (Sum.inl () : RemainingFreqReduction.Task3.Boxes.slots j)
          ((univ : Finset (Fin j)).image (fun a => Sum.inr (Sum.inr a)))
        omega
      _ ≤ 1 + (univ : Finset (Fin j)).card := Nat.add_le_add_left card_image_le 1
      _ = 1 + j := by simp
      _ ≤ 4 := by omega
  have hmono_one : ∀ (A B : ArithmeticFunction ℕ), B 1 = 1 → ∀ m, A m ≤ (A * B) m := by
    intro A B hB1 m
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rw [ArithmeticFunction.mul_apply]
    have hmem : (m, 1) ∈ m.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one m, hm⟩
    have hle := Finset.single_le_sum (f := fun p : ℕ × ℕ => A p.1 * B p.2) (fun _ _ => Nat.zero_le _) hmem
    simpa only [hB1, mul_one] using hle
  have hpow_le : ∀ (A B : ArithmeticFunction ℕ), B 1 = 1 → ∀ a b, a ≤ b → ∀ m,
      (A * B ^ a) m ≤ (A * B ^ b) m := by
    intro A B hB1 a b hab
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction c with
    | zero => intro m; simp
    | succ d ih =>
      intro m
      refine Nat.le_trans (ih m) ?_
      rw [Nat.add_succ, pow_succ, ← mul_assoc]
      exact hmono_one _ B hB1 m
  have hFle : ((∏ i ∈ t, F i) n) ≤ (sqfreeNat ^ 4 * (ζ : ArithmeticFunction ℕ) ^ 4) n := by
    rw [hFprod]
    have h1 : (sqfreeNat ^ tMu.card * (ζ : ArithmeticFunction ℕ) ^ tZ.card) n ≤
        (sqfreeNat ^ tMu.card * (ζ : ArithmeticFunction ℕ) ^ 4) n :=
      hpow_le _ ζ (by simp) _ _ hcardZ n
    have h2 : (sqfreeNat ^ tMu.card * (ζ : ArithmeticFunction ℕ) ^ 4) n ≤
        (sqfreeNat ^ 4 * (ζ : ArithmeticFunction ℕ) ^ 4) n := by
      rw [mul_comm (sqfreeNat ^ tMu.card), mul_comm (sqfreeNat ^ 4)]
      exact hpow_le _ sqfreeNat (by simp [sqfreeNat]) _ _ hcardMu n
    exact h1.trans h2
  have hFtau : (((∏ i ∈ t, F i) n : ℕ) : ℝ) ≤ (n.divisors.card : ℝ) ^ 4 := by
    exact_mod_cast hFle.trans (sqfree_pow4_zeta_pow4_le_tau_pow4 n)
  exact hbase.trans (mul_le_mul hCprod hFtau (Nat.cast_nonneg _) (by linarith))

theorem long_side_coprime_bound {H : ℕ} (hL : 1 ≤ Real.log H)
    {Bs Br : ArithmeticFunction ℝ}
    (hs_supp : ∀ m, Bs m ≠ 0 → smoothMask (r3Primes H : Set ℕ) m = 1)
    (hr_supp : ∀ m, Br m ≠ 0 → roughMask (r3Primes H : Set ℕ) m = 1)
    (hs_bd : ∀ m, |Bs m| ≤ Real.log H * (m.divisors.card : ℝ) ^ 4)
    (hr_bd : ∀ m, |Br m| ≤ Real.log H * (m.divisors.card : ℝ) ^ 4) (m : ℕ) :
    |(Bs * Br) m| ≤ (Real.log H * (m.divisors.card : ℝ)) ^ 7 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [ArithmeticFunction.map_zero, abs_zero]; positivity
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
  have hfac := r3_factors H hmpos
  have heq : (Bs * Br) m = Bs (r3S H m) * Br (r3T H m) := by
    rw [ArithmeticFunction.mul_apply, Finset.sum_eq_single (r3S H m, r3T H m)]
    · rintro ⟨a, b⟩ hab hne
      by_contra hnz
      have ha : Bs a ≠ 0 := left_ne_zero_of_mul hnz
      have hb : Br b ≠ 0 := right_ne_zero_of_mul hnz
      obtain ⟨h1, h2⟩ := r3_factor_unique (hs_supp a ha) (hr_supp b hb)
      rw [(Nat.mem_divisorsAntidiagonal.mp hab).1] at h1 h2
      exact hne (Prod.ext h1.symm h2.symm)
    · intro hnot
      exact False.elim (hnot (Nat.mem_divisorsAntidiagonal.mpr ⟨hfac.2.2.2.1, hm0⟩))
  rw [heq, abs_mul]
  have hcop : (r3S H m).Coprime (r3T H m) := r3_factor_coprime H hmpos
  have htau : (r3S H m).divisors.card * (r3T H m).divisors.card = m.divisors.card := by
    rw [← hcop.card_divisors_mul, hfac.2.2.2.1]
  have h1 : |Bs (r3S H m)| * |Br (r3T H m)| ≤ (Real.log H) ^ 2 * (m.divisors.card : ℝ) ^ 4 := by
    calc
      _ ≤ (Real.log H * ((r3S H m).divisors.card : ℝ) ^ 4) *
          (Real.log H * ((r3T H m).divisors.card : ℝ) ^ 4) :=
        mul_le_mul (hs_bd _) (hr_bd _) (abs_nonneg _) (by positivity)
      _ = (Real.log H) ^ 2 * (((r3S H m).divisors.card * (r3T H m).divisors.card : ℕ) : ℝ) ^ 4 := by
        rw [Nat.cast_mul, mul_pow]; ring
      _ = (Real.log H) ^ 2 * (m.divisors.card : ℝ) ^ 4 := by rw [htau]
  have htau1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨m, Nat.mem_divisors_self m hm0⟩)
  refine h1.trans ?_
  rw [mul_pow]
  exact mul_le_mul (pow_le_pow_right₀ hL (by decide)) (pow_le_pow_right₀ htau1 (by decide))
    (by positivity) (by positivity)

theorem short_energy_527 {H N : ℕ} (hN : 0 < N) (h2NH : 2 * N ≤ H) (hL : 2 ≤ Real.log H)
    {A : ArithmeticFunction ℝ} (hA : R4Envelope H 4 A) (r : ℕ) :
    (∑ n ∈ Ioc N (2 * N), ‖hbMasked r (fun n => (A n : ℂ)) n‖ ^ 2) ≤ (N : ℝ) * (Real.log H) ^ 527 := by
  have hE := hA.energy (X := 2 * N) (by omega) h2NH (Ioc_subset_Ioc_left (Nat.zero_le N)) r
  have h1 : 1 + Real.log H ≤ (Real.log H) ^ 2 := by nlinarith only [hL]
  have h2 : (2 : ℝ) * ((Real.log H) ^ 2) ^ r4EnergyLoss 4 ≤ (Real.log H) ^ 527 := by
    rw [← pow_mul]
    have hpow : 2 * r4EnergyLoss 4 = 526 := by unfold r4EnergyLoss; decide
    rw [hpow]
    calc
      2 * (Real.log H) ^ 526 ≤ Real.log H * (Real.log H) ^ 526 := by gcongr
      _ = (Real.log H) ^ 527 := by rw [← pow_succ']
  refine hE.trans ?_
  rw [Nat.cast_mul, Nat.cast_ofNat]
  calc
    2 * (N : ℝ) * (1 + Real.log H) ^ r4EnergyLoss 4
      ≤ 2 * (N : ℝ) * ((Real.log H) ^ 2) ^ r4EnergyLoss 4 := by gcongr
    _ = (N : ℝ) * (2 * ((Real.log H) ^ 2) ^ r4EnergyLoss 4) := by ring
    _ ≤ (N : ℝ) * (Real.log H) ^ 527 := by gcongr

/-! ### Greedy middle subset for `not oneSmooth` boxes -/

theorem greedy_middle_subset {j k : ℕ} (d : RemainingFreqReduction.Task3.Boxes.slots j → ℕ)
    (hL2 : k < 2 * ∑ i, d i) (hLk : ∑ i, d i ≤ k)
    (hmu : ∀ i, ¬ RemainingFreqReduction.Task3.R2Boxes.smoothSlot i → 4 * d i ≤ k)
    (hns : ¬ RemainingFreqReduction.Task3.R2Boxes.oneSmooth k d) :
    ∃ t : Finset (RemainingFreqReduction.Task3.Boxes.slots j),
      (∑ i, d i) ≤ 3 * (∑ i ∈ t, d i) ∧ 2 * (∑ i ∈ t, d i) ≤ (∑ i, d i) := by
  set L := ∑ i, d i
  by_cases hbig : ∃ i, L ≤ 3 * d i
  · obtain ⟨i, hi⟩ := hbig
    by_cases hhalf : 2 * d i ≤ L
    · exact ⟨{i}, by simpa using hi, by simpa using hhalf⟩
    · have hgt : L < 2 * d i := by omega
      have hsm : RemainingFreqReduction.Task3.R2Boxes.smoothSlot i := by
        by_contra hnsm
        have := hmu i hnsm
        omega
      have hno : ¬ (100 * L ≤ 100 * d i + 43 * k) := fun h => hns ⟨i, hsm, h⟩
      have hcomp : ∑ z ∈ ({i} : Finset (RemainingFreqReduction.Task3.Boxes.slots j))ᶜ, d z = L - d i := by
        have hsum : d i + ∑ z ∈ ({i} : Finset (RemainingFreqReduction.Task3.Boxes.slots j))ᶜ, d z = L := by
          simpa only [Finset.sum_singleton] using
            Finset.sum_add_sum_compl ({i} : Finset (RemainingFreqReduction.Task3.Boxes.slots j)) d
        omega
      refine ⟨({i} : Finset (RemainingFreqReduction.Task3.Boxes.slots j))ᶜ, ?_, ?_⟩ <;> rw [hcomp] <;> omega
  · push Not at hbig
    -- Every element satisfies 3 * d i < L. Take a minimal subset with L <= 3 * sum.
    have hex : ∃ s : Finset (RemainingFreqReduction.Task3.Boxes.slots j), L ≤ 3 * ∑ i ∈ s, d i :=
      ⟨univ, by omega⟩
    let Sset := (univ : Finset (Finset (RemainingFreqReduction.Task3.Boxes.slots j))).filter
      (fun s => L ≤ 3 * ∑ i ∈ s, d i)
    have hSne : Sset.Nonempty := by
      obtain ⟨s, hs⟩ := hex
      exact ⟨s, mem_filter.mpr ⟨mem_univ s, hs⟩⟩
    obtain ⟨t, htmem, htmin⟩ := Finset.exists_min_image Sset Finset.card hSne
    have htL : L ≤ 3 * ∑ i ∈ t, d i := (mem_filter.mp htmem).2
    by_cases hhalf : 2 * (∑ i ∈ t, d i) ≤ L
    · exact ⟨t, htL, hhalf⟩
    · have htne : t.Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at htL
        omega
      obtain ⟨i, hi⟩ := htne
      have herase_lt : 3 * (∑ z ∈ t.erase i, d z) < L := by
        by_contra hge
        have hmem' : t.erase i ∈ Sset := mem_filter.mpr ⟨mem_univ _, by omega⟩
        have hcard := htmin (t.erase i) hmem'
        have hlt := Finset.card_erase_lt_of_mem hi
        omega
      have hsum_t : ∑ z ∈ t, d z = (∑ z ∈ t.erase i, d z) + d i := by
        rw [← Finset.add_sum_erase t d hi]; omega
      have hcompl : (∑ z ∈ tᶜ, d z) = L - ∑ z ∈ t, d z := by
        have := Finset.sum_add_sum_compl t d; omega
      have hdi : 3 * d i < L := hbig i
      refine ⟨tᶜ, ?_, ?_⟩ <;> rw [hcompl] <;> omega

/-! ### Straddling and high-smooth cardinality bounds -/

def straddlingSet (H : ℕ) (ρ : ℝ) (X : ℕ) : Finset ℕ :=
  (Ico 1 H).filter (fun n => ∃ m ∈ n.divisors,
    (1 : ℝ) < 3 * ρ * X ∧ (X : ℝ) / (1 + ρ) ^ 2 ≤ m ∧ (m : ℝ) < (1 + ρ) ^ 2 * X)

theorem mem_straddlingSet_of_straddle {H X n m m1 m2 : ℕ} {ρ L : ℝ}
    (hρ0 : 0 < ρ) (hρ4 : ρ ≤ 1 / 4) (hL : 0 < L)
    (hn1 : 1 ≤ n) (hnH : n < H) (hmdvd : m ∣ n)
    (hm_lo : L ≤ m) (hm_hi : (m : ℝ) < (1 + ρ) ^ 2 * L)
    (hm1_lo : L ≤ m1) (hm2_hi : (m2 : ℝ) < (1 + ρ) ^ 2 * L)
    (h1X : m1 < X) (hX2 : X ≤ m2) :
    n ∈ straddlingSet H ρ X := by
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hn1, hnH⟩, m, Nat.mem_divisors.mpr ⟨hmdvd, by omega⟩, ?_, ?_, ?_⟩
  · have hstep : (m1 : ℝ) + 1 ≤ m2 := by exact_mod_cast (show m1 + 1 ≤ m2 by omega)
    have hdiff : (1 : ℝ) < ((1 + ρ) ^ 2 - 1) * L := by linarith
    have h3 : (1 + ρ) ^ 2 - 1 ≤ 3 * ρ := by nlinarith
    have hLltX : L < X := hm1_lo.trans_lt (by exact_mod_cast h1X)
    have h1 : (1 : ℝ) < 3 * ρ * L := hdiff.trans_le (mul_le_mul_of_nonneg_right h3 hL.le)
    exact h1.trans (mul_lt_mul_of_pos_left hLltX (by positivity))
  · rw [div_le_iff₀ (by positivity)]
    have hXlt : (X : ℝ) < (1 + ρ) ^ 2 * L := (show (X : ℝ) ≤ m2 by exact_mod_cast hX2).trans_lt hm2_hi
    have h1 : (1 + ρ) ^ 2 * L ≤ m * (1 + ρ) ^ 2 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hm_lo (by positivity)
    exact hXlt.le.trans h1
  · have hLltX : L < X := hm1_lo.trans_lt (by exact_mod_cast h1X)
    exact hm_hi.trans (mul_lt_mul_of_pos_left hLltX (by positivity))

theorem straddlingSet_card_le {H X : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ4 : ρ ≤ 1 / 4) (hX : 1 ≤ X) :
    ((straddlingSet H ρ X).card : ℝ) ≤ 16 * ρ * H := by
  by_cases hsmall : 3 * ρ * X ≤ 1
  · have hemp : straddlingSet H ρ X = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro n hn
      obtain ⟨_, m, _, hgt, _, _⟩ := mem_filter.mp hn
      linarith
    rw [hemp, card_empty, Nat.cast_zero]; positivity
  · push Not at hsmall
    let Mset := (Ioc 0 H).filter (fun m : ℕ => (X : ℝ) / (1 + ρ) ^ 2 ≤ (m : ℝ) ∧ (m : ℝ) < (1 + ρ) ^ 2 * X)
    have hsub : straddlingSet H ρ X ⊆ Mset.biUnion (fun m => (Ioc 0 (H / m)).image (fun u => m * u)) := by
      intro n hn
      obtain ⟨hnI, m, hmd, _, hmlo, hmhi⟩ := mem_filter.mp hn
      obtain ⟨hn1, hnH⟩ := mem_Ico.mp hnI
      have hmpos : 0 < m := Nat.pos_of_mem_divisors hmd
      have hmdvd : m ∣ n := Nat.dvd_of_mem_divisors hmd
      have hmH : m ≤ H := (Nat.le_of_dvd hn1 hmdvd).trans hnH.le
      have hmul : m * (n / m) = n := Nat.mul_div_cancel' hmdvd
      have hupos : 0 < n / m := by
        by_contra h; have hz : n / m = 0 := Nat.eq_zero_of_not_pos h
        rw [hz, mul_zero] at hmul; omega
      have huH : n / m ≤ H / m := Nat.div_le_div_right hnH.le
      exact mem_biUnion.mpr ⟨m, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hmpos, hmH⟩, hmlo, hmhi⟩,
        mem_image.mpr ⟨n / m, mem_Ioc.mpr ⟨hupos, huH⟩, hmul⟩⟩
    have hMcard : (Mset.card : ℝ) ≤ 8 * ρ * X := by
      let a := ⌈(X : ℝ) / (1 + ρ) ^ 2⌉₊
      let b := ⌊(1 + ρ) ^ 2 * X⌋₊
      have hMsub : Mset ⊆ Icc a b := by
        intro m hm
        obtain ⟨_, hmlo, hmhi⟩ := mem_filter.mp hm
        exact mem_Icc.mpr ⟨Nat.ceil_le.mpr hmlo, Nat.le_floor hmhi.le⟩
      have hcard : Mset.card ≤ (Icc a b).card := card_le_card hMsub
      by_cases hab : a ≤ b
      · have hIcc' : ((Icc a b).card : ℝ) ≤ (b : ℝ) + 1 - a := by
          rw [Nat.card_Icc, Nat.cast_sub (by omega : a ≤ b + 1), Nat.cast_add, Nat.cast_one]
        have ha : (X : ℝ) / (1 + ρ) ^ 2 ≤ a := Nat.le_ceil _
        have hb : (b : ℝ) ≤ (1 + ρ) ^ 2 * X := Nat.floor_le (by positivity)
        have hinv : 1 - 2 * ρ ≤ 1 / (1 + ρ) ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith [sq_nonneg ρ]
        have hlow : (1 - 2 * ρ) * X ≤ (X : ℝ) / (1 + ρ) ^ 2 := by
          rw [div_eq_mul_inv, mul_comm (X : ℝ)]
          exact (mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg X)).trans_eq (by ring)
        have hhigh : (1 + ρ) ^ 2 * X ≤ (1 + 3 * ρ) * X := by
          have : (1 + ρ) ^ 2 ≤ 1 + 3 * ρ := by nlinarith
          exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg X)
        have hmc : (Mset.card : ℝ) ≤ (Icc a b).card := by exact_mod_cast hcard
        linarith
      · have hemp : Icc a b = ∅ := Finset.Icc_eq_empty hab
        rw [hemp, card_empty] at hcard
        have : Mset.card = 0 := Nat.le_zero.mp hcard
        rw [this, Nat.cast_zero]; positivity
    have hstep : ((straddlingSet H ρ X).card : ℝ) ≤ ∑ m ∈ Mset, 2 * (H : ℝ) / X := by
      have h1 : (straddlingSet H ρ X).card ≤ ∑ m ∈ Mset, ((Ioc 0 (H / m)).image (fun u => m * u)).card :=
        (card_le_card hsub).trans card_biUnion_le
      calc
        ((straddlingSet H ρ X).card : ℝ) ≤ ∑ m ∈ Mset, (((Ioc 0 (H / m)).image (fun u => m * u)).card : ℝ) := by
          exact_mod_cast h1
        _ ≤ ∑ m ∈ Mset, ((H / m : ℕ) : ℝ) := by
          refine sum_le_sum fun m _ => ?_
          have := card_image_le (s := Ioc 0 (H / m)) (f := fun u => m * u)
          rw [Nat.card_Ioc, Nat.sub_zero] at this
          exact_mod_cast this
        _ ≤ ∑ m ∈ Mset, 2 * (H : ℝ) / X := by
          refine sum_le_sum fun m hm => ?_
          have hmpos : 0 < m := (mem_Ioc.mp (mem_filter.mp hm).1).1
          have hmlo : (X : ℝ) / (1 + ρ) ^ 2 ≤ m := (mem_filter.mp hm).2.1
          have hXpos : (0 : ℝ) < X := by exact_mod_cast hX
          have hmhalf : (X : ℝ) / 2 ≤ m := by
            have h2 : (1 + ρ) ^ 2 ≤ 2 := by nlinarith
            exact (div_le_div_of_nonneg_left hXpos.le (by positivity) h2).trans hmlo
          have hdiv : ((H / m : ℕ) : ℝ) ≤ (H : ℝ) / m := by
            rw [le_div_iff₀ (by exact_mod_cast hmpos)]; exact_mod_cast Nat.div_mul_le_self H m
          calc
            ((H / m : ℕ) : ℝ) ≤ (H : ℝ) / m := hdiv
            _ ≤ (H : ℝ) / ((X : ℝ) / 2) := div_le_div_of_nonneg_left (Nat.cast_nonneg H) (by positivity) hmhalf
            _ = 2 * (H : ℝ) / X := by field_simp
    refine hstep.trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hXpos : (0 : ℝ) < X := by exact_mod_cast hX
    calc
      (Mset.card : ℝ) * (2 * (H : ℝ) / X) ≤ (8 * ρ * X) * (2 * (H : ℝ) / X) :=
        mul_le_mul_of_nonneg_right hMcard (by positivity)
      _ = 16 * ρ * H := by field_simp [hXpos.ne']; ring

/-! ### High-smooth cardinality bound from `abl_eventually_highSmoothReciprocalMass_le` -/

theorem high_smooth_card_bound (B : ℕ) :
    ∀ᶠ H : ℕ in atTop,
      (((Ico 1 H).filter (fun n => (H : ℝ) ^ (1 / 100000000 : ℝ) < (r3S H n : ℝ))).card : ℝ) ≤
        (H : ℝ) / (Real.log (H : ℝ)) ^ B := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (abl_eventually_highSmoothReciprocalMass_le
      (η := (1 / 100000000 : ℝ)) (by norm_num) B), eventually_gt_atTop 1] with H hmass hH
  let V := (Ico 1 H).filter (fun n => (H : ℝ) ^ (1 / 100000000 : ℝ) < (r3S H n : ℝ))
  let D := ablHighSmoothDivisors (r3Primes H) H ((H : ℝ) ^ (1 / 100000000 : ℝ))
  have hsub : V ⊆ D.biUnion (fun d => (Ioc 0 (H / d)).image (fun u => d * u)) := by
    intro n hn
    obtain ⟨hnI, hSgt⟩ := mem_filter.mp hn
    obtain ⟨hn1, hnH⟩ := mem_Ico.mp hnI
    have hfac := r3_factors H hn1
    have hd_mem : r3S H n ∈ D := by
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hfac.2.1, (Nat.le_of_dvd hn1 hfac.1).trans hnH.le⟩,
        ?_, hSgt⟩
      have hsm := hfac.2.2.2.2.1
      rw [smoothMask_apply] at hsm
      split_ifs at hsm with hcond
      · exact Nat.mem_factoredNumbers_iff_primeFactors_subset.mpr
          ⟨hfac.2.1.ne', fun p hp => hcond.2 p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1⟩
      · norm_num at hsm
    have hu_mem : r3T H n ∈ Ioc 0 (H / r3S H n) := by
      refine mem_Ioc.mpr ⟨hfac.2.2.1, (Nat.le_div_iff_mul_le hfac.2.1).mpr ?_⟩
      rw [Nat.mul_comm, hfac.2.2.2.1]
      exact hnH.le
    exact mem_biUnion.mpr ⟨r3S H n, hd_mem, mem_image.mpr ⟨r3T H n, hu_mem, hfac.2.2.2.1⟩⟩
  have hcard_le : (V.card : ℝ) ≤ ∑ d ∈ D, (H : ℝ) / (d : ℝ) := by
    have h1 : V.card ≤ ∑ d ∈ D, ((Ioc 0 (H / d)).image (fun u => d * u)).card :=
      (card_le_card hsub).trans card_biUnion_le
    calc
      (V.card : ℝ) ≤ ∑ d ∈ D, (((Ioc 0 (H / d)).image (fun u => d * u)).card : ℝ) := by
        exact_mod_cast h1
      _ ≤ ∑ d ∈ D, ((H / d : ℕ) : ℝ) := by
        refine sum_le_sum fun d _ => ?_
        have := (card_image_le (s := Ioc 0 (H / d)) (f := fun u => d * u))
        rw [Nat.card_Ioc, Nat.sub_zero] at this
        exact_mod_cast this
      _ ≤ ∑ d ∈ D, (H : ℝ) / (d : ℝ) := by
        refine sum_le_sum fun d hd => ?_
        have hd0 : 0 < d := (mem_Ioc.mp (mem_filter.mp hd).1).1
        rw [le_div_iff₀ (by exact_mod_cast hd0)]
        exact_mod_cast Nat.div_mul_le_self H d
  calc
    (V.card : ℝ) ≤ ∑ d ∈ D, (H : ℝ) / (d : ℝ) := hcard_le
    _ = (H : ℝ) * ablHighSmoothReciprocalMass (r3Primes H) H ((H : ℝ) ^ (1 / 100000000 : ℝ)) := by
      unfold ablHighSmoothReciprocalMass
      rw [Finset.mul_sum]
      exact sum_congr rfl fun d _ => by rw [div_eq_mul_inv]
    _ ≤ (H : ℝ) * ((Real.log (H : ℝ) ^ B)⁻¹) :=
      mul_le_mul_of_nonneg_left (hmass H) (Nat.cast_nonneg H)
    _ = (H : ℝ) / (Real.log (H : ℝ)) ^ B := by rw [div_eq_mul_inv]

/-! ### `R4ShortAt` for any `t <= 8` slots with `N_0 >= H^(333/1000)` -/

theorem short_side_sw_any (hgrh : DirichletGRH) (u G J : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (j W : ℕ) (_hj : j ≤ 3)
      (p : RemainingFreqReduction.Task3.Boxes.slots j → ℕ × ℕ)
      (t : Finset (RemainingFreqReduction.Task3.Boxes.slots j))
      (g : RemainingFreqReduction.Task3.Boxes.slots j → ℕ → ℝ),
      (∀ i ∈ t, R4Kind (g i)) →
      (1 + r3Rho H W) ^ 8 ≤ (3 / 2 : ℝ) →
      (H : ℝ) ^ (333 / 1000 : ℝ) ≤ r3N₀ t (r3TBase H W p) →
      r3N₀ t (r3TBase H W p) ≤ H →
      (∀ i ∈ t, r3Base H W (p i).2 ≤ H) →
      R4ShortAt H (r3Left (r3N₀ t (r3TBase H W p))) u G J
        (fun n => (r3ShortSide H W p t g n : ℂ)) := by
  obtain ⟨C, hC, h⟩ := grh_abl_groupedRoughMasked_interval_uniform hgrh
    (η := (1 / 30 : ℝ)) (by norm_num) u (G + 1) (J + 10)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [ht.eventually h, hlog.eventually_ge_atTop (max 2 (16 * C)),
    ht.eventually ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 200 by norm_num)).eventually_ge_atTop 4),
    eventually_gt_atTop 16]
    with H h hLmax hgap hH j W hj p t g hg hrho hNlow hNup hTiH
  have hH1 : (1 : ℝ) < H := by exact_mod_cast (show 1 < H by omega)
  have hHpos : (0 : ℝ) < H := zero_lt_one.trans hH1
  have hL : 2 ≤ Real.log H := (le_max_left _ _).trans hLmax
  have hL1 : 1 ≤ Real.log H := by linarith
  have hL0 : 0 < Real.log H := by linarith
  have h16C : 16 * C ≤ Real.log H := (le_max_right _ _).trans hLmax
  let T := r3TBase H W p
  let N0 := r3N₀ t T
  let N := r3Left N0
  have htcard : t.card ≤ 8 := by
    have := Finset.card_le_univ t
    have hcard : Fintype.card (RemainingFreqReduction.Task3.Boxes.slots j) = 2 * j + 2 := by
      simp [RemainingFreqReduction.Task3.Boxes.slots]; omega
    omega
  have htne : t.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hNlow
    have h1 : (H : ℝ) ^ (333 / 1000 : ℝ) ≤ 1 := by simpa [r3N₀] using hNlow
    have h2 : (1 : ℝ) < (H : ℝ) ^ (333 / 1000 : ℝ) := Real.one_lt_rpow hH1 (by norm_num)
    linarith
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image t T htne
  have hT_ge1 : ∀ i, 1 ≤ T i := fun i => r3_base_ge H W (p i).2
  have hTi0_big : (H : ℝ) ^ (333 / 8000 : ℝ) ≤ T i0 := by
    have hprod_le : N0 ≤ (T i0) ^ 8 := by
      calc
        N0 = ∏ i ∈ t, T i := rfl
        _ ≤ ∏ _i ∈ t, T i0 := Finset.prod_le_prod₀ (fun i _ => zero_le_one.trans (hT_ge1 i)) (fun i hi => hmax i hi)
        _ = (T i0) ^ t.card := Finset.prod_const _
        _ ≤ (T i0) ^ 8 := pow_le_pow_right₀ (hT_ge1 i0) htcard
    have h1 : ((H : ℝ) ^ (333 / 8000 : ℝ)) ^ 8 ≤ (T i0) ^ 8 := by
      rw [← Real.rpow_mul_natCast hHpos.le]
      norm_num
      exact hNlow.trans hprod_le
    exact le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (zero_le_one.trans (hT_ge1 i0)) h1
  have hB_ge : (H : ℝ) ^ (1 / 30 : ℝ) ≤ (r3Left (T i0) : ℝ) := by
    have h1 : (H : ℝ) ^ (1 / 30 : ℝ) + 1 ≤ (H : ℝ) ^ (333 / 8000 : ℝ) := by
      change 4 ≤ (H : ℝ) ^ (1 / 200 : ℝ) at hgap
      have h2 : (H : ℝ) ^ (1 / 30 : ℝ) * 2 ≤ (H : ℝ) ^ (333 / 8000 : ℝ) := by
        calc
          (H : ℝ) ^ (1 / 30 : ℝ) * 2 ≤ (H : ℝ) ^ (1 / 30 : ℝ) * (H : ℝ) ^ (1 / 200 : ℝ) := by
            gcongr; linarith
          _ = (H : ℝ) ^ (1 / 30 + 1 / 200 : ℝ) := (Real.rpow_add hHpos _ _).symm
          _ ≤ (H : ℝ) ^ (333 / 8000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH1.le (by norm_num)
      have h3 : (1 : ℝ) ≤ (H : ℝ) ^ (1 / 30 : ℝ) := Real.one_le_rpow hH1.le (by norm_num)
      linarith
    have h2 : T i0 ≤ (r3Left (T i0) : ℝ) + 1 := r3_le_left_add_one (T i0)
    linarith
  have hN0_ge4 : (4 : ℝ) ≤ N0 := by
    have h1 : (H : ℝ) ^ (1 / 200 : ℝ) ≤ (H : ℝ) ^ (333 / 1000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hH1.le (by norm_num)
    change 4 ≤ (H : ℝ) ^ (1 / 200 : ℝ) at hgap
    linarith
  have hN_half : N0 ≤ 2 * (N : ℝ) := by
    have h1 := r3_le_left_add_one N0
    change N0 ≤ (N : ℝ) + 1 at h1
    linarith
  have hN_lt : (N : ℝ) < N0 := r3_left_lt (by linarith)
  -- Express r3ShortSide as ablBoxWeight
  have hfiber : r3Fiber H W (p i0).2 = Ioc (r3Left (T i0)) (r3Right H W (p i0).2) := by
    rw [r3_fiber_interval (by omega : 1 < H)]
    ext n
    simp only [mem_Ico, mem_Ioc, lt_min_iff, le_min_iff, Nat.lt_succ_iff, r3Right, r3Left]
    have hTpos : 0 < T i0 := zero_lt_one.trans_le (hT_ge1 i0)
    have hT1pos : 0 < r3Base H W ((p i0).2 + 1) := zero_lt_one.trans_le (r3_base_ge _ _ _)
    have hc1 : 0 < ⌈T i0⌉₊ := Nat.ceil_pos.mpr hTpos
    have hc2 : 0 < ⌈r3Base H W ((p i0).2 + 1)⌉₊ := Nat.ceil_pos.mpr hT1pos
    dsimp only [T, r3TBase] at hc1 ⊢
    omega
  have houter_supp : ∀ n, r3ShortSide H W p (t.erase i0) g n ≠ 0 → n ∈ Ioc 0 (2 * N) := by
    intro n hn
    have hband := r3_band_prod (x := T) (A := fun i => r3Rough H W (p i).2 (g i)) (t.erase i0)
      (fun i _ => r3_rough_band (by omega : 1 < H) _ _ _)
    have h1 := (hband.2 n hn).1
    have h2 := (hband.2 n hn).2
    have hcard_er : (t.erase i0).card ≤ 8 := (card_le_card (erase_subset _ _)).trans htcard
    have hrho' : (1 + r3Rho H W) ^ (t.erase i0).card ≤ 3 / 2 :=
      (pow_le_pow_right₀ (le_add_of_nonneg_right (r3_rho_nonneg _ _)) hcard_er).trans hrho
    have hprod_le : r3N₀ (t.erase i0) T ≤ N0 := by
      unfold N0 r3N₀
      rw [← Finset.prod_erase_mul t T hi0]
      exact le_mul_of_one_le_right (zero_le_one.trans hband.1) (hT_ge1 i0)
    have h3 : (n : ℝ) ≤ 2 * (N : ℝ) := by
      calc
        (n : ℝ) ≤ (1 + r3Rho H W) ^ (t.erase i0).card * r3N₀ (t.erase i0) T := h2
        _ ≤ (3 / 2 : ℝ) * N0 := mul_le_mul hrho' hprod_le (zero_le_one.trans hband.1) (by norm_num)
        _ ≤ 2 * (N : ℝ) := by
          have := r3_le_left_add_one N0; change N0 ≤ (N : ℝ) + 1 at this; linarith
    exact mem_Ioc.mpr ⟨by exact_mod_cast zero_lt_one.trans_le (hband.1.trans h1), by exact_mod_cast h3⟩
  have hbox_eq : (fun n => (r3ShortSide H W p t g n : ℂ)) =
      ablBoxWeight (Ioc 0 (2 * N)) (Ioc (r3Left (T i0)) (r3Right H W (p i0).2))
        (fun x => (r3ShortSide H W p (t.erase i0) g x : ℂ)) (r4RoughCoefficient H (g i0)) := by
    have he : r3ShortSide H W p t g = r3ShortSide H W p (t.erase i0) g * r3Rough H W (p i0).2 (g i0) :=
      (Finset.prod_erase_mul _ _ hi0).symm
    rw [he, ← hfiber]
    refine r4_convolution_box (fun _ hx => (mem_Ioc.mp hx).1)
      (fun _ hy => (mem_Ioc.mp (mem_filter.mp hy).1).1) houter_supp ?_ ?_
    · intro y hy; change y ∈ r3Fiber H W (p i0).2; by_contra hnot; simp [r3Rough_eval, hnot] at hy
    · intro y hy; change y ∈ r3Fiber H W (p i0).2 at hy; simp only [r3Rough_eval, ite_eq_left hy, r4RoughCoefficient]
  have hY_le_H : r3Right H W (p i0).2 ≤ H := min_le_left _ _
  have hY_le_2T : (r3Right H W (p i0).2 : ℝ) ≤ 2 * T i0 := by
    have h1 : (r3Right H W (p i0).2 : ℝ) ≤ (r3Left (r3Base H W ((p i0).2 + 1)) : ℝ) := by
      exact_mod_cast min_le_right H _
    have h2 : (r3Left (r3Base H W ((p i0).2 + 1)) : ℝ) < r3Base H W ((p i0).2 + 1) :=
      r3_left_lt (zero_lt_one.trans_le (r3_base_ge _ _ _))
    have h3 : r3Base H W ((p i0).2 + 1) = (1 + r3Rho H W) * T i0 := by
      dsimp only [T, r3TBase, r3Base]; rw [pow_succ']
    have hrho1 : 1 + r3Rho H W ≤ 2 := by
      have : (1 + r3Rho H W) ^ 1 ≤ (1 + r3Rho H W) ^ 8 :=
        pow_le_pow_right₀ (le_add_of_nonneg_right (r3_rho_nonneg _ _)) (by decide)
      linarith
    nlinarith [hT_ge1 i0]
  have hmass : (r3Right H W (p i0).2 : ℝ) *
      (∑ x ∈ Ioc 0 (2 * N), ‖(r3ShortSide H W p (t.erase i0) g x : ℂ)‖) ≤
      16 * (N : ℝ) * (Real.log H) ^ 8 := by
    simp only [Complex.norm_real, Real.norm_eq_abs]
    have hl1' : (∑ x ∈ Ioc 0 (2 * N), |r3ShortSide H W p (t.erase i0) g x|) ≤
        (1 + r3Rho H W) ^ (t.erase i0).card * r3N₀ (t.erase i0) T * (Real.log H) ^ (t.erase i0).card := by
      refine (r4_sum_abs_prod (2 * N) (t.erase i0) (fun i => r3Rough H W (p i).2 (g i))).trans ?_
      refine (Finset.prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
        (fun i hi => r4_rough_l1 (by omega) hL1 W (p i).2 (2 * N) (hg i (mem_of_mem_erase hi)))).trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
      rfl
    have hcard_er : (t.erase i0).card ≤ 8 := (card_le_card (erase_subset _ _)).trans htcard
    have hrho' : (1 + r3Rho H W) ^ (t.erase i0).card ≤ 2 :=
      ((pow_le_pow_right₀ (le_add_of_nonneg_right (r3_rho_nonneg _ _)) hcard_er).trans hrho).trans (by norm_num)
    have hDnn : 0 ≤ r3N₀ (t.erase i0) T := zero_le_one.trans (Finset.one_le_prod₀ fun i _ => hT_ge1 i)
    have hmul_eq : r3N₀ (t.erase i0) T * T i0 = N0 := Finset.prod_erase_mul t T hi0
    calc
      (r3Right H W (p i0).2 : ℝ) * ∑ x ∈ Ioc 0 (2 * N), |r3ShortSide H W p (t.erase i0) g x|
        ≤ (2 * T i0) * (2 * r3N₀ (t.erase i0) T * (Real.log H) ^ 8) := by
          refine mul_le_mul hY_le_2T (hl1'.trans ?_) (sum_nonneg fun _ _ => abs_nonneg _)
            (mul_nonneg (by norm_num) (zero_le_one.trans (hT_ge1 i0)))
          exact mul_le_mul (mul_le_mul_of_nonneg_right hrho' hDnn) (pow_le_pow_right₀ hL1 hcard_er)
            (by positivity) (by positivity)
      _ = 4 * (r3N₀ (t.erase i0) T * T i0) * (Real.log H) ^ 8 := by ring
      _ = 4 * N0 * (Real.log H) ^ 8 := by rw [hmul_eq]
      _ ≤ 4 * (2 * (N : ℝ)) * (Real.log H) ^ 8 := by gcongr
      _ ≤ 16 * (N : ℝ) * (Real.log H) ^ 8 := by nlinarith [Nat.cast_nonneg (α := ℝ) N, pow_nonneg hL0.le 8]
  intro q _ χ hχ hq b A X hb hb'
  have hb'' : (b : ℝ) ≤ (H : ℝ) ^ (G + 1) := hb'.trans (pow_le_pow_right₀ hH1.le (Nat.le_succ G))
  have hY' : (r3Right H W (p i0).2 : ℝ) ≤ (H : ℝ) ^ (G + 1) :=
    (show (r3Right H W (p i0).2 : ℝ) ≤ H by exact_mod_cast hY_le_H).trans
      (le_self_pow₀ hH1.le (by omega))
  rw [hbox_eq]
  refine (h q χ hχ hq b A X (r3Left (T i0)) (r3Right H W (p i0).2) hb hb'' hB_ge hY'
    (Ioc 0 (2 * N)) _ _ (fun _ hx => (mem_Ioc.mp hx).1) ((hg i0 hi0).rough H)).trans ?_
  rw [div_mul_eq_mul_div, mul_assoc]
  calc
    C * ((r3Right H W (p i0).2 : ℝ) * ∑ x ∈ Ioc 0 (2 * N), ‖(r3ShortSide H W p (t.erase i0) g x : ℂ)‖) /
        (Real.log H) ^ (J + 10)
      ≤ C * (16 * (N : ℝ) * (Real.log H) ^ 8) / (Real.log H) ^ (J + 10) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmass hC.le) (by positivity)
    _ = (16 * C) * (N : ℝ) * (Real.log H) ^ 8 / (Real.log H) ^ (J + 10) := by ring
    _ ≤ Real.log H * (N : ℝ) * (Real.log H) ^ 8 / (Real.log H) ^ (J + 10) := by gcongr
    _ ≤ (N : ℝ) / (Real.log H) ^ J := by
        rw [pow_add, show (Real.log H) ^ 10 = Real.log H * (Real.log H) ^ 8 * Real.log H by ring]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hnn : 0 ≤ (N : ℝ) * (Real.log H) ^ J * (Real.log H * (Real.log H) ^ 8) := by positivity
        calc
          Real.log H * (N : ℝ) * (Real.log H) ^ 8 * (Real.log H) ^ J
            = ((N : ℝ) * (Real.log H) ^ J * (Real.log H * (Real.log H) ^ 8)) * 1 := by ring
          _ ≤ ((N : ℝ) * (Real.log H) ^ J * (Real.log H * (Real.log H) ^ 8)) * Real.log H :=
            mul_le_mul_of_nonneg_left hL1 hnn
          _ = _ := by ring

/-! ### Bridge between `RemainingFreqReduction` and `Goldbach.Dyadic2k.HighModulus` -/

theorem reducedKernel_eq_hbKernel (H r n : ℕ) :
    RemainingFreqReduction.Task3HB.reducedKernel H r n = if Odd n then hbKernel H r n else 0 := by
  unfold RemainingFreqReduction.Task3HB.reducedKernel hbKernel
  by_cases ho : Odd n
  · simp [ho, one_div]
  · simp [ho]

theorem boxError_eq_hbCentered (P k j : ℕ) (d : RemainingFreqReduction.Task3.Boxes.slots j → Fin (k + 1)) (r : ℕ) :
    RemainingFreqReduction.Task3.Boxes.boxError P k j d r =
      hbCentered (2 ^ k) r (RemainingFreqReduction.Task3.Boxes.sift P
        (RemainingFreqReduction.Task3.Boxes.box (RemainingFreqReduction.Task3HB.cutoff (2 ^ k) 4) j k d)) := by
  unfold RemainingFreqReduction.Task3.Boxes.boxError RemainingFreqReduction.Task3HB.test
    RemainingFreqReduction.Dyadic2k.height hbCentered
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [reducedKernel_eq_hbKernel]
  split_ifs <;> ring

theorem split_band_eq_oddInterval (k : ℕ) :
    RemainingFreqReduction.Task3.Split.band k =
      oddInterval ⌊((2 ^ k : ℕ) : ℝ) ^ (499 / 1000 : ℝ)⌋₊ (hbD k) := rfl

theorem split_conv_eq_divisorConvolution (α β : ℕ → ℝ) :
    RemainingFreqReduction.Task3.Split.conv α β = divisorConvolution α β := rfl

theorem factorPair_of_split_factor {J k : ℕ} {x : ℝ} {α β : ℕ → ℝ}
    (hα : RemainingFreqReduction.Task3.Split.factor J k x α)
    (hβ : RemainingFreqReduction.Task3.Split.factor J k (14 / 25 - x) β) :
    FactorPair J k x α β :=
  ⟨fun n => ⟨hα.1 n, hβ.1 n⟩, fun n => ⟨hα.2 n, hβ.2 n⟩⟩

theorem split_pair_eq_weightedError (k : ℕ) (c E : ℕ → ℝ) :
    RemainingFreqReduction.Task3.Split.pair k c E =
      weightedError (oddInterval ⌊((2 ^ k : ℕ) : ℝ) ^ (499 / 1000 : ℝ)⌋₊ (hbD k)) c E := rfl

end
end Goldbach.Dyadic2k.HighModulus.RemFreq
