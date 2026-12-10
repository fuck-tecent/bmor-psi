import Mathlib
import Conjectures.Goldbach.KcTargetThm12Asymptotic.Defs

/-!
The Type II part, from the bilinear estimate on dyadic boxes.
-/

namespace KcThm12

open Finset

/-- The dyadic blocks `(D * 2 ^ i, 2 * (D * 2 ^ i)]`, `i < n`, tile `(D, D * 2 ^ n]`. -/
theorem typeII_dyadic (g : ℕ → ℂ) (D n : ℕ) :
    ∑ i ∈ Finset.range n, ∑ x ∈ Finset.Ioc (D * 2 ^ i) (2 * (D * 2 ^ i)), g x =
      ∑ x ∈ Finset.Ioc D (D * 2 ^ n), g x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : D * 2 ^ (n + 1) = 2 * (D * 2 ^ n) := by ring
    rw [Finset.sum_range_succ, ih, h]
    exact Finset.sum_Ioc_consecutive g (Nat.le_mul_of_pos_right D (Nat.two_pow_pos n))
      (Nat.le_mul_of_pos_left _ (by norm_num))

/-- A sum over `[D + 1, N]` of a function vanishing beyond `N`, cut into dyadic blocks. -/
theorem typeII_sum_dyadic (g : ℕ → ℂ) (D N n : ℕ) (hN : N ≤ D * 2 ^ n)
    (hg : ∀ x, N < x → g x = 0) :
    ∑ x ∈ Finset.Icc (D + 1) N, g x =
      ∑ i ∈ Finset.range n, ∑ x ∈ Finset.Ioc (D * 2 ^ i) (2 * (D * 2 ^ i)), g x := by
  rw [typeII_dyadic, Finset.Icc_add_one_left_eq_Ioc]
  refine Finset.sum_subset (Finset.Ioc_subset_Ioc_right hN) (fun x hx hx' => hg x ?_)
  rw [Finset.mem_Ioc] at hx hx'
  exact lt_of_not_ge (fun h => hx' ⟨hx.1, h⟩)

/-- The two-dimensional dyadic decomposition. -/
theorem typeII_sum_dyadic2 (f : ℕ → ℕ → ℂ) (D R N n : ℕ)
    (hND : N ≤ D * 2 ^ n) (hNR : N ≤ R * 2 ^ n)
    (hf : ∀ d r, 1 ≤ d → 1 ≤ r → (N < d ∨ N < r) → f d r = 0) :
    ∑ d ∈ Finset.Icc (D + 1) N, ∑ r ∈ Finset.Icc (R + 1) N, f d r =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ∑ d ∈ Finset.Ioc (D * 2 ^ i) (2 * (D * 2 ^ i)),
          ∑ r ∈ Finset.Ioc (R * 2 ^ j) (2 * (R * 2 ^ j)), f d r := by
  have h1 : ∑ d ∈ Finset.Icc (D + 1) N, ∑ r ∈ Finset.Icc (R + 1) N, f d r =
      ∑ i ∈ Finset.range n, ∑ d ∈ Finset.Ioc (D * 2 ^ i) (2 * (D * 2 ^ i)),
        ∑ r ∈ Finset.Icc (R + 1) N, f d r := by
    refine typeII_sum_dyadic (fun d => ∑ r ∈ Finset.Icc (R + 1) N, f d r) D N n hND
      (fun d hd => Finset.sum_eq_zero (fun r hr => ?_))
    have hr1 : 1 ≤ r := le_trans (Nat.le_add_left 1 R) (Finset.mem_Icc.mp hr).1
    exact hf d r (by omega) hr1 (Or.inl hd)
  rw [h1]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm (s := Finset.range n)]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hd1 : 1 ≤ d := by
    have := (Finset.mem_Ioc.mp hd).1
    omega
  exact typeII_sum_dyadic (fun r => f d r) R N n hNR
    (fun r hr => hf d r hd1 (by omega) (Or.inr hr))

/-- The facts about large `N` that are used below. -/
theorem typeII_eventually : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    2 ≤ N ∧ (N : ℝ) ^ ((1 : ℝ) / 20) ≤ ((D0 N : ℕ) : ℝ) ∧
      (N : ℝ) ^ ((1 : ℝ) / 20) ≤ ((R0 N : ℕ) : ℝ) ∧ 3 ≤ Real.log (N : ℝ) := by
  refine ⟨2 ^ 100, fun N hN => ?_⟩
  have hN' : ((2 : ℝ) ^ (100 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := le_trans (by norm_num) hN'
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have h2 : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := by
    have h : ((2 : ℝ) ^ (100 : ℕ)) ^ ((1 : ℝ) / 100) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    calc (2 : ℝ) = ((2 : ℝ) ^ (100 : ℕ)) ^ ((1 : ℝ) / 100) := h.symm
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := Real.rpow_le_rpow (by positivity) hN' (by norm_num)
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 20) := Real.one_le_rpow hN1 (by norm_num)
  have h3 : (N : ℝ) ^ ((3 : ℝ) / 50) =
      (N : ℝ) ^ ((1 : ℝ) / 20) * (N : ℝ) ^ ((1 : ℝ) / 100) := by
    rw [← Real.rpow_add hN0]
    congr 1
    norm_num
  have h4 : (N : ℝ) ^ ((2 : ℝ) / 5) =
      (N : ℝ) ^ ((1 : ℝ) / 20) * (N : ℝ) ^ ((7 : ℝ) / 20) := by
    rw [← Real.rpow_add hN0]
    congr 1
    norm_num
  have h5 : (N : ℝ) ^ ((1 : ℝ) / 100) ≤ (N : ℝ) ^ ((7 : ℝ) / 20) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have h6 : (N : ℝ) ^ ((3 : ℝ) / 50) < ((D0 N : ℕ) : ℝ) + 1 := by
    unfold D0 U0
    exact Nat.lt_floor_add_one _
  have h7 : (N : ℝ) ^ ((2 : ℝ) / 5) < ((R0 N : ℕ) : ℝ) + 1 := by
    unfold R0 V0
    exact Nat.lt_floor_add_one _
  have h0 : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 20) := le_trans zero_le_one h1
  refine ⟨le_trans (by norm_num) hN, ?_, ?_, ?_⟩
  · rw [h3] at h6
    linarith [mul_le_mul_of_nonneg_left h2 h0]
  · rw [h4] at h7
    linarith [mul_le_mul_of_nonneg_left (le_trans h2 h5) h0]
  · have h8 : Real.log ((2 : ℝ) ^ (100 : ℕ)) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) hN'
    rw [Real.log_pow] at h8
    have h9 := Real.log_two_gt_d9
    push_cast at h8
    linarith

/-- The number of dyadic boxes. -/
theorem typeII_count (N : ℕ) (hN : 2 ≤ N) (hL : 3 ≤ Real.log (N : ℝ)) :
    (((Nat.log 2 N + 1 : ℕ) : ℝ)) ^ 2 ≤ 9 * Real.log (N : ℝ) ^ (2 : ℝ) := by
  have h1 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have h2 : ((2 : ℝ) ^ Nat.log 2 N) ≤ (N : ℝ) := by exact_mod_cast h1
  have h3 : Real.log ((2 : ℝ) ^ Nat.log 2 N) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  have h4 := Real.log_two_gt_d9
  have h5 : (0 : ℝ) ≤ ((Nat.log 2 N : ℕ) : ℝ) := Nat.cast_nonneg _
  have h6 : ((Nat.log 2 N : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    nlinarith [mul_nonneg h5 (by linarith : (0 : ℝ) ≤ Real.log 2 - 1 / 2)]
  rw [Real.rpow_two]
  push_cast
  nlinarith [mul_nonneg
    (by linarith : (0 : ℝ) ≤ 3 * Real.log (N : ℝ) - ((Nat.log 2 N : ℕ) : ℝ) - 1)
    (by linarith : (0 : ℝ) ≤ 3 * Real.log (N : ℝ) + ((Nat.log 2 N : ℕ) : ℝ) + 1)]

/-- The truncated divisor sum of the von Mangoldt function is at most the logarithm. -/
theorem typeII_norm_cV_le (V₀ : ℝ) (n : ℕ) : ‖cV V₀ n‖ ≤ Real.log (n : ℝ) := by
  have h1 : ∀ ℓ : ℕ, ‖((ArithmeticFunction.vonMangoldt ℓ : ℝ) : ℂ)‖ =
      ArithmeticFunction.vonMangoldt ℓ := fun ℓ => by
    rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  unfold cV
  refine (norm_sum_le _ _).trans ?_
  simp only [h1]
  rw [← ArithmeticFunction.vonMangoldt_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun ℓ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

theorem typeII_norm_Rz_le (z : ℝ) (n : ℕ) : ‖Rz z n‖ ≤ 1 := by
  unfold Rz
  split_ifs <;> simp

/-- All prime factors exceed `z` exactly when the least one does. -/
theorem typeII_nu_eq (z : ℝ) (m : ℕ) :
    nu z m = (if m = 1 ∨ z < (m.minFac : ℝ) then
      ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) := by
  unfold nu Rz
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  by_cases h1 : m = 1
  · subst h1
    simp
  have hiff : (∀ p ∈ m.primeFactors, z < (p : ℝ)) ↔ z < (m.minFac : ℝ) := by
    constructor
    · intro h
      exact h _ (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime h1, Nat.minFac_dvd m, hm.ne'⟩)
    · intro h p hp
      have hp' := Nat.mem_primeFactors.mp hp
      have hle : m.minFac ≤ p := Nat.minFac_le_of_dvd hp'.1.two_le hp'.2.1
      have hle' : ((m.minFac : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hle
      exact lt_of_lt_of_le h hle'
  by_cases h : z < (m.minFac : ℝ)
  · have hall : ∀ p ∈ m.primeFactors, z < (p : ℝ) := hiff.mpr h
    have hor : m = 1 ∨ z < (m.minFac : ℝ) := Or.inr h
    rw [ite_eq_left hall, ite_eq_left hor, mul_one]
  · have hall : ¬ ∀ p ∈ m.primeFactors, z < (p : ℝ) := fun h' => h (hiff.mp h')
    have hor : ¬ (m = 1 ∨ z < (m.minFac : ℝ)) := by
      rintro (h' | h')
      · exact h1 h'
      · exact h h'
    rw [ite_eq_right hall, ite_eq_right hor, mul_zero]

/-- The average over the multipliers vanishes at `N - v` when `v` is not prime to `N`. -/
theorem typeII_Gf_eq_zero {ε : ℝ} {N k : ℕ} (hA : AGood ε N k) (c : ℕ → ℂ)
    (hc0 : ∀ n, ¬ Nat.Coprime n N → c n = 0) (v : ℕ) (hv : ¬ Nat.Coprime v N) :
    Gf ε N k c (N - v) = 0 := by
  rw [Gf_eq, Finset.sum_eq_zero, mul_zero]
  intro a ha
  obtain ⟨haA, hdvd⟩ := Finset.mem_filter.mp ha
  apply hc0
  intro hcop
  apply hv
  have hg1 : Nat.gcd v N ∣ a * ((N - v) / a) := by
    rw [Nat.mul_div_cancel' hdvd]
    exact Nat.dvd_sub (Nat.gcd_dvd_right v N) (Nat.gcd_dvd_left v N)
  have hg2 : Nat.Coprime (Nat.gcd v N) a :=
    (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right v N) (hA.cop a haA)).symm
  have hg3 : Nat.gcd v N ∣ (N - v) / a := hg2.dvd_of_dvd_mul_left hg1
  have hg4 : Nat.gcd v N ∣ Nat.gcd ((N - v) / a) N := Nat.dvd_gcd hg3 (Nat.gcd_dvd_right v N)
  have hg5 : Nat.gcd ((N - v) / a) N = 1 := hcop
  rw [hg5] at hg4
  exact Nat.eq_one_of_dvd_one hg4

/-- The function `Fc` vanishes at the integers that are not prime to `N`. -/
theorem typeII_Fc_eq_zero {ε : ℝ} {N k : ℕ} (hA : AGood ε N k) (η : ℝ) (c : ℕ → ℂ)
    (hc0 : ∀ n, ¬ Nat.Coprime n N → c n = 0) (v : ℕ) (hv : ¬ Nat.Coprime v N) :
    Fc ε η N k c v = 0 := by
  unfold Fc
  by_cases h : u0 η N ≤ v ∧ v ≤ v0 η N
  · rw [ite_eq_left h]
    exact typeII_Gf_eq_zero hA c hc0 v hv
  · rw [ite_eq_right h]

/-- A dyadic box of the Type II sum, in the shape of the bilinear estimate. -/
theorem typeII_block {ε : ℝ} {N k : ℕ} (η : ℝ) (hA : AGood ε N k) (c : ℕ → ℂ)
    (hc0 : ∀ n, ¬ Nat.Coprime n N → c n = 0) (M₂ a b : ℕ) (β : ℕ → ℂ)
    (hβ : ∀ n, β n = if M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N then
      cV (V0 N) n * Rz (zz N) n else 0) :
    ∑ d ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc M₂ (2 * M₂),
        nu (zz N) d * cV (V0 N) r * Rz (zz N) r * Fc ε η N k c (d * r) =
      ∑ m ∈ Finset.Ioc a b,
        (if m = 1 ∨ zz N < (m.minFac : ℝ) then
          ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
        (if Nat.Coprime m N then (1 : ℂ) else 0) *
        ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter
            (fun n => Nat.Coprime n N ∧ u0 η N ≤ m * n ∧ m * n ≤ v0 η N),
          β n * Gf ε N k c (N - m * n) := by
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [← typeII_nu_eq]
  by_cases hm : Nat.Coprime m N
  · rw [ite_eq_left hm, mul_one, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    obtain ⟨hr1, hr2⟩ := Finset.mem_Ioc.mp hr
    by_cases hcond : Nat.Coprime r N ∧ u0 η N ≤ m * r ∧ m * r ≤ v0 η N
    · have hβr : M₂ < r ∧ r ≤ 2 * M₂ ∧ Nat.Coprime r N := ⟨hr1, hr2, hcond.1⟩
      have hF : Fc ε η N k c (m * r) = Gf ε N k c (N - m * r) := by
        unfold Fc
        rw [ite_eq_left hcond.2]
      rw [ite_eq_left hcond, hβ r, ite_eq_left hβr, hF]
      ring
    · have hF : Fc ε η N k c (m * r) = 0 := by
        by_cases hr3 : Nat.Coprime r N
        · have hno : ¬ (u0 η N ≤ m * r ∧ m * r ≤ v0 η N) := fun h => hcond ⟨hr3, h⟩
          unfold Fc
          rw [ite_eq_right hno]
        · exact typeII_Fc_eq_zero hA η c hc0 (m * r)
            (fun h => hr3 (Nat.Coprime.coprime_mul_left h))
      rw [ite_eq_right hcond, hF, mul_zero, mul_zero]
  · rw [ite_eq_right hm, mul_zero, zero_mul]
    refine Finset.sum_eq_zero (fun r _ => ?_)
    have hF : Fc ε η N k c (m * r) = 0 :=
      typeII_Fc_eq_zero hA η c hc0 (m * r) (fun h => hm (Nat.Coprime.coprime_mul_right h))
    rw [hF, mul_zero]

/-- The coefficients of a dyadic box are at most `(log N) ^ 2`. -/
theorem typeII_beta_bound (N M₂ : ℕ) (hL : 3 ≤ Real.log (N : ℝ)) (hM : 2 * M₂ ≤ N ^ 3)
    (n : ℕ) :
    ‖(if M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N then
      cV (V0 N) n * Rz (zz N) n else 0 : ℂ)‖ ≤ Real.log (N : ℝ) ^ (2 : ℝ) := by
  have hL2 : (0 : ℝ) ≤ Real.log (N : ℝ) ^ (2 : ℝ) := Real.rpow_nonneg (by linarith) _
  by_cases h : M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N
  · rw [ite_eq_left h]
    obtain ⟨h1, h2, _⟩ := h
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hnN : (n : ℝ) ≤ (N : ℝ) ^ 3 := by exact_mod_cast le_trans h2 hM
    have h3 : Real.log ((N : ℝ) ^ 3) = 3 * Real.log (N : ℝ) := by
      rw [Real.log_pow]
      norm_num
    have hlog : Real.log (n : ℝ) ≤ 3 * Real.log (N : ℝ) := by
      rw [← h3]
      exact Real.log_le_log (by linarith) hnN
    have h4 : ‖cV (V0 N) n‖ * ‖Rz (zz N) n‖ ≤ Real.log (n : ℝ) * 1 :=
      mul_le_mul (typeII_norm_cV_le (V0 N) n) (typeII_norm_Rz_le (zz N) n) (norm_nonneg _)
        (Real.log_nonneg hn1)
    rw [norm_mul, Real.rpow_two]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.log (N : ℝ) - 3)
      (by linarith : (0 : ℝ) ≤ Real.log (N : ℝ))]
  · rw [ite_eq_right h, norm_zero]
    exact hL2

theorem typeII_bound (ε : ℝ) (k : ℕ) (η : ℝ) (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (C₀ : ℝ) (hC₀ : 0 < C₀) (N₁ : ℕ)
    (H : ∀ N : ℕ, N₁ ≤ N →
        ∀ M₁ M₂ : ℕ, (N : ℝ) ^ ((1 : ℝ) / 20) ≤ (M₁ : ℝ) → (N : ℝ) ^ ((1 : ℝ) / 20) ≤ (M₂ : ℝ) →
        ∀ a b : ℕ, M₁ ≤ a → b ≤ 2 * M₁ →
        ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ Real.log (N : ℝ) ^ (2 : ℝ)) →
          (∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N) → β n = 0) →
        ∀ c : ℕ → ℂ, (∀ u, ‖c u‖ ≤ 1) →
          ‖∑ m ∈ Finset.Ioc a b,
              (if m = 1 ∨ zz N < (m.minFac : ℝ) then
                ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
              (if Nat.Coprime m N then (1 : ℂ) else 0) *
              ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter
                  (fun n => Nat.Coprime n N ∧ u0 η N ≤ m * n ∧ m * n ≤ v0 η N),
                β n * Gf ε N k c (N - m * n)‖ ≤
            C₀ * (N : ℝ) * Real.log (N : ℝ) ^ (-(20 : ℝ))) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → AGood ε N k →
      ∀ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ 1) → (∀ n, ¬ Nat.Coprime n N → c n = 0) →
        ‖T3 N (Fc ε η N k c)‖ ≤ 9 * C₀ * (N : ℝ) * Real.log (N : ℝ) ^ (-(18 : ℝ)) := by
  obtain ⟨N₂, hN₂⟩ := typeII_eventually
  refine ⟨max N₁ N₂, fun N hN _ hA c hc hc0 => ?_⟩
  have hN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  obtain ⟨h2N, hD, hR, hL⟩ := hN₂ N (le_trans (le_max_right _ _) hN)
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hx1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 20) := Real.one_le_rpow hN1r (by norm_num)
  have hD1 : 1 ≤ D0 N := by exact_mod_cast le_trans hx1 hD
  have hR1 : 1 ≤ R0 N := by exact_mod_cast le_trans hx1 hR
  have hRN : R0 N ≤ N := by
    unfold R0 V0
    refine Nat.floor_le_of_le ?_
    calc (N : ℝ) ^ ((2 : ℝ) / 5) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1r (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hvN : v0 η N ≤ N := by
    unfold v0
    refine Nat.floor_le_of_le ?_
    nlinarith [mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) N)]
  have hP : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hI2 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hND : N ≤ D0 N * 2 ^ (Nat.log 2 N + 1) :=
    le_trans hP.le (Nat.le_mul_of_pos_left _ hD1)
  have hNR : N ≤ R0 N * 2 ^ (Nat.log 2 N + 1) :=
    le_trans hP.le (Nat.le_mul_of_pos_left _ hR1)
  have hf : ∀ d r : ℕ, 1 ≤ d → 1 ≤ r → (N < d ∨ N < r) →
      nu (zz N) d * cV (V0 N) r * Rz (zz N) r * Fc ε η N k c (d * r) = 0 := by
    intro d r hd hr h
    have hv : v0 η N < d * r := by
      rcases h with h | h
      · exact lt_of_le_of_lt hvN (lt_of_lt_of_le h (Nat.le_mul_of_pos_right d hr))
      · exact lt_of_le_of_lt hvN (lt_of_lt_of_le h (Nat.le_mul_of_pos_left r hd))
    have hno : ¬ (u0 η N ≤ d * r ∧ d * r ≤ v0 η N) := fun h' => absurd h'.2 (not_le.mpr hv)
    have hF : Fc ε η N k c (d * r) = 0 := by
      unfold Fc
      rw [ite_eq_right hno]
    rw [hF, mul_zero]
  have hT : T3 N (Fc ε η N k c) =
      ∑ i ∈ Finset.range (Nat.log 2 N + 1), ∑ j ∈ Finset.range (Nat.log 2 N + 1),
        ∑ d ∈ Finset.Ioc (D0 N * 2 ^ i) (2 * (D0 N * 2 ^ i)),
          ∑ r ∈ Finset.Ioc (R0 N * 2 ^ j) (2 * (R0 N * 2 ^ j)),
            nu (zz N) d * cV (V0 N) r * Rz (zz N) r * Fc ε η N k c (d * r) :=
    typeII_sum_dyadic2
      (fun d r => nu (zz N) d * cV (V0 N) r * Rz (zz N) r * Fc ε η N k c (d * r))
      (D0 N) (R0 N) N (Nat.log 2 N + 1) hND hNR hf
  have hblock : ∀ i ∈ Finset.range (Nat.log 2 N + 1), ∀ j ∈ Finset.range (Nat.log 2 N + 1),
      ‖∑ d ∈ Finset.Ioc (D0 N * 2 ^ i) (2 * (D0 N * 2 ^ i)),
          ∑ r ∈ Finset.Ioc (R0 N * 2 ^ j) (2 * (R0 N * 2 ^ j)),
            nu (zz N) d * cV (V0 N) r * Rz (zz N) r * Fc ε η N k c (d * r)‖ ≤
        C₀ * (N : ℝ) * Real.log (N : ℝ) ^ (-(20 : ℝ)) := by
    intro i _ j hj
    have hj' : j ≤ Nat.log 2 N := Nat.lt_add_one_iff.mp (Finset.mem_range.mp hj)
    have h1 : (N : ℝ) ^ ((1 : ℝ) / 20) ≤ ((D0 N * 2 ^ i : ℕ) : ℝ) :=
      le_trans hD (by exact_mod_cast Nat.le_mul_of_pos_right (D0 N) (Nat.two_pow_pos i))
    have h2 : (N : ℝ) ^ ((1 : ℝ) / 20) ≤ ((R0 N * 2 ^ j : ℕ) : ℝ) :=
      le_trans hR (by exact_mod_cast Nat.le_mul_of_pos_right (R0 N) (Nat.two_pow_pos j))
    have hM : 2 * (R0 N * 2 ^ j) ≤ N ^ 3 := by
      have h3 : 2 ^ j ≤ N := le_trans (Nat.pow_le_pow_right (by norm_num) hj') hI2
      calc 2 * (R0 N * 2 ^ j) ≤ N * (N * N) := Nat.mul_le_mul h2N (Nat.mul_le_mul hRN h3)
        _ = N ^ 3 := by ring
    obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℂ, ∀ n, β n =
        if R0 N * 2 ^ j < n ∧ n ≤ 2 * (R0 N * 2 ^ j) ∧ Nat.Coprime n N then
          cV (V0 N) n * Rz (zz N) n else 0 :=
      ⟨fun n => if R0 N * 2 ^ j < n ∧ n ≤ 2 * (R0 N * 2 ^ j) ∧ Nat.Coprime n N then
          cV (V0 N) n * Rz (zz N) n else 0, fun _ => rfl⟩
    have hH := H N hN₁ (D0 N * 2 ^ i) (R0 N * 2 ^ j) h1 h2 (D0 N * 2 ^ i)
      (2 * (D0 N * 2 ^ i)) le_rfl le_rfl β
      (fun n => by rw [hβ n]; exact typeII_beta_bound N (R0 N * 2 ^ j) hL hM n)
      (fun n hn => by rw [hβ n, ite_eq_right hn]) c hc
    rw [typeII_block η hA c hc0 (R0 N * 2 ^ j) (D0 N * 2 ^ i) (2 * (D0 N * 2 ^ i)) β hβ]
    exact hH
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hB : (0 : ℝ) ≤ C₀ * (N : ℝ) * Real.log (N : ℝ) ^ (-(20 : ℝ)) :=
    mul_nonneg (mul_nonneg hC₀.le (Nat.cast_nonneg N)) (Real.rpow_nonneg hLpos.le _)
  have hpow : Real.log (N : ℝ) ^ (2 : ℝ) * Real.log (N : ℝ) ^ (-(20 : ℝ)) =
      Real.log (N : ℝ) ^ (-(18 : ℝ)) := by
    rw [← Real.rpow_add hLpos]
    congr 1
    norm_num
  have hsum : ‖T3 N (Fc ε η N k c)‖ ≤
      ∑ _i ∈ Finset.range (Nat.log 2 N + 1), ∑ _j ∈ Finset.range (Nat.log 2 N + 1),
        C₀ * (N : ℝ) * Real.log (N : ℝ) ^ (-(20 : ℝ)) := by
    rw [hT]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i hi => ?_))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j hj => ?_))
    exact hblock i hi j hj
  calc ‖T3 N (Fc ε η N k c)‖
      ≤ ∑ _i ∈ Finset.range (Nat.log 2 N + 1), ∑ _j ∈ Finset.range (Nat.log 2 N + 1),
          C₀ * (N : ℝ) * Real.log (N : ℝ) ^ (-(20 : ℝ)) := hsum
    _ = ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2 *
          (C₀ * (N : ℝ) * Real.log (N : ℝ) ^ (-(20 : ℝ))) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
    _ ≤ 9 * Real.log (N : ℝ) ^ (2 : ℝ) *
          (C₀ * (N : ℝ) * Real.log (N : ℝ) ^ (-(20 : ℝ))) :=
        mul_le_mul_of_nonneg_right (typeII_count N h2N hL) hB
    _ = 9 * C₀ * (N : ℝ) * Real.log (N : ℝ) ^ (-(18 : ℝ)) := by
        rw [← hpow]
        ring

end KcThm12
