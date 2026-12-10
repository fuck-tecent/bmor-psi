import Conjectures.Goldbach.KcTargetThm12Existence.InteriorTypeDefs
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorPure
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorWeighted

/- Adapted from zicanc, KcTargetThm12Asymptotic, verified at d0eb482f7 (Apache-2.0). -/


/-!
Comparison of the inner Type I sums of the primes with those of the model.
-/

namespace KcSieveInterior

open Finset KcSieveParameters

variable {ζ : ℝ}

/-! ### Facts for large `N` -/

/-- `log N` exceeds any constant for large `N`. -/
theorem compare_ev_log_ge (K : ℝ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K ≤ Real.log (N : ℝ) := by
  have h2 : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h3 : ∀ᶠ N : ℕ in Filter.atTop, K ≤ Real.log (N : ℝ) :=
    h2.eventually (Filter.eventually_ge_atTop K)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp h3
  exact ⟨N₀, fun N hN => hN₀ N hN⟩

/-- `K * (log N) ^ n ≤ exp ((log N) ^ s)` for large `N`, when `s > 0`. -/
theorem compare_ev_exp (s : ℝ) (hs : 0 < s) (n : ℕ) (K : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      K * Real.log (N : ℝ) ^ n ≤ Real.exp (Real.log (N : ℝ) ^ s) := by
  have h2 : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Filter.Tendsto (fun x : ℝ => x ^ s) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop hs
  have h3 : Filter.Tendsto (fun N : ℕ => Real.exp (Real.log (N : ℝ) ^ s) /
      (Real.log (N : ℝ) ^ s) ^ ((n : ℝ) / s)) Filter.atTop Filter.atTop :=
    (tendsto_exp_div_rpow_atTop ((n : ℝ) / s)).comp (h1.comp h2)
  have h4 : ∀ᶠ N : ℕ in Filter.atTop, K ≤ Real.exp (Real.log (N : ℝ) ^ s) /
      (Real.log (N : ℝ) ^ s) ^ ((n : ℝ) / s) := h3.eventually (Filter.eventually_ge_atTop K)
  have h5 : ∀ᶠ N : ℕ in Filter.atTop, (0 : ℝ) < Real.log (N : ℝ) :=
    h2.eventually (Filter.eventually_gt_atTop (0 : ℝ))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (h4.and h5)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hK, hL⟩ := hN₀ N hN
  have e0 : s * ((n : ℝ) / s) = (n : ℝ) := by field_simp
  have e1 : (Real.log (N : ℝ) ^ s) ^ ((n : ℝ) / s) = Real.log (N : ℝ) ^ n := by
    rw [← Real.rpow_mul hL.le, e0, Real.rpow_natCast]
  rw [e1, le_div_iff₀ (pow_pos hL n)] at hK
  exact hK

/-- `K * log N ≤ N ^ c` for large `N`, when `c > 0`. -/
theorem compare_ev_log_le_rpow (c : ℝ) (hc : 0 < c) (K : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K * Real.log (N : ℝ) ≤ (N : ℝ) ^ c := by
  have h2 : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Filter.Tendsto (fun x : ℝ => c * x) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop hc
  have h3 : Filter.Tendsto (fun N : ℕ => Real.exp (c * Real.log (N : ℝ)) /
      (c * Real.log (N : ℝ)) ^ (1 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_exp_div_rpow_atTop 1).comp (h1.comp h2)
  have h4 : ∀ᶠ N : ℕ in Filter.atTop, K / c ≤ Real.exp (c * Real.log (N : ℝ)) /
      (c * Real.log (N : ℝ)) ^ (1 : ℝ) := h3.eventually (Filter.eventually_ge_atTop (K / c))
  have h5 : ∀ᶠ N : ℕ in Filter.atTop, (0 : ℝ) < Real.log (N : ℝ) :=
    h2.eventually (Filter.eventually_gt_atTop (0 : ℝ))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (h4.and h5)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hK, hL⟩ := hN₀ N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero] at hL
      exact absurd hL (lt_irrefl 0)
    · exact_mod_cast h0
  have hcL : 0 < c * Real.log (N : ℝ) := mul_pos hc hL
  rw [Real.rpow_one, le_div_iff₀ hcL] at hK
  rw [Real.rpow_def_of_pos hNpos, mul_comm (Real.log (N : ℝ)) c]
  calc K * Real.log (N : ℝ) = K / c * (c * Real.log (N : ℝ)) := by field_simp
    _ ≤ Real.exp (c * Real.log (N : ℝ)) := hK

/-! ### Elementary inequalities -/

/-- The product of `1 - x i` is at least `1` minus the sum of the `x i`. -/
theorem compare_prod_one_sub_ge {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ x i) (h1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, x i :=
      Finset.sum_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    have h2 := mul_le_mul_of_nonneg_left ih' (by linarith : (0 : ℝ) ≤ 1 - x a)
    have h3 := mul_nonneg ha0 hs0
    nlinarith

/-- A product of `l / (l - 1)` over distinct integers `l ≥ 2`. -/
theorem compare_prod_ratio_le (S : Finset ℕ) (hS : ∀ l ∈ S, 2 ≤ l) :
    ∏ l ∈ S, ((l : ℝ) / ((l : ℝ) - 1)) ≤ (S.card : ℝ) + 1 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha_notin : a ∉ s := fun hmem => lt_irrefl a (hlt a hmem)
    have ih' := ih (fun l hl => hS l (Finset.mem_insert_of_mem hl))
    have ha2 : 2 ≤ a := hS a (Finset.mem_insert_self a s)
    have hsub : s ⊆ Finset.Ico 2 a := fun l hl =>
      Finset.mem_Ico.mpr ⟨hS l (Finset.mem_insert_of_mem hl), hlt l hl⟩
    have hcard : s.card ≤ a - 2 := by
      have h1 := Finset.card_le_card hsub
      rwa [Nat.card_Ico] at h1
    have hcard' : (s.card : ℝ) + 2 ≤ (a : ℝ) := by
      have h1 : s.card + 2 ≤ a := by omega
      exact_mod_cast h1
    rw [Finset.prod_insert ha_notin, Finset.card_insert_of_notMem ha_notin]
    have ha1 : (0 : ℝ) < (a : ℝ) - 1 := by linarith
    have hprod0 : 0 ≤ ∏ l ∈ s, ((l : ℝ) / ((l : ℝ) - 1)) := Finset.prod_nonneg (fun l hl => by
      have h1 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hS l (Finset.mem_insert_of_mem hl)
      exact div_nonneg (by linarith) (by linarith))
    have h1 : (a : ℝ) / ((a : ℝ) - 1) * ∏ l ∈ s, ((l : ℝ) / ((l : ℝ) - 1)) ≤
        (a : ℝ) / ((a : ℝ) - 1) * ((s.card : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left ih' (div_nonneg (by linarith) ha1.le)
    have h2 : (a : ℝ) / ((a : ℝ) - 1) * ((s.card : ℝ) + 1) ≤ (s.card : ℝ) + 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ ha1]
      nlinarith
    push_cast
    linarith

/-- The number of prime factors is at most twice the logarithm. -/
theorem compare_card_primeFactors_le (n : ℕ) (hn : 1 ≤ n) :
    (n.primeFactors.card : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have h1 : 2 ^ n.primeFactors.card ≤ n := by
    calc 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ n.primeFactors, p :=
          Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have h2 : ((2 : ℝ)) ^ n.primeFactors.card ≤ (n : ℝ) := by exact_mod_cast h1
  have h3 : (n.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h2
  have h4 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h5 : (0 : ℝ) ≤ (n.primeFactors.card : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_nonneg h5 (by linarith : (0 : ℝ) ≤ Real.log 2 - 1 / 2)]

/-- Monotonicity of the logarithm along the natural numbers, zero included. -/
theorem compare_log_mono (x y : ℕ) (hxy : x ≤ y) : Real.log (x : ℝ) ≤ Real.log (y : ℝ) := by
  rcases Nat.eq_zero_or_pos x with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg y
  · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hxy)

/-- Abel's inequality: a nonnegative decreasing weight against a sequence whose
initial-segment sums are bounded. -/
theorem compare_abel (f w : ℕ → ℝ) (B : ℝ) (n₁ n₂ : ℕ) (hw0 : ∀ n, 0 ≤ w n)
    (hw : ∀ n, w (n + 1) ≤ w n) (hB : 0 ≤ B)
    (hF : ∀ m, n₁ ≤ m → m ≤ n₂ → |∑ n ∈ Finset.Icc n₁ m, f n| ≤ B) :
    |∑ n ∈ Finset.Icc n₁ n₂, w n * f n| ≤ w n₁ * B := by
  rcases Nat.lt_or_ge n₂ n₁ with hlt | hle
  · rw [Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty, abs_zero]
    exact mul_nonneg (hw0 n₁) hB
  · have key : ∀ m, n₁ ≤ m → m ≤ n₂ →
        |∑ n ∈ Finset.Icc n₁ m, w n * f n - w m * ∑ n ∈ Finset.Icc n₁ m, f n| ≤
          (w n₁ - w m) * B := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        intro _
        simp
      | succ m hm ih =>
        intro hm2
        have ih' := ih (by omega)
        have hFm := hF m hm (by omega)
        have hm' : n₁ ≤ m + 1 := by omega
        rw [Finset.sum_Icc_succ_top hm', Finset.sum_Icc_succ_top hm']
        have e : ∑ n ∈ Finset.Icc n₁ m, w n * f n + w (m + 1) * f (m + 1) -
            w (m + 1) * (∑ n ∈ Finset.Icc n₁ m, f n + f (m + 1)) =
            (∑ n ∈ Finset.Icc n₁ m, w n * f n - w m * ∑ n ∈ Finset.Icc n₁ m, f n) +
            (w m - w (m + 1)) * ∑ n ∈ Finset.Icc n₁ m, f n := by ring
        rw [e]
        have hwm : 0 ≤ w m - w (m + 1) := by linarith [hw m]
        have h1 : |(w m - w (m + 1)) * ∑ n ∈ Finset.Icc n₁ m, f n| ≤
            (w m - w (m + 1)) * B := by
          rw [abs_mul, abs_of_nonneg hwm]
          exact mul_le_mul_of_nonneg_left hFm hwm
        have h2 := abs_add_le
          (∑ n ∈ Finset.Icc n₁ m, w n * f n - w m * ∑ n ∈ Finset.Icc n₁ m, f n)
          ((w m - w (m + 1)) * ∑ n ∈ Finset.Icc n₁ m, f n)
        have e2 : (w n₁ - w (m + 1)) * B = (w n₁ - w m) * B + (w m - w (m + 1)) * B := by ring
        rw [e2]
        linarith
    have h1 := key n₂ hle le_rfl
    have h2 := hF n₂ hle le_rfl
    have h3 : |w n₂ * ∑ n ∈ Finset.Icc n₁ n₂, f n| ≤ w n₂ * B := by
      rw [abs_mul, abs_of_nonneg (hw0 n₂)]
      exact mul_le_mul_of_nonneg_left h2 (hw0 n₂)
    have h4 := abs_add_le
      (∑ n ∈ Finset.Icc n₁ n₂, w n * f n - w n₂ * ∑ n ∈ Finset.Icc n₁ n₂, f n)
      (w n₂ * ∑ n ∈ Finset.Icc n₁ n₂, f n)
    rw [sub_add_cancel] at h4
    have e2 : w n₁ * B = (w n₁ - w n₂) * B + w n₂ * B := by ring
    rw [e2]
    linarith

/-- The algebra of the comparison of the two sieve estimates. -/
theorem compare_combine (P M r ρ V1 V2 κ T E x y A A' : ℝ)
    (hP : |P - r * ρ * V1| ≤ r * ρ * E + A) (hM : |M - r * V2| ≤ r * E + A')
    (key : κ * V2 = V1 * T) (hV0 : 0 ≤ V1) (hV1 : V1 ≤ 1) (hκ : 0 ≤ κ)
    (hT : 1 - y ≤ T) (hT1 : T ≤ 1) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ 1 + 2 * x) (hx : x ≤ 1 / 2)
    (hr : 0 ≤ r) (hE : 0 ≤ E) :
    |P - κ * M| ≤ r * (2 * E + 2 * x + y + κ * E) + A + κ * A' := by
  have h1 : P - κ * M = (P - r * ρ * V1) + r * V1 * (ρ - T) + κ * (r * V2 - M) := by
    linear_combination (-r) * key
  have hρT : 0 ≤ ρ - T := by linarith
  have h2 : |r * V1 * (ρ - T)| ≤ r * (2 * x + y) := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hr hV0) hρT)]
    calc r * V1 * (ρ - T) ≤ r * 1 * (2 * x + y) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hV1 hr) (by linarith) hρT (by linarith)
      _ = r * (2 * x + y) := by ring
  have h3 : |κ * (r * V2 - M)| ≤ κ * (r * E + A') := by
    rw [abs_mul, abs_of_nonneg hκ, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hM hκ
  have h4 : r * ρ * E ≤ r * (2 * E) := by
    have hρ2 : ρ ≤ 2 := by linarith
    calc r * ρ * E = r * (ρ * E) := by ring
      _ ≤ r * (2 * E) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρ2 hE) hr
  have h5 := abs_add_le ((P - r * ρ * V1) + r * V1 * (ρ - T)) (κ * (r * V2 - M))
  have h6 := abs_add_le (P - r * ρ * V1) (r * V1 * (ρ - T))
  rw [h1]
  have e : r * (2 * E + 2 * x + y + κ * E) + A + κ * A' =
      (r * (2 * E) + A) + r * (2 * x + y) + κ * (r * E + A') := by ring
  rw [e]
  linarith

/-- The final numerical step for the initial-segment sums. -/
theorem compare_numeric (L r ra κ E x y A A' u : ℝ) (hL : 1 ≤ L) (hr0 : 0 ≤ r) (hr : r ≤ ra)
    (hκ : κ ≤ 2 * L + 1) (hE0 : 0 ≤ E) (hx : x = 2 * L * E)
    (hEu : 18 * E ≤ u) (hy : 2 * y ≤ u * L) (hA' : 0 ≤ A') (hAA : A' ≤ A) :
    (r * (2 * E + 2 * x + y + κ * E) + A + κ * A') / L ≤ ra * u + 4 * A := by
  have hL0 : 0 < L := by linarith
  have hu0 : 0 ≤ u := by linarith
  rw [div_le_iff₀ hL0]
  have h1 : 2 * E + 2 * x + y + κ * E ≤ u * L := by
    have hκE : κ * E ≤ (2 * L + 1) * E := mul_le_mul_of_nonneg_right hκ hE0
    have hLE : 0 ≤ (L - 1) * E := mul_nonneg (by linarith) hE0
    have h18 : 18 * E * L ≤ u * L := mul_le_mul_of_nonneg_right hEu hL0.le
    rw [hx]
    nlinarith
  have h2 : r * (2 * E + 2 * x + y + κ * E) ≤ ra * (u * L) := by
    calc r * (2 * E + 2 * x + y + κ * E) ≤ r * (u * L) := mul_le_mul_of_nonneg_left h1 hr0
      _ ≤ ra * (u * L) := mul_le_mul_of_nonneg_right hr (mul_nonneg hu0 hL0.le)
  have hA0 : 0 ≤ A := le_trans hA' hAA
  have h3 : κ * A' ≤ (2 * L + 1) * A := by
    calc κ * A' ≤ (2 * L + 1) * A' := mul_le_mul_of_nonneg_right hκ hA'
      _ ≤ (2 * L + 1) * A := mul_le_mul_of_nonneg_left hAA (by linarith)
  have h4 : 0 ≤ (L - 1) * A := mul_nonneg (by linarith) hA0
  nlinarith

/-- Smallness of the sieve error against a power of the logarithm. -/
theorem compare_small_E (L t : ℝ) (hL : 1 ≤ L) (hE : 18 * L ^ 21 ≤ Real.exp t) :
    18 * Real.exp (-t) ≤ (L ^ 21)⁻¹ := by
  have hL21 : 0 < L ^ 21 := pow_pos (by linarith) 21
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos t)]
  calc (18 : ℝ) = (L ^ 21)⁻¹ * (18 * L ^ 21) := by
        rw [mul_comm (18 : ℝ) (L ^ 21), ← mul_assoc, inv_mul_cancel₀ hL21.ne', one_mul]
    _ ≤ (L ^ 21)⁻¹ * Real.exp t := mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr hL21.le)

/-- Smallness of the contribution of the prime factors of the multiplier. -/
theorem compare_small_y (L y₀ : ℝ) (k : ℕ) (hL : 1 ≤ L)
    (hY : (2 * (k : ℝ) + 2) * L ^ 10 ≤ y₀) :
    2 ≤ y₀ ∧ 2 * ((k : ℝ) / (y₀ - 1) ^ 2) ≤ (L ^ 20)⁻¹ := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hL10 : (1 : ℝ) ≤ L ^ 10 := one_le_pow₀ hL
  have h0 := mul_le_mul_of_nonneg_left hL10 (by linarith : (0 : ℝ) ≤ 2 * (k : ℝ) + 2)
  have h2 : 2 ≤ y₀ := by linarith
  have hkL : 0 ≤ (k : ℝ) * L ^ 10 := mul_nonneg hk0 (by linarith)
  have h3 : ((k : ℝ) + 1) * L ^ 10 ≤ y₀ - 1 := by nlinarith
  have h4 : 0 < ((k : ℝ) + 1) * L ^ 10 := mul_pos (by linarith) (by linarith)
  have h5 : (((k : ℝ) + 1) * L ^ 10) ^ 2 ≤ (y₀ - 1) ^ 2 := pow_le_pow_left₀ h4.le h3 2
  have hL20 : 0 < L ^ 20 := pow_pos (by linarith) 20
  have h6 : 0 < (y₀ - 1) ^ 2 := lt_of_lt_of_le (pow_pos h4 2) h5
  have h7 : (((k : ℝ) + 1) * L ^ 10) ^ 2 = ((k : ℝ) + 1) ^ 2 * L ^ 20 := by ring
  rw [h7] at h5
  refine ⟨h2, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ h6, inv_mul_eq_div, le_div_iff₀ hL20]
  have h8 : 0 ≤ ((k : ℝ) ^ 2 + 1) * L ^ 20 := mul_nonneg (by positivity) hL20.le
  nlinarith

/-- The comparison of the final bounds with the bounds of the statements. -/
theorem compare_final (L X51 X1 X52 ra : ℝ) (hL : 1 ≤ L) (hra : 0 ≤ ra) (hX51 : 0 ≤ X51)
    (h4 : 4 * L ≤ X1) (hX : X52 = X51 * X1) :
    ra * (L ^ 21)⁻¹ + 4 * X51 ≤ ra * (L ^ 20)⁻¹ + X52 ∧
      L * (ra * (L ^ 21)⁻¹ + 4 * X51) ≤ ra * (L ^ 20)⁻¹ + X52 := by
  have hL0 : 0 < L := by linarith
  have e21 : L ^ 21 = L ^ 20 * L := by ring
  have hinv : (L ^ 21)⁻¹ * L = (L ^ 20)⁻¹ := by
    rw [e21, mul_inv, mul_assoc, inv_mul_cancel₀ hL0.ne', mul_one]
  have hi0 : 0 ≤ (L ^ 21)⁻¹ := inv_nonneg.mpr (pow_nonneg hL0.le 21)
  have hle : (L ^ 21)⁻¹ ≤ (L ^ 20)⁻¹ := by
    rw [← hinv]
    have h1 := mul_le_mul_of_nonneg_left hL hi0
    linarith
  have h1 : X51 * (4 * L) ≤ X51 * X1 := mul_le_mul_of_nonneg_left h4 hX51
  have h2 : 0 ≤ X51 * (L - 1) := mul_nonneg hX51 (by linarith)
  rw [hX]
  constructor
  · have h3 := mul_le_mul_of_nonneg_left hle hra
    linarith
  · have e : L * (ra * (L ^ 21)⁻¹ + 4 * X51) = ra * ((L ^ 21)⁻¹ * L) + X51 * (4 * L) := by ring
    rw [e, hinv]
    linarith

/-! ### The range of summation -/

theorem compare_zz_pos (N : ℕ) : 0 < zz ζ N := Real.exp_pos _

theorem compare_u0_pos (η : ℝ) (hη : 0 < η) (N : ℕ) (hN : 1 ≤ N) : 1 ≤ u0 η N := by
  unfold u0
  rw [Nat.one_le_ceil_iff]
  have h1 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  exact mul_pos hη h1

theorem compare_u0_le (η : ℝ) (hη1 : η ≤ 1) (N : ℕ) : u0 η N ≤ N := by
  unfold u0
  rw [Nat.ceil_le]
  have h1 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

theorem compare_v0_lt (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (N : ℕ) (hN : 1 ≤ N) :
    v0 η N < N := by
  unfold v0
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [Nat.floor_lt (mul_nonneg (by linarith) hN'.le)]
  nlinarith [mul_pos hη hN']

theorem compare_nlo_pos (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (N : ℕ) (hN : 1 ≤ N) (a : ℕ)
    (ha : 1 ≤ a) : 1 ≤ nlo η N a := by
  have hv := compare_v0_lt η hη hη1 N hN
  unfold nlo
  rw [Nat.le_div_iff_mul_le (by omega)]
  omega

theorem compare_range (η : ℝ) (hη1 : η ≤ 1) (N a n : ℕ) (hn : n ≤ nhi η N a) :
    a * n + u0 η N ≤ N := by
  have hu := compare_u0_le η hη1 N
  have h1 : a * n ≤ a * nhi η N a := Nat.mul_le_mul_left a hn
  have h2 : a * nhi η N a ≤ N - u0 η N := by
    unfold nhi
    exact Nat.mul_div_le _ _
  omega

theorem compare_range_facts (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (N a m n : ℕ) (hN : 1 ≤ N)
    (ha : 1 ≤ a) (hm : m ≤ nhi η N a) (hn : n ∈ Finset.Icc (nlo η N a) m) :
    1 ≤ n ∧ a * n < N ∧ n ≤ N := by
  obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
  have hnpos : 1 ≤ n := le_trans (compare_nlo_pos η hη hη1 N hN a ha) hn1
  have hr := compare_range η hη1 N a n (le_trans hn2 hm)
  have hu := compare_u0_pos η hη N hN
  have h3 : n ≤ a * n := Nat.le_mul_of_pos_left n ha
  refine ⟨hnpos, by omega, by omega⟩

/-! ### The sifting primes -/

theorem compare_mem_PA (N a l : ℕ) :
    l ∈ PA ζ N a ↔ l.Prime ∧ ¬ l ∣ a ∧ ¬ l ∣ N ∧ (l : ℝ) ≤ zz ζ N := by
  unfold PA
  rw [Finset.mem_filter, Finset.mem_range, Nat.lt_add_one_iff,
    Nat.le_floor_iff (compare_zz_pos N).le]
  tauto

theorem compare_mem_PN (N l : ℕ) :
    l ∈ PN ζ N ↔ l.Prime ∧ ¬ l ∣ N ∧ (l : ℝ) ≤ zz ζ N := by
  unfold PN
  rw [Finset.mem_filter, Finset.mem_range, Nat.lt_add_one_iff,
    Nat.le_floor_iff (compare_zz_pos N).le]
  tauto

theorem compare_three_le (N l : ℕ) (hN : Even N) (hlp : l.Prime) (hlN : ¬ l ∣ N) : 3 ≤ l := by
  have h2 := hlp.two_le
  rcases Nat.lt_or_ge l 3 with h | h
  · exfalso
    have h3 : l = 2 := by omega
    rw [h3] at hlN
    exact hlN (even_iff_two_dvd.mp hN)
  · exact h

theorem compare_not_dvd_prime (N a n p : ℕ) (hpp : p.Prime) (haN : Nat.Coprime a N)
    (hnN : Nat.Coprime n N) (hlt : a * n < N) (hpN : p ∣ N) : ¬ p ∣ N - a * n := by
  intro hpM
  have h4 : (N - a * n) + a * n = N := by omega
  have h3 : p ∣ (N - a * n) + a * n := by
    rw [h4]
    exact hpN
  have h5 : p ∣ a * n := (Nat.dvd_add_right hpM).mp h3
  rcases (Nat.Prime.dvd_mul hpp).mp h5 with h6 | h6
  · exact Nat.not_coprime_of_dvd_of_dvd hpp.one_lt h6 hpN haN
  · exact Nat.not_coprime_of_dvd_of_dvd hpp.one_lt h6 hpN hnN

/-- A modulus with a common factor with `N` detects no cofactor prime to `N`. -/
theorem compare_not_dvd (N a h n : ℕ) (haN : Nat.Coprime a N) (hnN : Nat.Coprime n N)
    (hlt : a * n < N) (hhN : ¬ Nat.Coprime h N) : ¬ h ∣ N - a * n := by
  intro hd
  obtain ⟨p, hpp, hph, hpN⟩ := Nat.Prime.not_coprime_iff_dvd.mp hhN
  exact compare_not_dvd_prime N a n p hpp haN hnN hlt hpN (dvd_trans hph hd)

/-- The criterion for the cofactor `(N - a n) / h` to be free of prime factors up to `z`. -/
theorem compare_rough_iff (N a h n : ℕ) (hz : ∀ p ∈ h.primeFactors, zz ζ N < (p : ℝ))
    (haN : Nat.Coprime a N) (hnN : Nat.Coprime n N) (hlt : a * n < N) (hd : h ∣ N - a * n) :
    (∀ p ∈ ((N - a * n) / h).primeFactors, zz ζ N < (p : ℝ)) ↔
      ∀ l ∈ PA ζ N a, ¬ l ∣ N - a * n := by
  have hM0 : N - a * n ≠ 0 := by omega
  obtain ⟨M', hM'⟩ := hd
  have hh0 : h ≠ 0 := by
    intro h0
    rw [h0, Nat.zero_mul] at hM'
    exact hM0 hM'
  have hM'0 : M' ≠ 0 := by
    intro h0
    rw [h0, Nat.mul_zero] at hM'
    exact hM0 hM'
  have hdiv : (N - a * n) / h = M' := by
    rw [hM']
    exact Nat.mul_div_cancel_left M' (Nat.pos_of_ne_zero hh0)
  rw [hdiv]
  constructor
  · intro hr l hl hlM
    obtain ⟨hlp, -, -, hlz⟩ := (compare_mem_PA N a l).mp hl
    rw [hM'] at hlM
    rcases (Nat.Prime.dvd_mul hlp).mp hlM with h1 | h1
    · exact absurd (hz l (Nat.mem_primeFactors.mpr ⟨hlp, h1, hh0⟩)) (not_lt.mpr hlz)
    · exact absurd (hr l (Nat.mem_primeFactors.mpr ⟨hlp, h1, hM'0⟩)) (not_lt.mpr hlz)
  · intro hPA p hp
    obtain ⟨hpp, hpM', -⟩ := Nat.mem_primeFactors.mp hp
    by_contra hle
    rw [not_lt] at hle
    have hpM : p ∣ N - a * n := by
      rw [hM']
      exact Dvd.dvd.mul_left hpM' h
    have hpN : ¬ p ∣ N := fun hpN => compare_not_dvd_prime N a n p hpp haN hnN hlt hpN hpM
    have hpa : ¬ p ∣ a := by
      intro hpa
      have h4 : (N - a * n) + a * n = N := by omega
      have h3 : p ∣ (N - a * n) + a * n := Dvd.dvd.add hpM (Dvd.dvd.mul_right hpa n)
      rw [h4] at h3
      exact Nat.not_coprime_of_dvd_of_dvd hpp.one_lt hpa h3 haN
    exact hPA p ((compare_mem_PA N a p).mpr ⟨hpp, hpa, hpN, hle⟩) hpM

/-! ### Real versions of the weights -/

/-- The real indicator of the integers without prime factors up to `z`. -/
noncomputable def compare_rz (z : ℝ) (n : ℕ) : ℝ :=
  if ∀ p ∈ n.primeFactors, z < (p : ℝ) then 1 else 0

/-- The real weight of the primes. -/
noncomputable def compare_g1 (N n : ℕ) : ℝ :=
  if n.Prime ∧ ¬ (n ∣ N) ∧ n ≤ N then Real.log (n : ℝ) / Real.log (N : ℝ) else 0

/-- The real weight of the model. -/
noncomputable def compare_g2 (N n : ℕ) : ℝ :=
  if Nat.Coprime n N ∧ 1 ≤ n ∧ n ≤ N then 1 else 0

/-- The difference of the two weighted terms at `n`. -/
noncomputable def compare_dl (ζ : ℝ) (N a h n : ℕ) : ℝ :=
  if h ∣ N - a * n then
    compare_rz (zz ζ N) ((N - a * n) / h) *
      (compare_g1 N n - kappa ζ N / Real.log (N : ℝ) * compare_g2 N n)
  else 0

theorem compare_Rz_eq (z : ℝ) (n : ℕ) : Rz z n = ((compare_rz z n : ℝ) : ℂ) := by
  unfold Rz compare_rz
  split_ifs <;> simp

theorem compare_c1_eq (N n : ℕ) : c1 N n = ((compare_g1 N n : ℝ) : ℂ) := by
  unfold c1 compare_g1
  split_ifs <;> simp

theorem compare_c2_eq (N n : ℕ) : c2 N n = ((compare_g2 N n : ℝ) : ℂ) := by
  unfold c2 compare_g2
  split_ifs <;> simp

theorem compare_S2_eq (η : ℝ) (N a h : ℕ) :
    S2 ζ η N a h (c1 N) - ((kappa ζ N / Real.log (N : ℝ) : ℝ) : ℂ) * S2 ζ η N a h (c2 N) =
      ((∑ n ∈ Finset.Icc (nlo η N a) (nhi η N a), compare_dl ζ N a h n : ℝ) : ℂ) := by
  unfold S2
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [compare_Rz_eq, compare_c1_eq, compare_c2_eq]
  unfold compare_dl
  split_ifs with hd
  · push_cast
    ring
  · simp

theorem compare_S1_eq (η : ℝ) (N a h : ℕ) :
    S1 ζ η N a h (c1 N) - ((kappa ζ N / Real.log (N : ℝ) : ℝ) : ℂ) * S1 ζ η N a h (c2 N) =
      ((∑ n ∈ Finset.Icc (nlo η N a) (nhi η N a),
        Real.log (((N - a * n) / h : ℕ) : ℝ) * compare_dl ζ N a h n : ℝ) : ℂ) := by
  unfold S1
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [compare_Rz_eq, compare_c1_eq, compare_c2_eq]
  unfold compare_dl
  split_ifs with hd
  · push_cast
    ring
  · simp

theorem compare_dl_split (N a h n : ℕ) :
    compare_dl ζ N a h n =
      (if h ∣ N - a * n then compare_rz (zz ζ N) ((N - a * n) / h) * compare_g1 N n else 0) -
        kappa ζ N / Real.log (N : ℝ) *
          (if h ∣ N - a * n then compare_rz (zz ζ N) ((N - a * n) / h) * compare_g2 N n
            else 0) := by
  unfold compare_dl
  split_ifs <;> ring

theorem compare_t1 (N a h n : ℕ) (hz : ∀ p ∈ h.primeFactors, zz ζ N < (p : ℝ))
    (haN : Nat.Coprime a N) (hlt : a * n < N) (hnN : n ≤ N) :
    (if h ∣ N - a * n then compare_rz (zz ζ N) ((N - a * n) / h) * compare_g1 N n else 0) =
      (if (n.Prime ∧ ¬ n ∣ N ∧ h ∣ N - a * n ∧ ∀ l ∈ PA ζ N a, ¬ l ∣ N - a * n) then
        Real.log (n : ℝ) else 0) / Real.log (N : ℝ) := by
  by_cases hD : h ∣ N - a * n
  · by_cases hP : n.Prime ∧ ¬ n ∣ N
    · have hC : Nat.Coprime n N := (Nat.Prime.coprime_iff_not_dvd hP.1).mpr hP.2
      have hRQ := compare_rough_iff N a h n hz haN hC hlt hD
      have hg : n.Prime ∧ ¬ n ∣ N ∧ n ≤ N := ⟨hP.1, hP.2, hnN⟩
      by_cases hQ : ∀ l ∈ PA ζ N a, ¬ l ∣ N - a * n
      · have hR : ∀ p ∈ ((N - a * n) / h).primeFactors, zz ζ N < (p : ℝ) := hRQ.mpr hQ
        have hc : n.Prime ∧ ¬ n ∣ N ∧ h ∣ N - a * n ∧ ∀ l ∈ PA ζ N a, ¬ l ∣ N - a * n :=
          ⟨hP.1, hP.2, hD, hQ⟩
        rw [ite_eq_left hD, compare_rz, ite_eq_left hR, compare_g1, ite_eq_left hg, ite_eq_left hc, one_mul]
      · have hR : ¬ ∀ p ∈ ((N - a * n) / h).primeFactors, zz ζ N < (p : ℝ) :=
          fun hR => hQ (hRQ.mp hR)
        have hc : ¬ (n.Prime ∧ ¬ n ∣ N ∧ h ∣ N - a * n ∧ ∀ l ∈ PA ζ N a, ¬ l ∣ N - a * n) :=
          fun hh => hQ hh.2.2.2
        rw [ite_eq_left hD, compare_rz, ite_eq_right hR, ite_eq_right hc, zero_mul, zero_div]
    · have hg : ¬ (n.Prime ∧ ¬ n ∣ N ∧ n ≤ N) := fun hh => hP ⟨hh.1, hh.2.1⟩
      have hc : ¬ (n.Prime ∧ ¬ n ∣ N ∧ h ∣ N - a * n ∧ ∀ l ∈ PA ζ N a, ¬ l ∣ N - a * n) :=
        fun hh => hP ⟨hh.1, hh.2.1⟩
      rw [ite_eq_left hD, compare_g1, ite_eq_right hg, ite_eq_right hc, mul_zero, zero_div]
  · have hc : ¬ (n.Prime ∧ ¬ n ∣ N ∧ h ∣ N - a * n ∧ ∀ l ∈ PA ζ N a, ¬ l ∣ N - a * n) :=
      fun hh => hD hh.2.2.1
    rw [ite_eq_right hD, ite_eq_right hc, zero_div]

theorem compare_t2 (N a h n : ℕ) (hz : ∀ p ∈ h.primeFactors, zz ζ N < (p : ℝ))
    (haN : Nat.Coprime a N) (hn1 : 1 ≤ n) (hlt : a * n < N) (hnN : n ≤ N) :
    (if h ∣ N - a * n then compare_rz (zz ζ N) ((N - a * n) / h) * compare_g2 N n else 0) =
      if (Nat.Coprime n N ∧ h ∣ N - a * n ∧ ∀ l ∈ PA ζ N a, ¬ l ∣ N - a * n) then (1 : ℝ)
        else 0 := by
  by_cases hD : h ∣ N - a * n
  · by_cases hC : Nat.Coprime n N
    · have hRQ := compare_rough_iff N a h n hz haN hC hlt hD
      have hg : Nat.Coprime n N ∧ 1 ≤ n ∧ n ≤ N := ⟨hC, hn1, hnN⟩
      by_cases hQ : ∀ l ∈ PA ζ N a, ¬ l ∣ N - a * n
      · have hR : ∀ p ∈ ((N - a * n) / h).primeFactors, zz ζ N < (p : ℝ) := hRQ.mpr hQ
        have hc : Nat.Coprime n N ∧ h ∣ N - a * n ∧ ∀ l ∈ PA ζ N a, ¬ l ∣ N - a * n :=
          ⟨hC, hD, hQ⟩
        rw [ite_eq_left hD, compare_rz, ite_eq_left hR, compare_g2, ite_eq_left hg, ite_eq_left hc, one_mul]
      · have hR : ¬ ∀ p ∈ ((N - a * n) / h).primeFactors, zz ζ N < (p : ℝ) :=
          fun hR => hQ (hRQ.mp hR)
        have hc : ¬ (Nat.Coprime n N ∧ h ∣ N - a * n ∧ ∀ l ∈ PA ζ N a, ¬ l ∣ N - a * n) :=
          fun hh => hQ hh.2.2
        rw [ite_eq_left hD, compare_rz, ite_eq_right hR, ite_eq_right hc, zero_mul]
    · have hg : ¬ (Nat.Coprime n N ∧ 1 ≤ n ∧ n ≤ N) := fun hh => hC hh.1
      have hc : ¬ (Nat.Coprime n N ∧ h ∣ N - a * n ∧ ∀ l ∈ PA ζ N a, ¬ l ∣ N - a * n) :=
        fun hh => hC hh.1
      rw [ite_eq_left hD, compare_g2, ite_eq_right hg, ite_eq_right hc, mul_zero]
  · have hc : ¬ (Nat.Coprime n N ∧ h ∣ N - a * n ∧ ∀ l ∈ PA ζ N a, ¬ l ∣ N - a * n) :=
      fun hh => hD hh.2.1
    rw [ite_eq_right hD, ite_eq_right hc]

/-- The initial-segment sums in terms of the two sifted quantities. -/
theorem compare_sum_eq (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (N a h m : ℕ) (hN : 1 ≤ N)
    (ha : 1 ≤ a) (haN : Nat.Coprime a N) (hz : ∀ p ∈ h.primeFactors, zz ζ N < (p : ℝ))
    (hm : m ≤ nhi η N a) :
    ∑ n ∈ Finset.Icc (nlo η N a) m, compare_dl ζ N a h n =
      (∑ q ∈ (Finset.Icc (nlo η N a) m).filter (fun q => q.Prime ∧ ¬ q ∣ N ∧ h ∣ N - a * q ∧
          ∀ l ∈ PA ζ N a, ¬ l ∣ N - a * q), Real.log (q : ℝ)) / Real.log (N : ℝ) -
      kappa ζ N / Real.log (N : ℝ) *
        (((Finset.Icc (nlo η N a) m).filter (fun n => Nat.Coprime n N ∧ h ∣ N - a * n ∧
          ∀ l ∈ PA ζ N a, ¬ l ∣ N - a * n)).card : ℝ) := by
  rw [Finset.sum_filter, Finset.sum_div, Finset.natCast_card_filter, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  obtain ⟨hn1, hlt, hnN⟩ := compare_range_facts η hη hη1 N a m n hN ha hm hn
  rw [compare_dl_split, compare_t1 N a h n hz haN hlt hnN, compare_t2 N a h n hz haN hn1 hlt hnN]

/-! ### The densities -/

theorem compare_PA_eq (ε : ℝ) (N k : ℕ) (hA : AGood ζ ε N k) (a : ℕ) (ha : a ∈ Aset ε N k) :
    a.primeFactors ⊆ PN ζ N ∧ PA ζ N a = PN ζ N \ a.primeFactors := by
  have ha0 : a ≠ 0 := by
    have h1 := Aset_pos ha
    omega
  have hsub : a.primeFactors ⊆ PN ζ N := by
    intro l hl
    obtain ⟨hlp, hla, -⟩ := Nat.mem_primeFactors.mp hl
    exact (compare_mem_PN N l).mpr ⟨hlp,
      fun hlN => Nat.not_coprime_of_dvd_of_dvd hlp.one_lt hla hlN (hA.cop a ha),
      hA.pf_hi a ha l hl⟩
  refine ⟨hsub, ?_⟩
  ext l
  rw [Finset.mem_sdiff, compare_mem_PA, compare_mem_PN, Nat.mem_primeFactors]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h3, h4⟩, fun h5 => h2 h5.2.1⟩
  · rintro ⟨⟨h1, h3, h4⟩, h5⟩
    exact ⟨h1, fun h2 => h5 ⟨h1, h2, ha0⟩, h3, h4⟩

/-- The relation between the two densities. -/
theorem compare_density (ε : ℝ) (N k : ℕ) (hA : AGood ζ ε N k) (a : ℕ) (ha : a ∈ Aset ε N k) :
    kappa ζ N * V2 ζ N a = V1 ζ N a * ∏ l ∈ a.primeFactors, tw l := by
  obtain ⟨hsub, hPA⟩ := compare_PA_eq ε N k hA a ha
  have h1 : (∏ l ∈ N.primeFactors, ((l : ℝ) / ((l : ℝ) - 1))) *
      ∏ l ∈ N.primeFactors, (1 - 1 / (l : ℝ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro l hl
    have hl2 : (2 : ℝ) ≤ (l : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hl).two_le
    have h1' : (l : ℝ) - 1 ≠ 0 := by
      intro h0
      linarith
    have h0' : (l : ℝ) ≠ 0 := by
      intro h0
      linarith
    field_simp
  have h2 : (∏ l ∈ PA ζ N a, tw l) * ∏ l ∈ a.primeFactors, tw l = ∏ l ∈ PN ζ N, tw l := by
    rw [hPA]
    exact Finset.prod_sdiff hsub
  have h3 : (∏ l ∈ PA ζ N a, tw l) * ∏ l ∈ PA ζ N a, (1 - 1 / (l : ℝ)) = V1 ζ N a := by
    unfold V1
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro l hl
    have hlp : l.Prime := ((compare_mem_PA N a l).mp hl).1
    have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hlp.two_le
    have h1' : (l : ℝ) - 1 ≠ 0 := by
      intro h0
      linarith
    have h0' : (l : ℝ) ≠ 0 := by
      intro h0
      linarith
    unfold tw
    field_simp
    ring
  have alg : ∀ X T R Y W : ℝ, R * W = 1 → (X * T * R) * (Y * W) = (X * Y) * T := by
    intro X T R Y W hRW
    linear_combination (X * T * Y) * hRW
  unfold kappa V2
  rw [← h2, ← h3]
  exact alg _ _ _ _ _ h1

theorem compare_V1_bounds (N a : ℕ) (hN : Even N) : 0 ≤ V1 ζ N a ∧ V1 ζ N a ≤ 1 := by
  have key : ∀ l ∈ PA ζ N a, 0 ≤ 1 - 1 / ((l : ℝ) - 1) ∧ 1 - 1 / ((l : ℝ) - 1) ≤ 1 := by
    intro l hl
    obtain ⟨hlp, -, hlN, -⟩ := (compare_mem_PA N a l).mp hl
    have h3 : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast compare_three_le N l hN hlp hlN
    have hpos : (0 : ℝ) < (l : ℝ) - 1 := by linarith
    constructor
    · rw [sub_nonneg, div_le_one hpos]
      linarith
    · have h4 : 0 ≤ 1 / ((l : ℝ) - 1) := div_nonneg zero_le_one hpos.le
      linarith
  unfold V1
  exact ⟨Finset.prod_nonneg (fun l hl => (key l hl).1),
    Finset.prod_le_one₀ (fun l hl => (key l hl).1) (fun l hl => (key l hl).2)⟩

theorem compare_tw_bounds (l : ℕ) (hl : 3 ≤ l) : 0 ≤ tw l ∧ tw l ≤ 1 := by
  have h3 : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hpos : (0 : ℝ) < ((l : ℝ) - 1) ^ 2 := pow_pos (by linarith) 2
  have h1 : (1 : ℝ) ≤ ((l : ℝ) - 1) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (l : ℝ) - 2) (by linarith : (0 : ℝ) ≤ (l : ℝ))]
  unfold tw
  constructor
  · rw [sub_nonneg, div_le_one hpos]
    exact h1
  · have h4 : 0 ≤ 1 / ((l : ℝ) - 1) ^ 2 := div_nonneg zero_le_one hpos.le
    linarith

theorem compare_kappa_bounds (N : ℕ) (hN : Even N) (hN1 : 1 ≤ N) :
    0 ≤ kappa ζ N ∧ kappa ζ N ≤ 2 * Real.log (N : ℝ) + 1 := by
  have hPN : ∀ l ∈ PN ζ N, 0 ≤ tw l ∧ tw l ≤ 1 := by
    intro l hl
    obtain ⟨hlp, hlN, -⟩ := (compare_mem_PN N l).mp hl
    exact compare_tw_bounds l (compare_three_le N l hN hlp hlN)
  have h1 : 0 ≤ ∏ l ∈ PN ζ N, tw l := Finset.prod_nonneg (fun l hl => (hPN l hl).1)
  have h2 : ∏ l ∈ PN ζ N, tw l ≤ 1 :=
    Finset.prod_le_one₀ (fun l hl => (hPN l hl).1) (fun l hl => (hPN l hl).2)
  have h3 : 0 ≤ ∏ l ∈ N.primeFactors, ((l : ℝ) / ((l : ℝ) - 1)) :=
    Finset.prod_nonneg (fun l hl => by
      have h4 : (2 : ℝ) ≤ (l : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hl).two_le
      exact div_nonneg (by linarith) (by linarith))
  have h4 : ∏ l ∈ N.primeFactors, ((l : ℝ) / ((l : ℝ) - 1)) ≤ (N.primeFactors.card : ℝ) + 1 :=
    compare_prod_ratio_le N.primeFactors
      (fun l hl => (Nat.prime_of_mem_primeFactors hl).two_le)
  have h5 := compare_card_primeFactors_le N hN1
  unfold kappa
  constructor
  · exact mul_nonneg h1 h3
  · have h6 := mul_le_mul_of_nonneg_right h2 h3
    linarith

theorem compare_T_bounds (ε : ℝ) (N k : ℕ) (hN : Even N) (hA : AGood ζ ε N k) (a : ℕ)
    (ha : a ∈ Aset ε N k) (hy2 : 2 ≤ Real.exp (Real.log (N : ℝ) ^ (ε / 2))) :
    1 - (k : ℝ) / (Real.exp (Real.log (N : ℝ) ^ (ε / 2)) - 1) ^ 2 ≤
        ∏ l ∈ a.primeFactors, tw l ∧ ∏ l ∈ a.primeFactors, tw l ≤ 1 := by
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, y₀ = Real.exp (Real.log (N : ℝ) ^ (ε / 2)) := ⟨_, rfl⟩
  rw [← hy₀] at hy2 ⊢
  have hl3 : ∀ l ∈ a.primeFactors, 3 ≤ l := by
    intro l hl
    obtain ⟨hlp, hla, -⟩ := Nat.mem_primeFactors.mp hl
    exact compare_three_le N l hN hlp
      (fun hlN => Nat.not_coprime_of_dvd_of_dvd hlp.one_lt hla hlN (hA.cop a ha))
  have hpos : (0 : ℝ) < (y₀ - 1) ^ 2 := pow_pos (by linarith) 2
  have hx : ∀ l ∈ a.primeFactors, 1 / ((l : ℝ) - 1) ^ 2 ≤ 1 / (y₀ - 1) ^ 2 := by
    intro l hl
    have h1 : y₀ < (l : ℝ) := by
      rw [hy₀]
      exact hA.pf_lo a ha l hl
    exact one_div_le_one_div_of_le hpos (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  constructor
  · have h1 : 1 - ∑ l ∈ a.primeFactors, 1 / ((l : ℝ) - 1) ^ 2 ≤
        ∏ l ∈ a.primeFactors, (1 - 1 / ((l : ℝ) - 1) ^ 2) :=
      compare_prod_one_sub_ge a.primeFactors (fun l => 1 / ((l : ℝ) - 1) ^ 2)
        (fun l _ => by positivity)
        (fun l hl => by
          have h4 := (compare_tw_bounds l (hl3 l hl)).1
          unfold tw at h4
          linarith)
    have h2 : ∑ l ∈ a.primeFactors, 1 / ((l : ℝ) - 1) ^ 2 ≤ (k : ℝ) / (y₀ - 1) ^ 2 := by
      calc ∑ l ∈ a.primeFactors, 1 / ((l : ℝ) - 1) ^ 2
          ≤ ∑ _l ∈ a.primeFactors, 1 / (y₀ - 1) ^ 2 := Finset.sum_le_sum hx
        _ = (k : ℝ) / (y₀ - 1) ^ 2 := by
            rw [Finset.sum_const, Aset_card_primeFactors ha, nsmul_eq_mul, mul_one_div]
    have h3 : ∏ l ∈ a.primeFactors, tw l =
        ∏ l ∈ a.primeFactors, (1 - 1 / ((l : ℝ) - 1) ^ 2) :=
      Finset.prod_congr rfl (fun l _ => rfl)
    rw [h3]
    linarith
  · exact Finset.prod_le_one₀ (fun l hl => (compare_tw_bounds l (hl3 l hl)).1)
      (fun l hl => (compare_tw_bounds l (hl3 l hl)).2)

/-! ### The totient of a modulus without small prime factors -/

theorem compare_totient_lower (N h : ℕ)
    (hz : ∀ p ∈ h.primeFactors, zz ζ N < (p : ℝ)) :
    (h : ℝ) * (1 - (h.primeFactors.card : ℝ) / zz ζ N) ≤ (Nat.totient h : ℝ) := by
  have hzpos := compare_zz_pos (ζ := ζ) N
  have e : (Nat.totient h : ℝ) = (h : ℝ) * ∏ p ∈ h.primeFactors, (1 - ((p : ℝ))⁻¹) := by
    have h1 := Nat.totient_eq_mul_prod_factors h
    have h2 : (((Nat.totient h : ℚ)) : ℝ) =
        (((h : ℚ) * ∏ p ∈ h.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by rw [h1]
    push_cast at h2
    exact h2
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg h)
  have hx : ∀ p ∈ h.primeFactors,
      0 ≤ ((p : ℝ))⁻¹ ∧ ((p : ℝ))⁻¹ ≤ (zz ζ N)⁻¹ ∧ ((p : ℝ))⁻¹ ≤ 1 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact ⟨inv_nonneg.mpr (by linarith), inv_anti₀ hzpos (hz p hp).le,
      inv_le_one_of_one_le₀ (by linarith)⟩
  have h1 : 1 - ∑ p ∈ h.primeFactors, ((p : ℝ))⁻¹ ≤ ∏ p ∈ h.primeFactors, (1 - ((p : ℝ))⁻¹) :=
    compare_prod_one_sub_ge h.primeFactors (fun p => ((p : ℝ))⁻¹)
      (fun p hp => (hx p hp).1) (fun p hp => (hx p hp).2.2)
  have h2 : ∑ p ∈ h.primeFactors, ((p : ℝ))⁻¹ ≤ (h.primeFactors.card : ℝ) / zz ζ N := by
    calc ∑ p ∈ h.primeFactors, ((p : ℝ))⁻¹ ≤ ∑ _p ∈ h.primeFactors, (zz ζ N)⁻¹ :=
          Finset.sum_le_sum (fun p hp => (hx p hp).2.1)
      _ = (h.primeFactors.card : ℝ) / zz ζ N := by
          rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  linarith

theorem compare_rho_bounds (N h : ℕ) (hN1 : 1 ≤ N) (hh : 1 ≤ h)
    (hhN : (h : ℝ) ≤ (N : ℝ) ^ ((23 : ℝ) / 50)) (hz : ∀ p ∈ h.primeFactors, zz ζ N < (p : ℝ))
    (x : ℝ) (hx : x = 2 * Real.log (N : ℝ) * Real.exp (-(Real.log (N : ℝ)) ^ ζ))
    (hx2 : x ≤ 1 / 2) :
    1 ≤ (h : ℝ) / (Nat.totient h : ℝ) ∧ (h : ℝ) / (Nat.totient h : ℝ) ≤ 1 + 2 * x := by
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hh0 : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hφ0 : (0 : ℝ) < (Nat.totient h : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hh
  have hφh : (Nat.totient h : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.totient_le h
  have hL0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNr
  have hE0 : 0 < Real.exp (-(Real.log (N : ℝ)) ^ ζ) := Real.exp_pos _
  have hzE : (zz ζ N)⁻¹ = Real.exp (-(Real.log (N : ℝ)) ^ ζ) := by
    unfold zz cutoff
    rw [Real.exp_neg]
  have hlogh : Real.log (h : ℝ) ≤ Real.log (N : ℝ) := by
    apply Real.log_le_log hh0
    calc (h : ℝ) ≤ (N : ℝ) ^ ((23 : ℝ) / 50) := hhN
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNr (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hcard := compare_card_primeFactors_le h hh
  have hlow := compare_totient_lower N h hz
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact mul_nonneg (mul_nonneg (by norm_num) hL0) hE0.le
  have hcx : (h.primeFactors.card : ℝ) / zz ζ N ≤ x := by
    rw [hx, div_eq_mul_inv, hzE]
    exact mul_le_mul_of_nonneg_right (by linarith) hE0.le
  have hlow2 : (h : ℝ) * (1 - x) ≤ (Nat.totient h : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) hh0.le) hlow
  constructor
  · rw [le_div_iff₀ hφ0]
    linarith
  · rw [div_le_iff₀ hφ0]
    have h1 := mul_le_mul_of_nonneg_left hlow2 (by linarith : (0 : ℝ) ≤ 1 + 2 * x)
    have h2 := mul_nonneg (mul_nonneg hh0.le hx0) (by linarith : (0 : ℝ) ≤ 1 - 2 * x)
    nlinarith

/-! ### The comparison of the two sieve estimates -/

theorem compare_B_nonneg (N a h : ℕ) (hL : 0 ≤ Real.log (N : ℝ)) :
    0 ≤ (N : ℝ) / ((a : ℝ) * (h : ℝ)) * (Real.log (N : ℝ) ^ 21)⁻¹ +
      4 * (N : ℝ) ^ ((51 : ℝ) / 100) := by
  have h1 : 0 ≤ (N : ℝ) / ((a : ℝ) * (h : ℝ)) :=
    div_nonneg (Nat.cast_nonneg N) (mul_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg h))
  have h2 : 0 ≤ (Real.log (N : ℝ) ^ 21)⁻¹ := inv_nonneg.mpr (pow_nonneg hL 21)
  have h3 : 0 ≤ (N : ℝ) ^ ((51 : ℝ) / 100) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have h4 := mul_nonneg h1 h2
  linarith

theorem compare_PM (ε : ℝ) (k N : ℕ) (hN : Even N) (hN1 : 1 ≤ N) (hA : AGood ζ ε N k) (a : ℕ)
    (ha : a ∈ Aset ε N k) (h : ℕ) (hh : 1 ≤ h) (hhN : (h : ℝ) ≤ (N : ℝ) ^ ((23 : ℝ) / 50))
    (hz : ∀ p ∈ h.primeFactors, zz ζ N < (p : ℝ)) (hL18 : 18 ≤ Real.log (N : ℝ))
    (hZ : Real.log (N : ℝ) ^ 22 ≤ zz ζ N)
    (hY : (2 * (k : ℝ) + 2) * Real.log (N : ℝ) ^ 10 ≤ Real.exp (Real.log (N : ℝ) ^ (ε / 2)))
    (cnt P M : ℝ) (hc0 : 0 ≤ cnt) (hcnt : cnt ≤ (N : ℝ) / (a : ℝ))
    (hP : |P - cnt / (Nat.totient h : ℝ) * V1 ζ N a| ≤
      cnt / (Nat.totient h : ℝ) * (Real.log (N : ℝ)) ^ (-(22 : ℝ)) +
        (N : ℝ) ^ ((51 : ℝ) / 100))
    (hM : |M - cnt / (h : ℝ) * V2 ζ N a| ≤
      cnt / (h : ℝ) * (Real.log (N : ℝ)) ^ (-(22 : ℝ)) +
        (N : ℝ) ^ ((1 : ℝ) / 50)) :
    |P / Real.log (N : ℝ) - kappa ζ N / Real.log (N : ℝ) * M| ≤
      (N : ℝ) / ((a : ℝ) * (h : ℝ)) * (Real.log (N : ℝ) ^ 21)⁻¹ +
        4 * (N : ℝ) ^ ((51 : ℝ) / 100) := by
  have hL : 1 ≤ Real.log (N : ℝ) := by linarith
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hh0 : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hφ0 : (0 : ℝ) < (Nat.totient h : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hh
  have e22 : (Real.log (N : ℝ)) ^ (-(22 : ℝ)) = (Real.log (N : ℝ) ^ 22)⁻¹ := by
    rw [Real.rpow_neg hL0.le]
    congr 1
    exact_mod_cast Real.rpow_natCast (Real.log (N : ℝ)) 22
  have e22' : Real.log (N : ℝ) ^ 22 = Real.log (N : ℝ) ^ 21 * Real.log (N : ℝ) := by ring
  have hEu : 18 * (Real.log (N : ℝ)) ^ (-(22 : ℝ)) ≤ (Real.log (N : ℝ) ^ 21)⁻¹ := by
    rw [e22, e22', mul_inv]
    calc
      _ = (Real.log (N : ℝ) ^ 21)⁻¹ * (18 / Real.log (N : ℝ)) := by ring
      _ ≤ (Real.log (N : ℝ) ^ 21)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one hL0).mpr hL18) (by positivity)
      _ = _ := mul_one _
  obtain ⟨hy2, hys⟩ := compare_small_y (Real.log (N : ℝ))
    (Real.exp (Real.log (N : ℝ) ^ (ε / 2))) k hL hY
  have hE0 : 0 ≤ (Real.log (N : ℝ)) ^ (-(22 : ℝ)) := Real.rpow_nonneg hL0.le _
  have e21 : Real.log (N : ℝ) ^ 21 = Real.log (N : ℝ) ^ 20 * Real.log (N : ℝ) := by ring
  have huL : (Real.log (N : ℝ) ^ 21)⁻¹ * Real.log (N : ℝ) = (Real.log (N : ℝ) ^ 20)⁻¹ := by
    rw [e21, mul_inv, mul_assoc, inv_mul_cancel₀ hL0.ne', mul_one]
  have h20 : (Real.log (N : ℝ) ^ 20)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have hx2 : 2 * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (-(22 : ℝ)) ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hEu hL0.le
    nlinarith
  have hEz : Real.exp (-(Real.log (N : ℝ) ^ ζ)) ≤ (Real.log (N : ℝ)) ^ (-(22 : ℝ)) := by
    rw [e22, Real.exp_neg]
    exact inv_anti₀ (by positivity) hZ
  have hxZ := mul_le_mul_of_nonneg_left hEz (by positivity : 0 ≤ 2 * Real.log (N : ℝ))
  obtain ⟨hρ1, hρ2Z⟩ := compare_rho_bounds N h hN1 hh hhN hz _ rfl (hxZ.trans hx2)
  have hρ2 := hρ2Z.trans (show
    1 + 2 * (2 * Real.log (N : ℝ) * Real.exp (-(Real.log (N : ℝ) ^ ζ))) ≤
      1 + 2 * (2 * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (-(22 : ℝ))) by linarith [hxZ])
  obtain ⟨hV0, hV1⟩ := compare_V1_bounds N a hN
  obtain ⟨hκ0, hκ1⟩ := compare_kappa_bounds N hN hN1
  obtain ⟨hT0, hT1⟩ := compare_T_bounds ε N k hN hA a ha hy2
  have key := compare_density ε N k hA a ha
  have e1 : cnt / (Nat.totient h : ℝ) = cnt / (h : ℝ) * ((h : ℝ) / (Nat.totient h : ℝ)) := by
    field_simp
  rw [e1] at hP
  have hr0 : 0 ≤ cnt / (h : ℝ) := div_nonneg hc0 hh0.le
  have hr : cnt / (h : ℝ) ≤ (N : ℝ) / ((a : ℝ) * (h : ℝ)) := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right hcnt hh0.le
  have hcomb := compare_combine P M (cnt / (h : ℝ)) ((h : ℝ) / (Nat.totient h : ℝ)) (V1 ζ N a)
    (V2 ζ N a) (kappa ζ N) (∏ l ∈ a.primeFactors, tw l)
    ((Real.log (N : ℝ)) ^ (-(22 : ℝ)))
    (2 * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (-(22 : ℝ)))
    ((k : ℝ) / (Real.exp (Real.log (N : ℝ) ^ (ε / 2)) - 1) ^ 2)
    ((N : ℝ) ^ ((51 : ℝ) / 100)) ((N : ℝ) ^ ((1 : ℝ) / 50))
    hP hM key hV0 hV1 hκ0 hT0 hT1 hρ1 hρ2 hx2 hr0 hE0
  have hys' : 2 * ((k : ℝ) / (Real.exp (Real.log (N : ℝ) ^ (ε / 2)) - 1) ^ 2) ≤
      (Real.log (N : ℝ) ^ 21)⁻¹ * Real.log (N : ℝ) := by
    rw [huL]
    exact hys
  have hnum := compare_numeric (Real.log (N : ℝ)) (cnt / (h : ℝ))
    ((N : ℝ) / ((a : ℝ) * (h : ℝ))) (kappa ζ N)
    ((Real.log (N : ℝ)) ^ (-(22 : ℝ)))
    (2 * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (-(22 : ℝ)))
    ((k : ℝ) / (Real.exp (Real.log (N : ℝ) ^ (ε / 2)) - 1) ^ 2)
    ((N : ℝ) ^ ((51 : ℝ) / 100)) ((N : ℝ) ^ ((1 : ℝ) / 50)) ((Real.log (N : ℝ) ^ 21)⁻¹)
    hL hr0 hr hκ1 hE0 rfl hEu hys' (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    (Real.rpow_le_rpow_of_exponent_le hNr (by norm_num))
  have e2 : P / Real.log (N : ℝ) - kappa ζ N / Real.log (N : ℝ) * M =
      (P - kappa ζ N * M) / Real.log (N : ℝ) := by ring
  rw [e2, abs_div, abs_of_pos hL0]
  exact le_trans (div_le_div_of_nonneg_right hcomb hL0.le) hnum

/-- The initial-segment sums of the difference are small. -/
theorem compare_initial (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) (C : ℝ) (hC0 : 0 ≤ C) (hC : ProgressionEstimate C)
    (ε : ℝ) (hε : 0 < ε) (k : ℕ) (η : ℝ) (hη : 0 < η) (hη4 : η ≤ 1 / 4) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → AGood ζ ε N k → ∀ a ∈ Aset ε N k, ∀ h : ℕ,
      1 ≤ h → (h : ℝ) ≤ (N : ℝ) ^ ((23 : ℝ) / 50) → (∀ p ∈ h.primeFactors, zz ζ N < (p : ℝ)) →
      ∀ m : ℕ, nlo η N a ≤ m → m ≤ nhi η N a →
      |∑ n ∈ Finset.Icc (nlo η N a) m, compare_dl ζ N a h n| ≤
        (N : ℝ) / ((a : ℝ) * (h : ℝ)) * (Real.log (N : ℝ) ^ 21)⁻¹ +
          4 * (N : ℝ) ^ ((51 : ℝ) / 100) := by
  obtain ⟨N₁, hN₁⟩ := eventually_sieveP hζ₀ hζ₁ 22 C hC0 hC
  obtain ⟨N₂, hN₂⟩ := eventually_sieveM hζ₀ hζ₁ (ν := 1 / 50) (by norm_num) 22
  obtain ⟨N₃, hN₃⟩ := compare_ev_log_ge 18
  obtain ⟨N₄, hN₄⟩ := compare_ev_exp ζ hζ₀ 22 1
  obtain ⟨N₅, hN₅⟩ := compare_ev_exp (ε / 2) (by linarith) 10 (2 * (k : ℝ) + 2)
  refine ⟨max 1 (max N₁ (max N₂ (max N₃ (max N₄ N₅)))),
    fun N hN hNe hA a ha h hh hhN hz m hm1 hm2 => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨hN1, hNN₁, hNN₂, hNN₃, hNN₄, hNN₅⟩ := hN
  have hL18 := hN₃ N hNN₃
  have hL : 1 ≤ Real.log (N : ℝ) := by linarith
  have ha1 := Aset_pos ha
  have haN := hA.cop a ha
  have hη1 : η ≤ 1 := by linarith
  have hB0 := compare_B_nonneg N a h (by linarith)
  have ham : a * m + u0 η N ≤ N := compare_range η hη1 N a m hm2
  rw [compare_sum_eq η hη hη1 N a h m hN1 ha1 haN hz hm2]
  by_cases hcop : Nat.Coprime h N
  · have hP := hN₁ N hNN₁ a h (nlo η N a) m ha1 (hA.pf_hi a ha) hh hhN hcop hz
      (by omega) (by omega)
    have hM := hN₂ N hNN₂ a h (nlo η N a) m ha1 (hA.pf_hi a ha) hh hcop hz
      (by omega) (by omega)
    have hc0 : (0 : ℝ) ≤ ((m + 1 - nlo η N a : ℕ) : ℝ) := Nat.cast_nonneg _
    have hcnt : ((m + 1 - nlo η N a : ℕ) : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
      have h1 := compare_nlo_pos η hη hη1 N hN1 a ha1
      have h2 : m + 1 - nlo η N a ≤ m := by omega
      have h3 : ((m + 1 - nlo η N a : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2
      have h4 : (a : ℝ) * (m : ℝ) ≤ (N : ℝ) := by
        have h5 : a * m ≤ N := by omega
        exact_mod_cast h5
      have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
      rw [le_div_iff₀ ha0]
      nlinarith
    exact compare_PM ε k N hNe hN1 hA a ha h hh hhN hz hL18 (by simpa [zz, cutoff] using hN₄ N hNN₄) (hN₅ N hNN₅) _ _ _
      hc0 hcnt hP hM
  · have hf1 : (Finset.Icc (nlo η N a) m).filter (fun q => q.Prime ∧ ¬ q ∣ N ∧
        h ∣ N - a * q ∧ ∀ l ∈ PA ζ N a, ¬ l ∣ N - a * q) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro q hq hP
      obtain ⟨-, hlt, -⟩ := compare_range_facts η hη hη1 N a m q hN1 ha1 hm2 hq
      exact compare_not_dvd N a h q haN ((Nat.Prime.coprime_iff_not_dvd hP.1).mpr hP.2.1)
        hlt hcop hP.2.2.1
    have hf2 : (Finset.Icc (nlo η N a) m).filter (fun n => Nat.Coprime n N ∧
        h ∣ N - a * n ∧ ∀ l ∈ PA ζ N a, ¬ l ∣ N - a * n) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro q hq hP
      obtain ⟨-, hlt, -⟩ := compare_range_facts η hη hη1 N a m q hN1 ha1 hm2 hq
      exact compare_not_dvd N a h q haN hP.1 hlt hcop hP.2.1
    rw [hf1, hf2, Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_div, mul_zero,
      sub_zero, abs_zero]
    exact hB0

/-- The bounds of the statements in terms of the bound for the initial-segment sums. -/
theorem compare_target (N a h : ℕ) (hN1 : 1 ≤ N) (hL : 1 ≤ Real.log (N : ℝ))
    (h4 : 4 * Real.log (N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100)) :
    (N : ℝ) / ((a : ℝ) * (h : ℝ)) * (Real.log (N : ℝ) ^ 21)⁻¹ +
        4 * (N : ℝ) ^ ((51 : ℝ) / 100) ≤
      (N : ℝ) / ((a : ℝ) * (h : ℝ)) * Real.log (N : ℝ) ^ (-(20 : ℝ)) +
        (N : ℝ) ^ ((13 : ℝ) / 25) ∧
    Real.log (N : ℝ) * ((N : ℝ) / ((a : ℝ) * (h : ℝ)) * (Real.log (N : ℝ) ^ 21)⁻¹ +
        4 * (N : ℝ) ^ ((51 : ℝ) / 100)) ≤
      (N : ℝ) / ((a : ℝ) * (h : ℝ)) * Real.log (N : ℝ) ^ (-(20 : ℝ)) +
        (N : ℝ) ^ ((13 : ℝ) / 25) := by
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hra : 0 ≤ (N : ℝ) / ((a : ℝ) * (h : ℝ)) :=
    div_nonneg hNpos.le (mul_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg h))
  have hX51 : 0 ≤ (N : ℝ) ^ ((51 : ℝ) / 100) := Real.rpow_nonneg hNpos.le _
  have e20 : Real.log (N : ℝ) ^ (-(20 : ℝ)) = (Real.log (N : ℝ) ^ 20)⁻¹ := by
    rw [Real.rpow_neg hL0.le]
    congr 1
    exact_mod_cast Real.rpow_natCast (Real.log (N : ℝ)) 20
  have e52 : (N : ℝ) ^ ((13 : ℝ) / 25) =
      (N : ℝ) ^ ((51 : ℝ) / 100) * (N : ℝ) ^ ((1 : ℝ) / 100) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    norm_num
  rw [e20]
  exact compare_final (Real.log (N : ℝ)) ((N : ℝ) ^ ((51 : ℝ) / 100))
    ((N : ℝ) ^ ((1 : ℝ) / 100)) ((N : ℝ) ^ ((13 : ℝ) / 25))
    ((N : ℝ) / ((a : ℝ) * (h : ℝ))) hL hra hX51 h4 e52

theorem compare_S2 (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) (C : ℝ) (hC0 : 0 ≤ C) (hC : ProgressionEstimate C)
    (ε : ℝ) (hε : 0 < ε) (k : ℕ) (η : ℝ) (hη : 0 < η) (hη4 : η ≤ 1 / 4) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → AGood ζ ε N k → ∀ a ∈ Aset ε N k, ∀ h : ℕ,
      1 ≤ h → (h : ℝ) ≤ (N : ℝ) ^ ((23 : ℝ) / 50) → (∀ p ∈ h.primeFactors, zz ζ N < (p : ℝ)) →
      ‖S2 ζ η N a h (c1 N) - ((kappa ζ N / Real.log (N : ℝ) : ℝ) : ℂ) * S2 ζ η N a h (c2 N)‖ ≤
        (N : ℝ) / ((a : ℝ) * (h : ℝ)) * Real.log (N : ℝ) ^ (-(20 : ℝ)) +
          (N : ℝ) ^ ((13 : ℝ) / 25) := by
  obtain ⟨N₁, hN₁⟩ := compare_initial hζ₀ hζ₁ C hC0 hC ε hε k η hη hη4
  obtain ⟨N₂, hN₂⟩ := compare_ev_log_ge 1
  obtain ⟨N₃, hN₃⟩ := compare_ev_log_le_rpow ((1 : ℝ) / 100) (by norm_num) 4
  refine ⟨max 1 (max N₁ (max N₂ N₃)), fun N hN hNe hA a ha h hh hhN hz => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨hN1, hNN₁, hNN₂, hNN₃⟩ := hN
  have hL := hN₂ N hNN₂
  have hB0 := compare_B_nonneg N a h (by linarith)
  obtain ⟨hfin, -⟩ := compare_target N a h hN1 hL (hN₃ N hNN₃)
  rw [compare_S2_eq, Complex.norm_real, Real.norm_eq_abs]
  rcases Nat.lt_or_ge (nhi η N a) (nlo η N a) with hlt | hle
  · rw [Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty, abs_zero]
    exact le_trans hB0 hfin
  · exact le_trans (hN₁ N hNN₁ hNe hA a ha h hh hhN hz (nhi η N a) hle le_rfl) hfin

theorem compare_S1 (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) (C : ℝ) (hC0 : 0 ≤ C) (hC : ProgressionEstimate C)
    (ε : ℝ) (hε : 0 < ε) (k : ℕ) (η : ℝ) (hη : 0 < η) (hη4 : η ≤ 1 / 4) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → AGood ζ ε N k → ∀ a ∈ Aset ε N k, ∀ h : ℕ,
      1 ≤ h → (h : ℝ) ≤ (N : ℝ) ^ ((23 : ℝ) / 50) → (∀ p ∈ h.primeFactors, zz ζ N < (p : ℝ)) →
      ‖S1 ζ η N a h (c1 N) - ((kappa ζ N / Real.log (N : ℝ) : ℝ) : ℂ) * S1 ζ η N a h (c2 N)‖ ≤
        (N : ℝ) / ((a : ℝ) * (h : ℝ)) * Real.log (N : ℝ) ^ (-(20 : ℝ)) +
          (N : ℝ) ^ ((13 : ℝ) / 25) := by
  obtain ⟨N₁, hN₁⟩ := compare_initial hζ₀ hζ₁ C hC0 hC ε hε k η hη hη4
  obtain ⟨N₂, hN₂⟩ := compare_ev_log_ge 1
  obtain ⟨N₃, hN₃⟩ := compare_ev_log_le_rpow ((1 : ℝ) / 100) (by norm_num) 4
  refine ⟨max 1 (max N₁ (max N₂ N₃)), fun N hN hNe hA a ha h hh hhN hz => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨hN1, hNN₁, hNN₂, hNN₃⟩ := hN
  have hL := hN₂ N hNN₂
  have hB0 := compare_B_nonneg N a h (by linarith)
  obtain ⟨-, hfin⟩ := compare_target N a h hN1 hL (hN₃ N hNN₃)
  rw [compare_S1_eq, Complex.norm_real, Real.norm_eq_abs]
  have hab : |∑ n ∈ Finset.Icc (nlo η N a) (nhi η N a),
      Real.log (((N - a * n) / h : ℕ) : ℝ) * compare_dl ζ N a h n| ≤
      Real.log (((N - a * nlo η N a) / h : ℕ) : ℝ) *
        ((N : ℝ) / ((a : ℝ) * (h : ℝ)) * (Real.log (N : ℝ) ^ 21)⁻¹ +
          4 * (N : ℝ) ^ ((51 : ℝ) / 100)) :=
    compare_abel (fun n => compare_dl ζ N a h n)
      (fun n => Real.log (((N - a * n) / h : ℕ) : ℝ)) _ (nlo η N a) (nhi η N a)
      (fun n => Real.log_natCast_nonneg _)
      (fun n => compare_log_mono _ _ (Nat.div_le_div_right
        (Nat.sub_le_sub_left (Nat.mul_le_mul_left a (Nat.le_succ n)) N))) hB0
      (fun m hm1 hm2 => hN₁ N hNN₁ hNe hA a ha h hh hhN hz m hm1 hm2)
  have hw : Real.log (((N - a * nlo η N a) / h : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
    compare_log_mono _ _ (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _))
  exact le_trans hab (le_trans (mul_le_mul_of_nonneg_right hw hB0) hfin)

end KcSieveInterior
