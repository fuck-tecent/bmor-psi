import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalSelbergAP
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalTypeIIBoxCore
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHybridFourier

/-!
Smooth 10-Power Medium Major-Arc Bounds (`majorArcFreqsSmooth10 k Q_maj \ majorArcFreqsSmooth10 k Q₀`)
for Bilinear Type II Sums on `z₁`-Rough Dyadic Boxes.

Proves:
1. `F10_prefix_suffix_le` and `sum_F10_smoothArc_shell_le`: `k`-free leading-trailing `F10` sum bound
   `∑_{b < q, |h| ≤ H} F10 a₀ k (b/q + h/10^k) ≤ 60000 * (log₂ q + 2) * (log₂ H + 2) * (q * H)^(27/77)`.
2. `smooth_major_single_freq_le`: Selberg-weighted Cauchy-Schwarz + Abel summation bound
   `‖S(b/q + h/10^k)‖ ≤ 10^6 * √(log₂(2 * max 1 |h|) + 3) * 10^k / (k^2 * √(q * max 1 |h|))`
   for ANY `z₁`-rough dyadic box with arbitrary upper-bound cutoff `U : ℕ → ℕ`.
3. `typeII_dyadic_smooth_major_tail_le`: for any `ε > 0`, `∃ Q₀ K₀` such that for all `k ≥ K₀`,
   the smooth major-arc tail sum over `majorArcFreqsSmooth10 k Q_maj \ majorArcFreqsSmooth10 k Q₀`
   is `≤ ε * 10^k / k^2`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators

section SmoothF10PrefixSuffix

/-- Prefix-suffix factorization bound for `F10`: if `m₁ + m₂ ≤ k`, then
`F10 a₀ k θ ≤ F10 a₀ m₁ θ * F10 a₀ m₂ (10^(k - m₂) * θ)`. -/
lemma F10_prefix_suffix_le {a₀ k m₁ m₂ : ℕ} (ha₀ : a₀ < 10) (hm : m₁ + m₂ ≤ k) (θ : ℝ) :
    F10 a₀ k θ ≤ F10 a₀ m₁ θ * F10 a₀ m₂ ((10 : ℝ) ^ (k - m₂) * θ) := by
  have hk1 : k = (k - m₂) + m₂ := by omega
  have hk2 : k - m₂ = m₁ + (k - m₂ - m₁) := by omega
  conv_lhs => rw [hk1, F10_add]
  have h1 : F10 a₀ (k - m₂) θ ≤ F10 a₀ m₁ θ := by
    conv_lhs => rw [hk2, F10_add]
    have hle := F10_le_one ha₀ (k - m₂ - m₁) ((10 : ℝ) ^ m₁ * θ)
    have hnn := F10_nonneg a₀ m₁ θ
    nlinarith only [hle, hnn]
  exact mul_le_mul_of_nonneg_right h1 (F10_nonneg a₀ m₂ _)

/-- Any 10-smooth positive integer `q ≤ 2^r` divides `10^r`. -/
lemma smooth10_dvd_pow10 {q r : ℕ} (hq : 1 ≤ q) (hsm : coprime10Part q = 1) (hqr : q ≤ 2 ^ r) :
    q ∣ 10 ^ r := by
  have hq_eq : q = smooth10Part q := by
    have := smooth10Part_mul_coprime10Part hq
    rw [hsm, mul_one] at this; exact this.symm
  rw [hq_eq]
  unfold smooth10Part
  set u := q.factorization 2
  set v := q.factorization 5
  have hq_uv : q = 2 ^ u * 5 ^ v := by simpa [smooth10Part, u, v] using hq_eq
  have h2u_le : 2 ^ u ≤ q := by
    rw [hq_uv]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have h5v_le : 5 ^ v ≤ q := by
    rw [hq_uv]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hu : u ≤ r := by
    by_contra hlt; push Not at hlt
    have : 2 ^ r < 2 ^ u := Nat.pow_lt_pow_right (by norm_num) hlt
    omega
  have hv : v ≤ r := by
    by_contra hlt; push Not at hlt
    have h1 : 2 ^ r < 2 ^ v := Nat.pow_lt_pow_right (by norm_num) hlt
    have h2 : 2 ^ v ≤ 5 ^ v := Nat.pow_le_pow_left (by norm_num) v
    omega
  rw [show (10 : ℕ) ^ r = 2 ^ r * 5 ^ r by rw [← mul_pow]; norm_num]
  exact mul_dvd_mul (Nat.pow_dvd_pow 2 hu) (Nat.pow_dvd_pow 5 hv)

/-- `k`-free leading-trailing `F10` sum bound on a smooth arc shell `(q, H)`:
`∑ b ∈ range q, ∑ h ∈ Icc (-H) H, F10 a₀ k (b/q + h/10^k) ≤ 60000 * (log₂ q + 2) * (log₂ H + 2) * (q * H)^(27/77)`. -/
theorem sum_F10_smoothArc_shell_le {a₀ k q H : ℕ} (ha₀ : a₀ < 10)
    (hq : 1 ≤ q) (hsm : coprime10Part q = 1) (hH : 1 ≤ H)
    (hk_m : Nat.log 10 (4 * q) + 1 + (Nat.log 10 (4 * H) + 1) ≤ k)
    (hk_q : q ≤ 2 ^ (k - (Nat.log 10 (4 * H) + 1))) :
    ∑ b ∈ Finset.range q, ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        F10 a₀ k ((b : ℝ) / (q : ℝ) + (h : ℝ) / ((10 ^ k : ℕ) : ℝ)) ≤
      60000 * ((Nat.log 2 q + 2 : ℕ) : ℝ) * ((Nat.log 2 H + 2 : ℕ) : ℝ) *
        ((q * H : ℕ) : ℝ) ^ ((27 : ℝ) / 77) := by
  set m₁ : ℕ := Nat.log 10 (4 * q) + 1
  set m₂ : ℕ := Nat.log 10 (4 * H) + 1
  have hm₁_ge : 1 ≤ m₁ := by dsimp [m₁]; omega
  have hm₂_ge : 1 ≤ m₂ := by dsimp [m₂]; omega
  have hq_dvd : q ∣ 10 ^ (k - m₂) := smooth10_dvd_pow10 hq hsm hk_q
  -- Factor each term via leading m₁ and trailing m₂; on trailing m₂, b/q disappears modulo 1!
  have hpt : ∀ b ∈ Finset.range q, ∀ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
      F10 a₀ k ((b : ℝ) / (q : ℝ) + (h : ℝ) / ((10 ^ k : ℕ) : ℝ)) ≤
        F10 a₀ m₁ ((b : ℝ) / (q : ℝ) + (h : ℝ) / ((10 ^ k : ℕ) : ℝ)) *
        F10 a₀ m₂ ((h : ℝ) / ((10 ^ m₂ : ℕ) : ℝ)) := by
    intro b _ h _
    have hps := F10_prefix_suffix_le ha₀ hk_m ((b : ℝ) / (q : ℝ) + (h : ℝ) / ((10 ^ k : ℕ) : ℝ))
    rcases hq_dvd with ⟨t, ht⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have h10k_eq : ((10 ^ k : ℕ) : ℝ) = (10 : ℝ) ^ (k - m₂) * ((10 ^ m₂ : ℕ) : ℝ) := by
      have : 10 ^ k = 10 ^ (k - m₂) * 10 ^ m₂ := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [this]; push_cast; rfl
    have harg : (10 : ℝ) ^ (k - m₂) * ((b : ℝ) / (q : ℝ) + (h : ℝ) / ((10 ^ k : ℕ) : ℝ)) =
        (h : ℝ) / ((10 ^ m₂ : ℕ) : ℝ) + (((b * t : ℕ) : ℤ) : ℝ) := by
      have htR : (10 : ℝ) ^ (k - m₂) = (q : ℝ) * (t : ℝ) := by
        have := congrArg (fun n : ℕ => (n : ℝ)) ht
        push_cast at this; exact this
      have hterm1 : (10 : ℝ) ^ (k - m₂) * ((b : ℝ) / (q : ℝ)) = (((b * t : ℕ) : ℤ) : ℝ) := by
        rw [htR, Int.cast_natCast, Nat.cast_mul]
        calc ((q : ℝ) * (t : ℝ)) * ((b : ℝ) / (q : ℝ)) = (b : ℝ) * (t : ℝ) * ((q : ℝ) / (q : ℝ)) := by ring
          _ = (b : ℝ) * (t : ℝ) := by rw [div_self hq_pos.ne', mul_one]
      have hterm2 : (10 : ℝ) ^ (k - m₂) * ((h : ℝ) / ((10 ^ k : ℕ) : ℝ)) = (h : ℝ) / ((10 ^ m₂ : ℕ) : ℝ) := by
        rw [h10k_eq, mul_div_assoc', mul_div_mul_left _ _ (by positivity)]
      rw [mul_add, hterm1, hterm2, add_comm]
    rw [harg, F10_periodic] at hps
    exact hps
  -- Step 1: Uniform bound on the b-sum for any fixed h
  have hb_sum : ∀ h : ℤ,
      ∑ b ∈ Finset.range q, F10 a₀ m₁ ((b : ℝ) / (q : ℝ) + (h : ℝ) / ((10 ^ k : ℕ) : ℝ)) ≤
        128 * (4 + 3 * (m₁ : ℝ)) * (q : ℝ) ^ ((27 : ℝ) / 77) := by
    intro h
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hsep : ∀ b₁ ∈ Finset.range q, ∀ b₂ ∈ Finset.range q, b₁ ≠ b₂ →
        1 / (q : ℝ) ≤ distInt (((b₁ : ℝ) / (q : ℝ) + (h : ℝ) / ((10 ^ k : ℕ) : ℝ)) -
          ((b₂ : ℝ) / (q : ℝ) + (h : ℝ) / ((10 ^ k : ℕ) : ℝ))) := by
      intro b₁ hb₁ b₂ hb₂ hne
      have hb₁_lt : b₁ < q := Finset.mem_range.mp hb₁
      have hb₂_lt : b₂ < q := Finset.mem_range.mp hb₂
      have hsub : ((b₁ : ℝ) / (q : ℝ) + (h : ℝ) / ((10 ^ k : ℕ) : ℝ)) -
          ((b₂ : ℝ) / (q : ℝ) + (h : ℝ) / ((10 ^ k : ℕ) : ℝ)) = (((b₁ : ℤ) - (b₂ : ℤ) : ℤ) : ℝ) / (q : ℝ) := by
        push_cast; ring
      rw [hsub]
      set d : ℤ := (b₁ : ℤ) - (b₂ : ℤ)
      have hd_ne : d ≠ 0 := by omega
      have hd_abs : |d| < (q : ℤ) := by rw [abs_lt]; constructor <;> omega
      have h1 : ∀ z : ℤ, 1 ≤ |(d : ℝ) - (z : ℝ) * (q : ℝ)| := by
        intro z
        have hne_z : d - z * (q : ℤ) ≠ 0 := by
          intro hz
          have hdvd : (q : ℤ) ∣ d := ⟨z, by linarith⟩
          have hdvd_abs : (q : ℤ) ∣ |d| := by
            rcases abs_choice d with h | h <;> rw [h]
            · exact hdvd
            · exact dvd_neg.mpr hdvd
          have habs : (q : ℤ) ≤ |d| := Int.le_of_dvd (abs_pos.mpr hd_ne) hdvd_abs
          omega
        have : (1 : ℤ) ≤ |d - z * (q : ℤ)| := Int.one_le_abs hne_z
        exact_mod_cast this
      unfold distInt
      have h2 := h1 (round ((d : ℝ) / (q : ℝ)))
      have hrew : (d : ℝ) / (q : ℝ) - (round ((d : ℝ) / (q : ℝ)) : ℝ) =
          ((d : ℝ) - (round ((d : ℝ) / (q : ℝ)) : ℝ) * (q : ℝ)) / (q : ℝ) := by
        field_simp [hq_pos.ne']
      rw [hrew, abs_div, abs_of_pos hq_pos]
      exact div_le_div_of_nonneg_right h2 hq_pos.le
    have hws := sum_F10_well_spaced_any_sep ha₀ hm₁_ge (δ := 1 / (q : ℝ)) (by positivity)
      (by rw [div_le_one hq_pos]; exact_mod_cast hq)
      (Finset.range q) (fun b => (b : ℝ) / (q : ℝ) + (h : ℝ) / ((10 ^ k : ℕ) : ℝ)) hsep
    refine hws.trans ?_
    rw [one_div_one_div]
    have hq_le_10m1 : (q : ℝ) ≤ ((10 ^ m₁ : ℕ) : ℝ) := by
      have : 4 * q < 10 ^ m₁ := Nat.lt_pow_succ_log_self (by norm_num) (4 * q)
      have : q ≤ 10 ^ m₁ := by omega
      exact_mod_cast this
    have hterm2 : (q : ℝ) / ((10 ^ m₁ : ℕ) : ℝ) ^ ((50 : ℝ) / 77) ≤ (q : ℝ) ^ ((27 : ℝ) / 77) := by
      calc (q : ℝ) / ((10 ^ m₁ : ℕ) : ℝ) ^ ((50 : ℝ) / 77)
          ≤ (q : ℝ) / (q : ℝ) ^ ((50 : ℝ) / 77) :=
            div_le_div_of_nonneg_left hq_pos.le (by positivity) (Real.rpow_le_rpow hq_pos.le hq_le_10m1 (by norm_num))
        _ = (q : ℝ) ^ ((27 : ℝ) / 77) := by
            calc (q : ℝ) / (q : ℝ) ^ ((50 : ℝ) / 77)
                = (q : ℝ) ^ (1 : ℝ) / (q : ℝ) ^ ((50 : ℝ) / 77) := by rw [Real.rpow_one]
              _ = (q : ℝ) ^ ((1 : ℝ) - (50 : ℝ) / 77) := (Real.rpow_sub hq_pos _ _).symm
              _ = (q : ℝ) ^ ((27 : ℝ) / 77) := by congr 1; norm_num
    nlinarith only [hterm2, show 0 ≤ 4 + 3 * (m₁ : ℝ) by positivity]
  -- Step 2: Bound the h-sum at level m₂ via sum_F10_well_spaced_sharp
  have hh_sum :
      ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), F10 a₀ m₂ ((h : ℝ) / ((10 ^ m₂ : ℕ) : ℝ)) ≤
        8 * (4 + 3 * (m₂ : ℝ)) * (H : ℝ) ^ ((27 : ℝ) / 77) := by
    have h10m2_pos : (0 : ℝ) < (10 : ℝ) ^ m₂ := by positivity
    have h4H_lt : 4 * H < 10 ^ m₂ := Nat.lt_pow_succ_log_self (by norm_num) (4 * H)
    have hsep : ∀ h₁ ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), ∀ h₂ ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        h₁ ≠ h₂ → 1 / (10 : ℝ) ^ m₂ ≤ distInt ((h₁ : ℝ) / ((10 ^ m₂ : ℕ) : ℝ) - (h₂ : ℝ) / ((10 ^ m₂ : ℕ) : ℝ)) := by
      intro h₁ hh₁ h₂ hh₂ hne
      rcases Finset.mem_Icc.mp hh₁ with ⟨h1lo, h1hi⟩
      rcases Finset.mem_Icc.mp hh₂ with ⟨h2lo, h2hi⟩
      set d : ℤ := h₁ - h₂
      have hd_ne : d ≠ 0 := by omega
      have hd_abs : |d| < (10 ^ m₂ : ℤ) := by
        have h4H_Z : 4 * (H : ℤ) < (10 ^ m₂ : ℤ) := by exact_mod_cast h4H_lt
        rw [abs_lt]; constructor <;> omega
      have hsub : (h₁ : ℝ) / ((10 ^ m₂ : ℕ) : ℝ) - (h₂ : ℝ) / ((10 ^ m₂ : ℕ) : ℝ) =
          (d : ℝ) / (10 : ℝ) ^ m₂ := by dsimp [d]; push_cast; ring
      rw [hsub]
      unfold distInt
      have h1 : 1 ≤ |(d : ℝ) - (round ((d : ℝ) / (10 : ℝ) ^ m₂) : ℝ) * (10 : ℝ) ^ m₂| := by
        have hne_z : d - round ((d : ℝ) / (10 : ℝ) ^ m₂) * ((10 ^ m₂ : ℕ) : ℤ) ≠ 0 := by
          intro hz
          have hdvd : ((10 ^ m₂ : ℕ) : ℤ) ∣ d := ⟨round ((d : ℝ) / (10 : ℝ) ^ m₂), by linarith⟩
          have hdvd_abs : ((10 ^ m₂ : ℕ) : ℤ) ∣ |d| := by
            rcases abs_choice d with h | h <;> rw [h]
            · exact hdvd
            · exact dvd_neg.mpr hdvd
          have habs : ((10 ^ m₂ : ℕ) : ℤ) ≤ |d| := Int.le_of_dvd (abs_pos.mpr hd_ne) hdvd_abs
          push_cast at habs; omega
        have : (1 : ℤ) ≤ |d - round ((d : ℝ) / (10 : ℝ) ^ m₂) * ((10 ^ m₂ : ℕ) : ℤ)| := Int.one_le_abs hne_z
        have hR : (1 : ℝ) ≤ |(d : ℝ) - (round ((d : ℝ) / (10 : ℝ) ^ m₂) : ℝ) * ((10 ^ m₂ : ℕ) : ℝ)| := by
          exact_mod_cast this
        simpa [Nat.cast_pow, Nat.cast_ofNat] using hR
      have hrew : (d : ℝ) / (10 : ℝ) ^ m₂ - (round ((d : ℝ) / (10 : ℝ) ^ m₂) : ℝ) =
          ((d : ℝ) - (round ((d : ℝ) / (10 : ℝ) ^ m₂) : ℝ) * (10 : ℝ) ^ m₂) / (10 : ℝ) ^ m₂ := by
        field_simp [h10m2_pos.ne']
      rw [hrew, abs_div, abs_of_pos h10m2_pos]
      exact div_le_div_of_nonneg_right h1 h10m2_pos.le
    have hws := sum_F10_well_spaced_sharp ha₀ m₂ (Finset.Icc (-(H : ℤ)) (H : ℤ))
      (fun h => (h : ℝ) / ((10 ^ m₂ : ℕ) : ℝ)) hsep
    refine hws.trans ?_
    have h10m2_le : ((10 ^ m₂ : ℕ) : ℝ) ≤ 40 * (H : ℝ) := by
      have hnat : 10 ^ m₂ ≤ 40 * H := by
        dsimp [m₂]; rw [pow_succ]
        have := Nat.pow_log_le_self 10 (show 4 * H ≠ 0 by omega)
        omega
      exact_mod_cast hnat
    have hrpow : ((10 ^ m₂ : ℕ) : ℝ) ^ ((27 : ℝ) / 77) ≤ 4 * (H : ℝ) ^ ((27 : ℝ) / 77) := by
      calc ((10 ^ m₂ : ℕ) : ℝ) ^ ((27 : ℝ) / 77)
          ≤ (40 * (H : ℝ)) ^ ((27 : ℝ) / 77) := Real.rpow_le_rpow (by positivity) h10m2_le (by norm_num)
        _ = (40 : ℝ) ^ ((27 : ℝ) / 77) * (H : ℝ) ^ ((27 : ℝ) / 77) := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 4 * (H : ℝ) ^ ((27 : ℝ) / 77) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have h40 : (40 : ℝ) ^ ((27 : ℝ) / 77) ≤ 4 := by
              have hpow : (40 : ℝ) ^ (27 : ℕ) ≤ (4 : ℝ) ^ (77 : ℕ) := by norm_num
              have hr := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 77)
              rw [← Real.rpow_natCast (40 : ℝ) 27, ← Real.rpow_natCast (4 : ℝ) 77,
                ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at hr
              norm_num at hr
              exact hr
            exact h40
    nlinarith only [hrpow, show 0 ≤ 4 + 3 * (m₂ : ℝ) by positivity]
  -- Combine Step 1 and Step 2
  have hlog_le : ∀ n : ℕ, 1 ≤ n → Nat.log 10 (4 * n) + 1 ≤ Nat.log 2 n + 3 := by
    intro n hn
    have h1 : 4 * n < 10 ^ (Nat.log 2 n + 3) := by
      have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      have h3 : 4 * n < 2 ^ (Nat.log 2 n + 3) := by
        rw [show Nat.log 2 n + 3 = (Nat.log 2 n + 1) + 2 by omega, pow_add]; omega
      have h4 : 2 ^ (Nat.log 2 n + 3) ≤ 10 ^ (Nat.log 2 n + 3) := Nat.pow_le_pow_left (by norm_num) _
      omega
    have hlog := Nat.log_lt_of_lt_pow (by omega) h1
    omega
  have hm₁_bd : 4 + 3 * (m₁ : ℝ) ≤ 7 * ((Nat.log 2 q + 2 : ℕ) : ℝ) := by
    have hnat : m₁ ≤ Nat.log 2 q + 3 := hlog_le q hq
    have hR : (m₁ : ℝ) ≤ ((Nat.log 2 q + 3 : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR ⊢; linarith
  have hm₂_bd : 4 + 3 * (m₂ : ℝ) ≤ 7 * ((Nat.log 2 H + 2 : ℕ) : ℝ) := by
    have hnat : m₂ ≤ Nat.log 2 H + 3 := hlog_le H hH
    have hR : (m₂ : ℝ) ≤ ((Nat.log 2 H + 3 : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR ⊢; linarith
  calc ∑ b ∈ Finset.range q, ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          F10 a₀ k ((b : ℝ) / (q : ℝ) + (h : ℝ) / ((10 ^ k : ℕ) : ℝ))
      ≤ ∑ b ∈ Finset.range q, ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          F10 a₀ m₁ ((b : ℝ) / (q : ℝ) + (h : ℝ) / ((10 ^ k : ℕ) : ℝ)) *
          F10 a₀ m₂ ((h : ℝ) / ((10 ^ m₂ : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun h hh => hpt b hb h hh
    _ = ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          (∑ b ∈ Finset.range q, F10 a₀ m₁ ((b : ℝ) / (q : ℝ) + (h : ℝ) / ((10 ^ k : ℕ) : ℝ))) *
          F10 a₀ m₂ ((h : ℝ) / ((10 ^ m₂ : ℕ) : ℝ)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          (128 * (4 + 3 * (m₁ : ℝ)) * (q : ℝ) ^ ((27 : ℝ) / 77)) *
          F10 a₀ m₂ ((h : ℝ) / ((10 ^ m₂ : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_right (hb_sum h) (F10_nonneg a₀ m₂ _)
    _ = (128 * (4 + 3 * (m₁ : ℝ)) * (q : ℝ) ^ ((27 : ℝ) / 77)) *
          ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), F10 a₀ m₂ ((h : ℝ) / ((10 ^ m₂ : ℕ) : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (128 * (4 + 3 * (m₁ : ℝ)) * (q : ℝ) ^ ((27 : ℝ) / 77)) *
          (8 * (4 + 3 * (m₂ : ℝ)) * (H : ℝ) ^ ((27 : ℝ) / 77)) :=
        mul_le_mul_of_nonneg_left hh_sum (by positivity)
    _ ≤ (128 * (7 * ((Nat.log 2 q + 2 : ℕ) : ℝ)) * (q : ℝ) ^ ((27 : ℝ) / 77)) *
          (8 * (7 * ((Nat.log 2 H + 2 : ℕ) : ℝ)) * (H : ℝ) ^ ((27 : ℝ) / 77)) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm₁_bd (by norm_num)) (by positivity))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm₂_bd (by norm_num)) (by positivity))
          (by positivity) (by positivity)
    _ = 50176 * ((Nat.log 2 q + 2 : ℕ) : ℝ) * ((Nat.log 2 H + 2 : ℕ) : ℝ) *
          ((q : ℝ) ^ ((27 : ℝ) / 77) * (H : ℝ) ^ ((27 : ℝ) / 77)) := by ring
    _ ≤ 60000 * ((Nat.log 2 q + 2 : ℕ) : ℝ) * ((Nat.log 2 H + 2 : ℕ) : ℝ) *
          ((q * H : ℕ) : ℝ) ^ ((27 : ℝ) / 77) := by
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg q) (Nat.cast_nonneg H)]
        have hnn : 0 ≤ ((Nat.log 2 q + 2 : ℕ) : ℝ) * ((Nat.log 2 H + 2 : ℕ) : ℝ) *
            ((q : ℝ) ^ ((27 : ℝ) / 77) * (H : ℝ) ^ ((27 : ℝ) / 77)) := by positivity
        nlinarith only [hnn]

end SmoothF10PrefixSuffix

section SmoothMajorSingleFreq

/-- Helper: harmonic-style bound `∑_{r=1}^{q-1} 1 / distInt (c * r / q) ≤ 4 * q * (Nat.log 2 q + 2)`
for `1 ≤ q` and `Nat.Coprime c q`. -/
lemma sum_inv_distInt_coprime_le {q c : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime c q) :
    ∑ r ∈ Finset.Ico 1 q, (1 : ℝ) / distInt (((c * r : ℕ) : ℝ) / (q : ℝ)) ≤
      4 * (q : ℝ) * ((Nat.log 2 q + 2 : ℕ) : ℝ) := by
  by_cases hq1 : q = 1
  · subst hq1; simp
  have hq2 : 2 ≤ q := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  -- Bijection r ↦ (c * r) % q on Ico 1 q
  have hbij : ∑ r ∈ Finset.Ico 1 q, (1 : ℝ) / distInt (((c * r : ℕ) : ℝ) / (q : ℝ)) =
      ∑ s ∈ Finset.Ico 1 q, (1 : ℝ) / distInt ((s : ℝ) / (q : ℝ)) := by
    refine Finset.sum_bij (fun r _ => (c * r) % q) ?_ ?_ ?_ ?_
    · intro r hr
      rcases Finset.mem_Ico.mp hr with ⟨hr1, hrq⟩
      refine Finset.mem_Ico.mpr ⟨?_, Nat.mod_lt _ (by omega)⟩
      by_contra h0
      have hmod0 : (c * r) % q = 0 := by omega
      have hdvd : q ∣ c * r := Nat.dvd_of_mod_eq_zero hmod0
      have hdvd_r : q ∣ r := hcop.symm.dvd_of_dvd_mul_left hdvd
      have : q ≤ r := Nat.le_of_dvd (by omega) hdvd_r
      omega
    · intro r₁ hr₁ r₂ hr₂ heq
      rcases Finset.mem_Ico.mp hr₁ with ⟨_, hr1q⟩
      rcases Finset.mem_Ico.mp hr₂ with ⟨_, hr2q⟩
      have hmod : c * r₁ ≡ c * r₂ [MOD q] := heq
      have hrc := Nat.ModEq.cancel_left_of_coprime hcop.symm hmod
      change r₁ % q = r₂ % q at hrc
      rwa [Nat.mod_eq_of_lt hr1q, Nat.mod_eq_of_lt hr2q] at hrc
    · intro s hs
      rcases Finset.mem_Ico.mp hs with ⟨hs1, hsq⟩
      -- Inverse of c mod q via gcdA
      let inv : ℕ := Int.toNat ((Nat.gcdA c q % (q : ℤ) + (q : ℤ)) % (q : ℤ))
      have hinv_c : (c * inv) % q = 1 := by
        have hbez : (c : ℤ) * Nat.gcdA c q + (q : ℤ) * Nat.gcdB c q = (Nat.gcd c q : ℤ) :=
          (Nat.gcd_eq_gcd_ab c q).symm
        rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
        have hnn : 0 ≤ (Nat.gcdA c q % (q : ℤ) + (q : ℤ)) % (q : ℤ) :=
          Int.emod_nonneg _ (by exact_mod_cast (by omega : q ≠ 0))
        have hinvZ : (inv : ℤ) = (Nat.gcdA c q % (q : ℤ) + (q : ℤ)) % (q : ℤ) :=
          Int.toNat_of_nonneg hnn
        have hmodZ : ((c * inv : ℕ) : ℤ) % (q : ℤ) = 1 % (q : ℤ) := by
          push_cast; rw [hinvZ]
          have h1 : ((c : ℤ) * ((Nat.gcdA c q % (q : ℤ) + (q : ℤ)) % (q : ℤ))) % (q : ℤ) =
              ((c : ℤ) * Nat.gcdA c q) % (q : ℤ) := by
            rw [Int.mul_emod, Int.emod_emod, Int.add_emod_right, Int.emod_emod, ← Int.mul_emod]
          rw [h1]
          have h2 : (c : ℤ) * Nat.gcdA c q = 1 + (q : ℤ) * (-Nat.gcdB c q) := by linarith
          rw [h2, Int.add_mul_emod_self_left]
        have h1lt : (1 : ℤ) % (q : ℤ) = 1 := Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hq2)
        rw [h1lt] at hmodZ
        exact_mod_cast hmodZ
      let r := (inv * s) % q
      have hr_lt : r < q := Nat.mod_lt _ (by omega)
      have hcr : (c * r) % q = s := by
        dsimp [r]
        calc (c * ((inv * s) % q)) % q = (c * (inv * s)) % q := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = ((c * inv) * s) % q := by rw [mul_assoc]
          _ = ((c * inv) % q * (s % q)) % q := Nat.mul_mod _ _ _
          _ = s % q := by rw [hinv_c, one_mul, Nat.mod_mod]
          _ = s := Nat.mod_eq_of_lt hsq
      have hr1 : 1 ≤ r := by
        by_contra h0; have : r = 0 := by omega
        rw [this, mul_zero, Nat.zero_mod] at hcr; omega
      exact ⟨r, Finset.mem_Ico.mpr ⟨hr1, hr_lt⟩, hcr⟩
    · intro r _
      congr 1
      have hdiv : ((c * r : ℕ) : ℝ) / (q : ℝ) = (((c * r) % q : ℕ) : ℝ) / (q : ℝ) + (((c * r) / q : ℕ) : ℤ) := by
        have h := Nat.div_add_mod (c * r) q
        have hR : ((q * ((c * r) / q) + (c * r) % q : ℕ) : ℝ) = ((c * r : ℕ) : ℝ) := by exact_mod_cast h
        rw [Nat.cast_add, Nat.cast_mul] at hR
        rw [Int.cast_natCast]; field_simp [hqpos.ne']; linarith
      rw [hdiv, distInt_add_int]
  rw [hbij]
  -- For s ∈ Ico 1 q, distInt (s / q) ≥ min s (q - s) / q
  have hpt : ∀ s ∈ Finset.Ico 1 q, (1 : ℝ) / distInt ((s : ℝ) / (q : ℝ)) ≤
      (q : ℝ) / (s : ℝ) + (q : ℝ) / ((q - s : ℕ) : ℝ) := by
    intro s hs
    rcases Finset.mem_Ico.mp hs with ⟨hs1, hsq⟩
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hqs_pos : (0 : ℝ) < ((q - s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - s)
    have hdist_lo : min ((s : ℝ) / (q : ℝ)) (((q - s : ℕ) : ℝ) / (q : ℝ)) ≤ distInt ((s : ℝ) / (q : ℝ)) := by
      unfold distInt
      set z : ℤ := round ((s : ℝ) / (q : ℝ))
      by_cases hz0 : z ≤ 0
      · have hzR : (z : ℝ) ≤ 0 := by exact_mod_cast hz0
        have : (s : ℝ) / (q : ℝ) ≤ |(s : ℝ) / (q : ℝ) - (z : ℝ)| := by
          have hnn : 0 ≤ (s : ℝ) / (q : ℝ) - (z : ℝ) := by linarith [div_pos hs_pos hqpos]
          rw [abs_of_nonneg hnn]; linarith
        exact (min_le_left _ _).trans this
      · have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ z by omega)
        have hqs_eq : ((q - s : ℕ) : ℝ) / (q : ℝ) = 1 - (s : ℝ) / (q : ℝ) := by
          rw [Nat.cast_sub hsq.le]; field_simp [hqpos.ne']
        have : 1 - (s : ℝ) / (q : ℝ) ≤ |(s : ℝ) / (q : ℝ) - (z : ℝ)| := by
          rw [abs_sub_comm, abs_of_nonneg (by
            have hle1 : (s : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hqpos).mpr (by exact_mod_cast hsq.le)
            linarith)]
          linarith
        exact (min_le_right _ _).trans (by rwa [hqs_eq])
    rcases le_total ((s : ℝ) / (q : ℝ)) (((q - s : ℕ) : ℝ) / (q : ℝ)) with hmin | hmin
    · rw [min_eq_left hmin] at hdist_lo
      have h1 : 1 / distInt ((s : ℝ) / (q : ℝ)) ≤ 1 / ((s : ℝ) / (q : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) hdist_lo
      rw [one_div_div] at h1
      linarith [show (0 : ℝ) ≤ (q : ℝ) / ((q - s : ℕ) : ℝ) by positivity]
    · rw [min_eq_right hmin] at hdist_lo
      have h1 : 1 / distInt ((s : ℝ) / (q : ℝ)) ≤ 1 / (((q - s : ℕ) : ℝ) / (q : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) hdist_lo
      rw [one_div_div] at h1
      linarith [show (0 : ℝ) ≤ (q : ℝ) / (s : ℝ) by positivity]
  have hharm : ∑ s ∈ Finset.Ico 1 q, (1 : ℝ) / (s : ℝ) ≤ 2 * ((Nat.log 2 q + 2 : ℕ) : ℝ) := by
    have hcov : Finset.Ico 1 q ⊆ (Finset.range (Nat.log 2 q + 1)).biUnion (fun j => Finset.Ico ((2 : ℕ) ^ j) ((2 : ℕ) ^ (j + 1))) := by
      intro s hs
      rcases Finset.mem_Ico.mp hs with ⟨hs1, hsq⟩
      refine Finset.mem_biUnion.mpr ⟨Nat.log 2 s, Finset.mem_range.mpr ?_,
        Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) s⟩⟩
      have : Nat.log 2 s ≤ Nat.log 2 q := Nat.log_mono_right hsq.le
      omega
    calc ∑ s ∈ Finset.Ico 1 q, (1 : ℝ) / (s : ℝ)
        ≤ ∑ s ∈ (Finset.range (Nat.log 2 q + 1)).biUnion (fun j => Finset.Ico ((2 : ℕ) ^ j) ((2 : ℕ) ^ (j + 1))), (1 : ℝ) / (s : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity
      _ ≤ ∑ j ∈ Finset.range (Nat.log 2 q + 1), ∑ s ∈ Finset.Ico ((2 : ℕ) ^ j) ((2 : ℕ) ^ (j + 1)), (1 : ℝ) / (s : ℝ) :=
          sum_biUnion_le_sum_sum _ _ _ fun _ => by positivity
      _ ≤ ∑ _j ∈ Finset.range (Nat.log 2 q + 1), (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          calc ∑ s ∈ Finset.Ico ((2 : ℕ) ^ j) ((2 : ℕ) ^ (j + 1)), (1 : ℝ) / (s : ℝ)
              ≤ ∑ _s ∈ Finset.Ico ((2 : ℕ) ^ j) ((2 : ℕ) ^ (j + 1)), (1 : ℝ) / ((2 ^ j : ℕ) : ℝ) :=
                Finset.sum_le_sum fun s hs => one_div_le_one_div_of_le (by positivity)
                  (by exact_mod_cast (Finset.mem_Ico.mp hs).1)
            _ = ((Finset.Ico ((2 : ℕ) ^ j) ((2 : ℕ) ^ (j + 1))).card : ℝ) / ((2 ^ j : ℕ) : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
            _ = 1 := by
                have hc : (Finset.Ico ((2 : ℕ) ^ j) ((2 : ℕ) ^ (j + 1))).card = 2 ^ j := by
                  rw [Nat.card_Ico, pow_succ]; omega
                rw [hc, div_self (by positivity)]
      _ = ((Nat.log 2 q + 1 : ℕ) : ℝ) := by simp
      _ ≤ 2 * ((Nat.log 2 q + 2 : ℕ) : ℝ) := by push_cast; linarith
  have hrev : ∑ s ∈ Finset.Ico 1 q, (1 : ℝ) / ((q - s : ℕ) : ℝ) = ∑ s ∈ Finset.Ico 1 q, (1 : ℝ) / (s : ℝ) := by
    refine Finset.sum_bij (fun s _ => q - s) ?_ ?_ ?_ ?_
    · intro s hs; rcases Finset.mem_Ico.mp hs with ⟨h1, h2⟩; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      rcases Finset.mem_Ico.mp hs₁ with ⟨_, h1⟩; rcases Finset.mem_Ico.mp hs₂ with ⟨_, h2⟩; omega
    · intro t ht; rcases Finset.mem_Ico.mp ht with ⟨h1, h2⟩
      exact ⟨q - t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  calc ∑ s ∈ Finset.Ico 1 q, (1 : ℝ) / distInt ((s : ℝ) / (q : ℝ))
      ≤ ∑ s ∈ Finset.Ico 1 q, ((q : ℝ) / (s : ℝ) + (q : ℝ) / ((q - s : ℕ) : ℝ)) := Finset.sum_le_sum hpt
    _ = (q : ℝ) * (∑ s ∈ Finset.Ico 1 q, (1 : ℝ) / (s : ℝ)) +
        (q : ℝ) * (∑ s ∈ Finset.Ico 1 q, (1 : ℝ) / ((q - s : ℕ) : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> (refine Finset.sum_congr rfl fun s _ => by ring)
    _ = 2 * (q : ℝ) * (∑ s ∈ Finset.Ico 1 q, (1 : ℝ) / (s : ℝ)) := by rw [hrev]; ring
    _ ≤ 2 * (q : ℝ) * (2 * ((Nat.log 2 q + 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hharm (by positivity)
    _ = 4 * (q : ℝ) * ((Nat.log 2 q + 2 : ℕ) : ℝ) := by ring

/-- Helper: when `q ∤ (n₁ - n₂)` (`d = (n₁ : ℤ) - (n₂ : ℤ)`), expand `selbergMajorant D m` and
bound `‖∑_{m ∈ Icc 1 U} ν_D(m) * e (-θ * m * d)‖` by `∑_{d₁, d₂ ∈ selbergSet 10 D} 1 / distInt(lcm(d₁,d₂) * b * d / q)`. -/
lemma selbergMajorant_exp_nondiv_le {D q b : ℕ} (hD : 1 ≤ D) (hq : 1 ≤ q)
    (hsm : coprime10Part q = 1) (hcop_bq : Nat.Coprime b q) (U : ℕ) {h : ℤ} {X_R : ℝ}
    (hX_pos : 0 < X_R) {d : ℤ} (hndvd : ¬ ((q : ℤ) ∣ d))
    (hsmall : ((D : ℝ) ^ 2) * |(h : ℝ)| * |(d : ℝ)| / X_R ≤ 1 / (4 * (q : ℝ))) :
    ‖∑ m ∈ Finset.Icc 1 U, (selbergMajorant D m : ℂ) *
        e (-(((b : ℝ) / (q : ℝ) + (h : ℝ) / X_R) * (m : ℝ) * (d : ℝ)))‖ ≤
      ∑ d₁ ∈ selbergSet 10 D, ∑ d₂ ∈ selbergSet 10 D,
        (1 : ℝ) / distInt (((Nat.lcm d₁ d₂ * b : ℕ) : ℝ) * (d : ℝ) / (q : ℝ)) := by
  set S := selbergSet 10 D
  set θ : ℝ := (b : ℝ) / (q : ℝ) + (h : ℝ) / X_R
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hexpand : ∑ m ∈ Finset.Icc 1 U, (selbergMajorant D m : ℂ) * e (-(θ * (m : ℝ) * (d : ℝ))) =
      ∑ d₁ ∈ S, ∑ d₂ ∈ S,
        ((selbergWeight 10 D d₁ * selbergWeight 10 D d₂ : ℝ) : ℂ) *
          ∑ m ∈ (Finset.Icc 1 U).filter (fun m => Nat.lcm d₁ d₂ ∣ m), e (-(θ * (m : ℝ) * (d : ℝ))) := by
    have hpt : ∀ m : ℕ, (selbergMajorant D m : ℂ) * e (-(θ * (m : ℝ) * (d : ℝ))) =
        ∑ d₁ ∈ S, ∑ d₂ ∈ S,
          if Nat.lcm d₁ d₂ ∣ m then
            ((selbergWeight 10 D d₁ * selbergWeight 10 D d₂ : ℝ) : ℂ) * e (-(θ * (m : ℝ) * (d : ℝ)))
          else 0 := by
      intro m
      unfold selbergMajorant
      push_cast; rw [sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      by_cases h1 : d₁ ∣ m <;> by_cases h2 : d₂ ∣ m
      · have hlcm : Nat.lcm d₁ d₂ ∣ m := Nat.lcm_dvd h1 h2
        simp [h1, h2, hlcm, mul_assoc]
      · have hlcm : ¬ Nat.lcm d₁ d₂ ∣ m := fun hm => h2 (dvd_trans (Nat.dvd_lcm_right d₁ d₂) hm)
        simp [h1, h2, hlcm]
      · have hlcm : ¬ Nat.lcm d₁ d₂ ∣ m := fun hm => h1 (dvd_trans (Nat.dvd_lcm_left d₁ d₂) hm)
        simp [h1, h2, hlcm]
      · have hlcm : ¬ Nat.lcm d₁ d₂ ∣ m := fun hm => h1 (dvd_trans (Nat.dvd_lcm_left d₁ d₂) hm)
        simp [h1, h2, hlcm]
    calc ∑ m ∈ Finset.Icc 1 U, (selbergMajorant D m : ℂ) * e (-(θ * (m : ℝ) * (d : ℝ)))
        = ∑ m ∈ Finset.Icc 1 U, ∑ d₁ ∈ S, ∑ d₂ ∈ S,
            if Nat.lcm d₁ d₂ ∣ m then
              ((selbergWeight 10 D d₁ * selbergWeight 10 D d₂ : ℝ) : ℂ) * e (-(θ * (m : ℝ) * (d : ℝ)))
            else 0 := Finset.sum_congr rfl fun m _ => hpt m
      _ = ∑ d₁ ∈ S, ∑ m ∈ Finset.Icc 1 U, ∑ d₂ ∈ S,
            if Nat.lcm d₁ d₂ ∣ m then
              ((selbergWeight 10 D d₁ * selbergWeight 10 D d₂ : ℝ) : ℂ) * e (-(θ * (m : ℝ) * (d : ℝ)))
            else 0 := Finset.sum_comm
      _ = ∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ m ∈ Finset.Icc 1 U,
            if Nat.lcm d₁ d₂ ∣ m then
              ((selbergWeight 10 D d₁ * selbergWeight 10 D d₂ : ℝ) : ℂ) * e (-(θ * (m : ℝ) * (d : ℝ)))
            else 0 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ d₁ ∈ S, ∑ d₂ ∈ S,
            ((selbergWeight 10 D d₁ * selbergWeight 10 D d₂ : ℝ) : ℂ) *
              ∑ m ∈ (Finset.Icc 1 U).filter (fun m => Nat.lcm d₁ d₂ ∣ m), e (-(θ * (m : ℝ) * (d : ℝ))) := by
          refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
          rw [← Finset.sum_filter, ← Finset.mul_sum]
  rw [hexpand]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun d₁ _ => norm_sum_le _ _).trans ?_)
  refine Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => ?_
  have hd₁' := mem_selbergSet.mp hd₁
  have hd₂' := mem_selbergSet.mp hd₂
  set ℓ : ℕ := Nat.lcm d₁ d₂
  have hℓ_pos : 1 ≤ ℓ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hℓ_le : ℓ ≤ D ^ 2 := by
    have h1 : ℓ ≤ d₁ * d₂ := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega))
      (Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁))
    have h2 : d₁ * d₂ ≤ D * D := Nat.mul_le_mul hd₁'.2.1 hd₂'.2.1
    rw [sq]; exact h1.trans h2
  have hℓ_cop10 : Nat.Coprime ℓ 10 := by
    have hdvd : ℓ ∣ d₁ * d₂ := Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁)
    exact (hd₁'.2.2.2.mul_left hd₂'.2.2.2).coprime_dvd_left hdvd
  have hℓ_copq : Nat.Coprime ℓ q := coprime_of_coprime_ten_of_smooth10 hq hsm hℓ_cop10
  have hℓb_copq : Nat.Coprime (ℓ * b) q := hℓ_copq.mul_left hcop_bq
  -- distInt(ℓ * b * d / q) ≥ 1 / q
  have hdist_main : 1 / (q : ℝ) ≤ distInt (((ℓ * b : ℕ) : ℝ) * (d : ℝ) / (q : ℝ)) := by
    have hndvd2 : ¬ ((q : ℤ) ∣ ((ℓ * b : ℕ) : ℤ) * d) := by
      intro hdvd
      have hcopZ : IsCoprime ((q : ℤ)) ((ℓ * b : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hℓb_copq.symm
      exact hndvd (hcopZ.dvd_of_dvd_mul_left hdvd)
    unfold distInt
    set z : ℤ := round (((ℓ * b : ℕ) : ℝ) * (d : ℝ) / (q : ℝ))
    have hne : ((ℓ * b : ℕ) : ℤ) * d - z * (q : ℤ) ≠ 0 := by
      intro h0; exact hndvd2 ⟨z, by linarith⟩
    have h1 : (1 : ℝ) ≤ |((ℓ * b : ℕ) : ℝ) * (d : ℝ) - (z : ℝ) * (q : ℝ)| := by
      have : (1 : ℤ) ≤ |((ℓ * b : ℕ) : ℤ) * d - z * (q : ℤ)| := Int.one_le_abs hne
      exact_mod_cast this
    have hrew : ((ℓ * b : ℕ) : ℝ) * (d : ℝ) / (q : ℝ) - (z : ℝ) =
        (((ℓ * b : ℕ) : ℝ) * (d : ℝ) - (z : ℝ) * (q : ℝ)) / (q : ℝ) := by field_simp [hqpos.ne']
    rw [hrew, abs_div, abs_of_pos hqpos]
    exact div_le_div_of_nonneg_right h1 hqpos.le
  -- distInt(-(ℓ * θ * d)) ≥ (1/2) * distInt(ℓ * b * d / q)
  have hdist_pert : (1 / 2 : ℝ) * distInt (((ℓ * b : ℕ) : ℝ) * (d : ℝ) / (q : ℝ)) ≤
      distInt (-(ℓ : ℝ) * θ * (d : ℝ)) := by
    rw [show -(ℓ : ℝ) * θ * (d : ℝ) = -((ℓ : ℝ) * θ * (d : ℝ)) by ring, distInt_neg]
    have hsplit : ((ℓ * b : ℕ) : ℝ) * (d : ℝ) / (q : ℝ) =
        (ℓ : ℝ) * θ * (d : ℝ) + (-((ℓ : ℝ) * (h : ℝ) * (d : ℝ) / X_R)) := by
      dsimp [θ]; push_cast; ring
    have htri := distInt_triangle ((ℓ : ℝ) * θ * (d : ℝ)) (-((ℓ : ℝ) * (h : ℝ) * (d : ℝ) / X_R))
    rw [← hsplit, distInt_neg] at htri
    have herr : distInt ((ℓ : ℝ) * (h : ℝ) * (d : ℝ) / X_R) ≤ 1 / (4 * (q : ℝ)) := by
      have h1 : distInt ((ℓ : ℝ) * (h : ℝ) * (d : ℝ) / X_R) ≤ |(ℓ : ℝ) * (h : ℝ) * (d : ℝ) / X_R| := by
        simpa using distInt_le_abs_sub_int ((ℓ : ℝ) * (h : ℝ) * (d : ℝ) / X_R) 0
      refine h1.trans ?_
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hX_pos, abs_of_nonneg (Nat.cast_nonneg ℓ)]
      have hℓR : (ℓ : ℝ) ≤ (D : ℝ) ^ 2 := by exact_mod_cast hℓ_le
      have h2 : (ℓ : ℝ) * |(h : ℝ)| * |(d : ℝ)| / X_R ≤ (D : ℝ) ^ 2 * |(h : ℝ)| * |(d : ℝ)| / X_R :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hℓR (abs_nonneg _)) (abs_nonneg _)) hX_pos.le
      exact h2.trans hsmall
    have hq4 : 1 / (4 * (q : ℝ)) = (1 / 4 : ℝ) * (1 / (q : ℝ)) := by ring
    have h14 : (1 / 4 : ℝ) * (1 / (q : ℝ)) ≤ (1 / 4 : ℝ) * distInt (((ℓ * b : ℕ) : ℝ) * (d : ℝ) / (q : ℝ)) :=
      mul_le_mul_of_nonneg_left hdist_main (by norm_num)
    have hq_inv_pos : (0 : ℝ) < 1 / (q : ℝ) := by positivity
    linarith only [h14, htri, herr, hq4, hdist_main, hq_inv_pos]
  have hdist_pos : 0 < distInt (-(ℓ : ℝ) * θ * (d : ℝ)) := by
    have : 0 < 1 / (q : ℝ) := by positivity
    linarith
  -- Reindex m = ℓ * t for t ∈ Icc 1 (U / ℓ)
  have hsum_eq : ∑ m ∈ (Finset.Icc 1 U).filter (fun m => ℓ ∣ m), e (-(θ * (m : ℝ) * (d : ℝ))) =
      ∑ t ∈ Finset.Icc 1 (U / ℓ), e ((t : ℝ) * (-(ℓ : ℝ) * θ * (d : ℝ))) := by
    refine Finset.sum_bij (fun m _ => m / ℓ) ?_ ?_ ?_ ?_
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmIcc, hℓm⟩
      rcases Finset.mem_Icc.mp hmIcc with ⟨hm1, hmU⟩
      refine Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hmU⟩
      have hle : ℓ ≤ m := Nat.le_of_dvd (by omega) hℓm
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 := (Finset.mem_filter.mp hm₁).2
      have h2 := (Finset.mem_filter.mp hm₂).2
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    · intro t ht
      rcases Finset.mem_Icc.mp ht with ⟨ht1, htU⟩
      refine ⟨ℓ * t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hℓ_pos ht1, ?_⟩, dvd_mul_right ℓ t⟩,
        Nat.mul_div_cancel_left t (by omega)⟩
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le (by omega)).mp htU
    · intro m hm
      have hℓm := (Finset.mem_filter.mp hm).2
      congr 1
      have hmul : ((m / ℓ : ℕ) : ℝ) * (ℓ : ℝ) = (m : ℝ) := by
        have := Nat.div_mul_cancel hℓm; exact_mod_cast this
      calc -(θ * (m : ℝ) * (d : ℝ)) = -(θ * (((m / ℓ : ℕ) : ℝ) * (ℓ : ℝ)) * (d : ℝ)) := by rw [hmul]
        _ = ((m / ℓ : ℕ) : ℝ) * (-(ℓ : ℝ) * θ * (d : ℝ)) := by ring
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hsum_eq]
  have hw : |selbergWeight 10 D d₁ * selbergWeight 10 D d₂| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (abs_selbergWeight_le_one hD d₁) (abs_selbergWeight_le_one hD d₂)
      (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)
  have hker : ‖∑ t ∈ Finset.Icc 1 (U / ℓ), e ((t : ℝ) * (-(ℓ : ℝ) * θ * (d : ℝ)))‖ ≤
      1 / (2 * distInt (-(ℓ : ℝ) * θ * (d : ℝ))) := by
    by_cases hUℓ : 1 ≤ U / ℓ
    · exact norm_sum_e_Icc_le_inv_distInt hUℓ hdist_pos
    · have h0 : U / ℓ = 0 := Nat.lt_one_iff.mp (not_le.mp hUℓ)
      rw [h0, Finset.Icc_eq_empty (by norm_num), Finset.sum_empty, norm_zero]
      positivity
  have hinv : 1 / (2 * distInt (-(ℓ : ℝ) * θ * (d : ℝ))) ≤
      1 / distInt (((ℓ * b : ℕ) : ℝ) * (d : ℝ) / (q : ℝ)) := by
    refine one_div_le_one_div_of_le (by linarith [show (0 : ℝ) < 1 / (q : ℝ) by positivity]) (by linarith)
  exact (mul_le_mul hw (hker.trans hinv) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)

/-- Helper: bound the `q ∣ (n₁ - n₂)` inner sum for a fixed `n₁ ∈ I_N` when `h ≠ 0` or `h = 0`. -/
lemma smooth_major_inner_div_le {D z₁ q N₀ X_nat : ℕ}
    (hD : 1 ≤ D) (hDz : D < z₁) (hq : 1 ≤ q) (hsm : coprime10Part q = 1)
    (hN₀_pos : 1 ≤ N₀) (hX_pos : 1 ≤ X_nat)
    {h : ℤ} (hh_small : 2 * (h.natAbs : ℝ) * (N₀ : ℝ) ≤ (X_nat : ℝ) / 2)
    (I_N : Finset ℕ)
    (hI_N : ∀ n ∈ I_N, n ∈ Finset.Ico N₀ (2 * N₀) ∧ ∀ p : ℕ, p.Prime → p ∣ n → z₁ ≤ p)
    (hG_lo : (0 : ℝ) < selbergG 10 D)
    (hD2_le : (D : ℝ) ^ 2 ≤ (N₀ : ℝ) / (2 * ((q * max 1 h.natAbs : ℕ) : ℝ) * selbergG 10 D))
    (n₁ : ℕ) (hn₁ : n₁ ∈ I_N) :
    ∑ n₂ ∈ I_N.filter (fun n₂ => n₂ ≡ n₁ [MOD q]),
        dirichletKernelBound (X_nat / N₀) ((h : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / (X_nat : ℝ)) ≤
      64 * ((Nat.log 2 (2 * max 1 h.natAbs) + 3 : ℕ) : ℝ) *
        ((X_nat : ℝ) / (((q * max 1 h.natAbs : ℕ) : ℝ) * selbergG 10 D)) := by
  set G : ℝ := selbergG 10 D
  set H : ℕ := max 1 h.natAbs
  have hH_pos : 1 ≤ H := le_max_left 1 _
  have hHR_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_pos
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hN₀R_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀_pos
  have hXR_pos : (0 : ℝ) < (X_nat : ℝ) := by exact_mod_cast hX_pos
  have hL_le : ((X_nat / N₀ : ℕ) : ℝ) ≤ (X_nat : ℝ) / (N₀ : ℝ) := by
    rw [le_div_iff₀ hN₀R_pos]
    have : (X_nat / N₀) * N₀ ≤ X_nat := Nat.div_mul_le_self X_nat N₀
    exact_mod_cast this
  by_cases hh0 : h = 0
  · subst hh0
    have hH1 : H = 1 := by simp [H]
    have hcard := card_rough_Icc_modEq_le hD hDz hq hsm (show N₀ ≤ 2 * N₀ by omega)
      (I_N.filter (fun n₂ => n₂ ≡ n₁ [MOD q]))
      (fun n₂ hn₂ => by
        rcases Finset.mem_filter.mp hn₂ with ⟨hn₂I, hmod⟩
        rcases hI_N n₂ hn₂I with ⟨hIco, hrough⟩
        rcases Finset.mem_Ico.mp hIco with ⟨hlo, hhi⟩
        exact ⟨Finset.mem_Icc.mpr ⟨hlo, hhi.le⟩, hmod, hrough⟩)
    have hcard2 : ((I_N.filter (fun n₂ => n₂ ≡ n₁ [MOD q])).card : ℝ) ≤
        3 * (N₀ : ℝ) / ((q : ℝ) * G) := by
      have hlen : ((2 * N₀ - N₀ + 1 : ℕ) : ℝ) ≤ 2 * (N₀ : ℝ) := by
        have : 2 * N₀ - N₀ + 1 ≤ 2 * N₀ := by omega
        exact_mod_cast this
      have h1 : ((2 * N₀ - N₀ + 1 : ℕ) : ℝ) / ((q : ℝ) * G) ≤ 2 * (N₀ : ℝ) / ((q : ℝ) * G) :=
        div_le_div_of_nonneg_right hlen (by positivity)
      have h2 : (D : ℝ) ^ 2 ≤ (N₀ : ℝ) / ((q : ℝ) * G) := by
        refine hD2_le.trans ?_
        have hq1 : ((q * max 1 (0 : ℤ).natAbs : ℕ) : ℝ) = (q : ℝ) := by simp
        rw [hq1]
        have hnn : 0 ≤ (N₀ : ℝ) / ((q : ℝ) * G) := by positivity
        have hrew : (N₀ : ℝ) / (2 * (q : ℝ) * G) = (1 / 2 : ℝ) * ((N₀ : ℝ) / ((q : ℝ) * G)) := by ring
        rw [hrew]; linarith
      change ((I_N.filter (fun n₂ => n₂ ≡ n₁ [MOD q])).card : ℝ) ≤ ((2 * N₀ - N₀ + 1 : ℕ) : ℝ) / ((q : ℝ) * G) + (D : ℝ) ^ 2 at hcard
      have hsum3 : 2 * (N₀ : ℝ) / ((q : ℝ) * G) + (N₀ : ℝ) / ((q : ℝ) * G) = 3 * (N₀ : ℝ) / ((q : ℝ) * G) := by ring
      linarith only [hcard, h1, h2, hsum3]
    calc ∑ n₂ ∈ I_N.filter (fun n₂ => n₂ ≡ n₁ [MOD q]),
            dirichletKernelBound (X_nat / N₀) ((0 : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / (X_nat : ℝ))
        ≤ ∑ _n₂ ∈ I_N.filter (fun n₂ => n₂ ≡ n₁ [MOD q]), ((X_nat : ℝ) / (N₀ : ℝ)) := by
          refine Finset.sum_le_sum fun n₂ _ => ?_
          unfold dirichletKernelBound
          split_ifs
          · exact hL_le
          · exact (min_le_left _ _).trans hL_le
      _ = ((I_N.filter (fun n₂ => n₂ ≡ n₁ [MOD q])).card : ℝ) * ((X_nat : ℝ) / (N₀ : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * (N₀ : ℝ) / ((q : ℝ) * G)) * ((X_nat : ℝ) / (N₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard2 (by positivity)
      _ = 3 * ((X_nat : ℝ) / ((q : ℝ) * G)) := by field_simp [hN₀R_pos.ne', hqR_pos.ne', hG_lo.ne']
      _ ≤ 64 * ((Nat.log 2 (2 * H) + 3 : ℕ) : ℝ) * ((X_nat : ℝ) / (((q * H : ℕ) : ℝ) * G)) := by
          have hqH_eq : ((q * H : ℕ) : ℝ) = (q : ℝ) := by rw [hH1, mul_one]
          rw [hqH_eq]
          have hge1 : (1 : ℝ) ≤ ((Nat.log 2 (2 * H) + 3 : ℕ) : ℝ) := by
            exact_mod_cast (show 1 ≤ Nat.log 2 (2 * H) + 3 by omega)
          have hnn : 0 ≤ (X_nat : ℝ) / ((q : ℝ) * G) := by positivity
          nlinarith only [hge1, hnn]
  · -- h ≠ 0: split into central window |n₁ - n₂| ≤ N₀ / (2 * H) and dyadic shells
    have hH_eq : H = h.natAbs := by
      dsimp [H]; have : 1 ≤ h.natAbs := Int.natAbs_pos.mpr hh0; omega
    have hH_abs : |(h : ℝ)| = (H : ℝ) := by
      rw [hH_eq, ← Int.cast_abs, Int.abs_eq_natAbs]; simp
    -- Step 1: Central window B₀ := {n₂ ∈ I_N | n₂ ≡ n₁ [MOD q] ∧ |n₁ - n₂| ≤ N₀ / (2 * H)}
    set R₀ : ℕ := N₀ / (2 * H)
    set S_q : Finset ℕ := I_N.filter (fun n₂ => n₂ ≡ n₁ [MOD q])
    set B₀ : Finset ℕ := S_q.filter (fun n₂ : ℕ => Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ)) ≤ R₀)
    have hB₀_card : (B₀.card : ℝ) ≤ 4 * (N₀ : ℝ) / (((q * H : ℕ) : ℝ) * G) := by
      set A₀ : ℕ := n₁ - R₀
      set C₀ : ℕ := n₁ + R₀
      have hcard := card_rough_Icc_modEq_le hD hDz hq hsm
        (le_trans (Nat.sub_le n₁ R₀) (Nat.le_add_right n₁ R₀)) B₀
        (fun n₂ hn₂ => by
          rcases Finset.mem_filter.mp hn₂ with ⟨hn₂Sq, hdist⟩
          rcases Finset.mem_filter.mp hn₂Sq with ⟨hn₂I, hmod⟩
          exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hmod, (hI_N n₂ hn₂I).2⟩)
      have hlen : ((C₀ - A₀ + 1 : ℕ) : ℝ) ≤ 3 * (N₀ : ℝ) / (H : ℝ) := by
        have hnat : C₀ - A₀ + 1 ≤ 2 * R₀ + 1 := by dsimp [A₀, C₀]; omega
        have hR₀ : 2 * (R₀ : ℝ) ≤ (N₀ : ℝ) / (H : ℝ) := by
          rw [le_div_iff₀ hHR_pos]
          have : 2 * H * R₀ ≤ N₀ := Nat.mul_div_le N₀ (2 * H)
          have hR : ((2 * H * R₀ : ℕ) : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast this
          push_cast at hR; linarith
        have h1_le : (1 : ℝ) ≤ (N₀ : ℝ) / (H : ℝ) := by
          rw [le_div_iff₀ hHR_pos]
          have hD1 : (1 : ℝ) ≤ (D : ℝ) ^ 2 := by exact_mod_cast (show 1 ≤ D ^ 2 by nlinarith)
          have hG1 : (1 : ℝ) ≤ G := one_le_selbergG hD
          have hqH1 : (H : ℝ) ≤ ((q * H : ℕ) : ℝ) := by
            push_cast
            have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
            nlinarith
          have hden : 2 * (H : ℝ) ≤ 2 * ((q * H : ℕ) : ℝ) * G := by nlinarith
          have h3 := (le_div_iff₀ (by positivity : 0 < 2 * ((q * H : ℕ) : ℝ) * G)).mp (hD1.trans hD2_le)
          linarith
        have hnatR : ((C₀ - A₀ + 1 : ℕ) : ℝ) ≤ 2 * (R₀ : ℝ) + 1 := by exact_mod_cast hnat
        have h3eq : (N₀ : ℝ) / (H : ℝ) + (N₀ : ℝ) / (H : ℝ) + (N₀ : ℝ) / (H : ℝ) = 3 * (N₀ : ℝ) / (H : ℝ) := by ring
        linarith only [hnatR, hR₀, h1_le, h3eq]
      have h1 : ((C₀ - A₀ + 1 : ℕ) : ℝ) / ((q : ℝ) * G) ≤ 3 * (N₀ : ℝ) / (((q * H : ℕ) : ℝ) * G) := by
        calc ((C₀ - A₀ + 1 : ℕ) : ℝ) / ((q : ℝ) * G)
            ≤ (3 * (N₀ : ℝ) / (H : ℝ)) / ((q : ℝ) * G) := div_le_div_of_nonneg_right hlen (by positivity)
          _ = 3 * (N₀ : ℝ) / (((q * H : ℕ) : ℝ) * G) := by push_cast; ring
      have h2 : (D : ℝ) ^ 2 ≤ (N₀ : ℝ) / (((q * H : ℕ) : ℝ) * G) := by
        refine hD2_le.trans ?_
        have hnn : 0 ≤ (N₀ : ℝ) / (((q * H : ℕ) : ℝ) * G) := by positivity
        have hrew : (N₀ : ℝ) / (2 * ((q * H : ℕ) : ℝ) * G) = (1 / 2 : ℝ) * ((N₀ : ℝ) / (((q * H : ℕ) : ℝ) * G)) := by ring
        rw [hrew]; linarith
      change (B₀.card : ℝ) ≤ ((C₀ - A₀ + 1 : ℕ) : ℝ) / ((q : ℝ) * G) + (D : ℝ) ^ 2 at hcard
      have hsum4 : 3 * (N₀ : ℝ) / (((q * H : ℕ) : ℝ) * G) + (N₀ : ℝ) / (((q * H : ℕ) : ℝ) * G) =
          4 * (N₀ : ℝ) / (((q * H : ℕ) : ℝ) * G) := by ring
      linarith only [hcard, h1, h2, hsum4]
    have hB₀_sum : ∑ n₂ ∈ B₀, dirichletKernelBound (X_nat / N₀) ((h : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / (X_nat : ℝ)) ≤
        4 * ((X_nat : ℝ) / (((q * H : ℕ) : ℝ) * G)) := by
      calc ∑ n₂ ∈ B₀, dirichletKernelBound (X_nat / N₀) ((h : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / (X_nat : ℝ))
          ≤ ∑ _n₂ ∈ B₀, ((X_nat : ℝ) / (N₀ : ℝ)) := by
            refine Finset.sum_le_sum fun n₂ _ => ?_
            unfold dirichletKernelBound; split_ifs
            · exact hL_le
            · exact (min_le_left _ _).trans hL_le
        _ = (B₀.card : ℝ) * ((X_nat : ℝ) / (N₀ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 * (N₀ : ℝ) / (((q * H : ℕ) : ℝ) * G)) * ((X_nat : ℝ) / (N₀ : ℝ)) :=
            mul_le_mul_of_nonneg_right hB₀_card (by positivity)
        _ = 4 * ((X_nat : ℝ) / (((q * H : ℕ) : ℝ) * G)) := by field_simp [hN₀R_pos.ne']
    -- Step 2: Dyadic shells B_j for j ∈ range (Nat.log 2 (2 * H) + 2):
    -- 2^j * max 1 R₀ ≤ |n₁ - n₂| < 2^(j+1) * max 1 R₀ (actually use real threshold 2^j * (N₀ / (2*H)))
    set J : ℕ := Nat.log 2 (2 * H) + 2
    let Shell : ℕ → Finset ℕ := fun j =>
      S_q.filter (fun n₂ =>
        (2 : ℝ) ^ j * ((N₀ : ℝ) / (2 * (H : ℝ))) < (Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ)) : ℝ) ∧
        (Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ)) : ℝ) ≤ (2 : ℝ) ^ (j + 1) * ((N₀ : ℝ) / (2 * (H : ℝ))))
    have hS_cov : S_q ⊆ B₀ ∪ (Finset.range J).biUnion Shell := by
      intro n₂ hn₂
      by_cases hle : Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ)) ≤ R₀
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn₂, hle⟩)
      · push Not at hle
        refine Finset.mem_union_right _ ?_
        have hgt_real : (N₀ : ℝ) / (2 * (H : ℝ)) < (Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ)) : ℝ) := by
          have h1 : (N₀ : ℝ) / (2 * (H : ℝ)) < (R₀ : ℝ) + 1 := by
            rw [div_lt_iff₀ (by positivity)]
            have : N₀ < (2 * H) * (R₀ + 1) := by
              have hdiv := Nat.div_add_mod N₀ (2 * H)
              have hmod := Nat.mod_lt N₀ (show 0 < 2 * H by omega)
              dsimp [R₀]; nlinarith only [hdiv, hmod]
            have hR : (N₀ : ℝ) < 2 * (H : ℝ) * ((R₀ : ℝ) + 1) := by exact_mod_cast this
            linarith
          have h2 : (R₀ : ℝ) + 1 ≤ (Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ)) : ℝ) := by exact_mod_cast hle
          linarith
        set rat : ℝ := (Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ)) : ℝ) / ((N₀ : ℝ) / (2 * (H : ℝ)))
        have hrat_gt1 : 1 < rat := (one_lt_div (by positivity)).mpr hgt_real
        have hrat_le : rat ≤ 2 * (H : ℝ) := by
          dsimp [rat]
          rw [div_le_iff₀ (by positivity)]
          have h1 := (hI_N n₁ hn₁).1; have h2 := (hI_N n₂ (Finset.mem_filter.mp hn₂).1).1
          rcases Finset.mem_Ico.mp h1 with ⟨h1lo, h1hi⟩
          rcases Finset.mem_Ico.mp h2 with ⟨h2lo, h2hi⟩
          have hd_le : Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ)) ≤ N₀ := by omega
          have hdR : (Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ)) : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hd_le
          have hsimp : 2 * (H : ℝ) * ((N₀ : ℝ) / (2 * (H : ℝ))) = (N₀ : ℝ) := by field_simp [hHR_pos.ne']
          linarith
        -- Choose j = Nat.log 2 (Nat.floor rat) if rat is not exact power, wait: if rat = 2^m, we want 2^j < rat ≤ 2^(j+1)!
        -- Simpler: j = Nat.ceil (log₂ rat) - 1, or let m := Nat.ceil rat - 1 ≥ 1, j := Nat.log 2 m!
        -- Check: m < rat ≤ m + 1; 2^j ≤ m < rat, and rat ≤ m + 1 ≤ 2^(j+1)! YES!!
        set m : ℕ := Nat.ceil rat - 1
        have hm_ge1 : 1 ≤ m := by
          have : 2 ≤ Nat.ceil rat := by
            have : (1 : ℝ) < (Nat.ceil rat : ℝ) := hrat_gt1.trans_le (Nat.le_ceil rat)
            have : 1 < Nat.ceil rat := by exact_mod_cast this
            omega
          dsimp [m]; omega
        set j : ℕ := Nat.log 2 m
        have hj_lt : j < J := by
          have hm_le : m ≤ 2 * H := by
            have : Nat.ceil rat ≤ 2 * H := Nat.ceil_le.mpr (by exact_mod_cast hrat_le)
            dsimp [m]; omega
          have : j ≤ Nat.log 2 (2 * H) := Nat.log_mono_right hm_le
          dsimp [J]; omega
        have hlo_rat : (2 : ℝ) ^ j < rat := by
          have h1 : (2 : ℝ) ^ j ≤ (m : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
          have h2 : (m : ℝ) < rat := by
            have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ rat)
            have hm_eq : (m : ℝ) + 1 = (Nat.ceil rat : ℝ) := by
              have : 1 ≤ Nat.ceil rat := by dsimp [m] at hm_ge1; omega
              dsimp [m]; rw [Nat.cast_sub this, Nat.cast_one]; ring
            linarith
          exact h1.trans_lt h2
        have hhi_rat : rat ≤ (2 : ℝ) ^ (j + 1) := by
          have h1 : rat ≤ (m : ℝ) + 1 := by
            have hc := Nat.le_ceil rat
            have hm_eq : (m : ℝ) + 1 = (Nat.ceil rat : ℝ) := by
              have : 1 ≤ Nat.ceil rat := by dsimp [m] at hm_ge1; omega
              dsimp [m]; rw [Nat.cast_sub this, Nat.cast_one]; ring
            linarith
          have h2 : (m : ℝ) + 1 ≤ (2 : ℝ) ^ (j + 1) := by
            have hnat : m + 1 ≤ 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
            exact_mod_cast hnat
          exact h1.trans h2
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_filter.mpr ⟨hn₂, ?_, ?_⟩⟩
        · exact (lt_div_iff₀ (by positivity)).mp hlo_rat
        · exact (div_le_iff₀ (by positivity)).mp hhi_rat
    have hShell_sum : ∀ j ∈ Finset.range J,
        ∑ n₂ ∈ Shell j, dirichletKernelBound (X_nat / N₀) ((h : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / (X_nat : ℝ)) ≤
          16 * ((X_nat : ℝ) / (((q * H : ℕ) : ℝ) * G)) := by
      intro j _
      set rad : ℝ := (2 : ℝ) ^ (j + 1) * ((N₀ : ℝ) / (2 * (H : ℝ)))
      set Rj : ℕ := Nat.floor rad
      have hRj_le : (Rj : ℝ) ≤ rad := Nat.floor_le (by positivity)
      have hcard_j : ((Shell j).card : ℝ) ≤ 4 * rad / ((q : ℝ) * G) := by
        set A_j : ℕ := n₁ - Rj
        set C_j : ℕ := n₁ + Rj
        have hcard := card_rough_Icc_modEq_le hD hDz hq hsm (show A_j ≤ C_j by omega) (Shell j)
          (fun n₂ hn₂ => by
            rcases Finset.mem_filter.mp hn₂ with ⟨hn₂Sq, _, hhi⟩
            rcases Finset.mem_filter.mp hn₂Sq with ⟨hn₂I, hmod⟩
            have hd_le : Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ)) ≤ Rj := Nat.le_floor hhi
            exact ⟨Finset.mem_Icc.mpr ⟨by dsimp [A_j]; omega, by dsimp [C_j]; omega⟩, hmod, (hI_N n₂ hn₂I).2⟩)
        have h1_le_rad : 1 ≤ rad := by
          have h2j : (2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
            rw [pow_succ]
            have h1j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
            linarith
          have hD1 : (1 : ℝ) ≤ (D : ℝ) ^ 2 := by exact_mod_cast (show 1 ≤ D ^ 2 by nlinarith)
          have hG1 : (1 : ℝ) ≤ G := one_le_selbergG hD
          have hqH1 : (H : ℝ) ≤ ((q * H : ℕ) : ℝ) := by
            push_cast
            have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
            nlinarith
          have h3 := (le_div_iff₀ (by positivity : 0 < 2 * ((q * H : ℕ) : ℝ) * G)).mp (hD1.trans hD2_le)
          have hN_ge : (H : ℝ) ≤ (N₀ : ℝ) := by nlinarith
          have hNH : (1 : ℝ) / 2 ≤ (N₀ : ℝ) / (2 * (H : ℝ)) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
          dsimp [rad]; nlinarith only [h2j, hNH]
        have hlen : ((C_j - A_j + 1 : ℕ) : ℝ) ≤ 3 * rad := by
          have hnat : C_j - A_j + 1 ≤ 2 * Rj + 1 := by dsimp [A_j, C_j]; omega
          have hR : ((C_j - A_j + 1 : ℕ) : ℝ) ≤ 2 * (Rj : ℝ) + 1 := by exact_mod_cast hnat
          linarith
        have hD2_rad : (D : ℝ) ^ 2 ≤ rad / ((q : ℝ) * G) := by
          refine hD2_le.trans ?_
          have hrad_ge : (N₀ : ℝ) / (2 * (H : ℝ)) ≤ rad := by
            dsimp [rad]
            have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
            have hnn : 0 ≤ (N₀ : ℝ) / (2 * (H : ℝ)) := by positivity
            nlinarith only [h2p, hnn]
          calc (N₀ : ℝ) / (2 * ((q * H : ℕ) : ℝ) * G)
              = ((N₀ : ℝ) / (2 * (H : ℝ))) / ((q : ℝ) * G) := by push_cast; ring
            _ ≤ rad / ((q : ℝ) * G) := div_le_div_of_nonneg_right hrad_ge (by positivity)
        have h1 : ((C_j - A_j + 1 : ℕ) : ℝ) / ((q : ℝ) * G) ≤ 3 * rad / ((q : ℝ) * G) :=
          div_le_div_of_nonneg_right hlen (by positivity)
        have hsum3 : 3 * rad / ((q : ℝ) * G) + rad / ((q : ℝ) * G) = 4 * rad / ((q : ℝ) * G) := by ring
        linarith only [hcard, h1, hD2_rad, hsum3]
      have hker_pt : ∀ n₂ ∈ Shell j,
          dirichletKernelBound (X_nat / N₀) ((h : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / (X_nat : ℝ)) ≤
            2 * (X_nat : ℝ) / ((H : ℝ) * rad) := by
        intro n₂ hn₂
        rcases Finset.mem_filter.mp hn₂ with ⟨hn₂Sq, hlo, _⟩
        have h1 := (hI_N n₁ hn₁).1; have h2 := (hI_N n₂ (Finset.mem_filter.mp hn₂Sq).1).1
        rcases Finset.mem_Ico.mp h1 with ⟨_, h1hi⟩
        rcases Finset.mem_Ico.mp h2 with ⟨_, h2hi⟩
        have hd_le : Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ)) ≤ N₀ := by
          have h1lo := (Finset.mem_Ico.mp h1).1; have h2lo := (Finset.mem_Ico.mp h2).1; omega
        set θ : ℝ := (h : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / (X_nat : ℝ)
        have habs_θ : |θ| = (H : ℝ) * (Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ)) : ℝ) / (X_nat : ℝ) := by
          dsimp [θ]
          rw [abs_div, abs_mul, abs_of_pos hXR_pos, hH_abs]
          congr 2
          have : (n₁ : ℝ) - (n₂ : ℝ) = (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) := by push_cast; rfl
          rw [this, ← Int.cast_abs, Int.abs_eq_natAbs]; simp
        have hθ_le_half : |θ| ≤ 1 / 2 := by
          rw [habs_θ, div_le_iff₀ hXR_pos, hH_eq]
          have hdR : (Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ)) : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hd_le
          have hmul : (h.natAbs : ℝ) * (Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ)) : ℝ) ≤ (h.natAbs : ℝ) * (N₀ : ℝ) :=
            mul_le_mul_of_nonneg_left hdR (Nat.cast_nonneg _)
          have : 1 / 2 * (X_nat : ℝ) = (X_nat : ℝ) / 2 := by ring
          linarith
        have hdist_eq : distInt θ = |θ| := by
          unfold distInt
          by_cases hlt : |θ| < 1 / 2
          · have hr0 : round θ = 0 := by
              rw [round_eq]
              have h1 : θ + 1 / 2 < 1 := by linarith [(abs_lt.mp hlt).2]
              have h2 : 0 ≤ θ + 1 / 2 := by linarith [(abs_lt.mp hlt).1]
              exact Int.floor_eq_zero_iff.mpr ⟨h2, h1⟩
            rw [hr0, Int.cast_zero, sub_zero]
          · have heq : |θ| = 1 / 2 := le_antisymm hθ_le_half (not_lt.mp hlt)
            rcases eq_or_eq_neg_of_abs_eq heq with hpos | hneg
            · rw [hpos]; norm_num [round_eq]
            · rw [hneg]; norm_num [round_eq]
        have hdist_lo : (H : ℝ) * rad / (2 * (X_nat : ℝ)) < distInt θ := by
          rw [hdist_eq, habs_θ]
          have hrad2 : rad / 2 = (2 : ℝ) ^ j * ((N₀ : ℝ) / (2 * (H : ℝ))) := by
            dsimp [rad]; rw [pow_succ]; ring
          have hmul : (H : ℝ) * (rad / 2) < (H : ℝ) * (Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ)) : ℝ) :=
            mul_lt_mul_of_pos_left (by linarith) hHR_pos
          have hdiv := div_lt_div_of_pos_right hmul hXR_pos
          have hrew2 : (H : ℝ) * (rad / 2) / (X_nat : ℝ) = (H : ℝ) * rad / (2 * (X_nat : ℝ)) := by ring
          linarith
        have hdist_pos : 0 < distInt θ := lt_trans (by positivity) hdist_lo
        unfold dirichletKernelBound
        simp only [hdist_pos.ne', ↓reduceIte]
        refine (min_le_right _ _).trans ?_
        have h1 : 1 / (2 * distInt θ) ≤ 1 / (2 * ((H : ℝ) * rad / (2 * (X_nat : ℝ)))) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        refine h1.trans ?_
        have hrew : 1 / (2 * ((H : ℝ) * rad / (2 * (X_nat : ℝ)))) = (X_nat : ℝ) / ((H : ℝ) * rad) := by
          field_simp [hHR_pos.ne', hXR_pos.ne', (show 0 < rad by positivity).ne']
        rw [hrew]
        have h2eq : 2 * (X_nat : ℝ) / ((H : ℝ) * rad) = 2 * ((X_nat : ℝ) / ((H : ℝ) * rad)) := by ring
        have hnn : 0 ≤ (X_nat : ℝ) / ((H : ℝ) * rad) := by positivity
        linarith
      calc ∑ n₂ ∈ Shell j, dirichletKernelBound (X_nat / N₀) ((h : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / (X_nat : ℝ))
          ≤ ∑ _n₂ ∈ Shell j, (2 * (X_nat : ℝ) / ((H : ℝ) * rad)) := Finset.sum_le_sum hker_pt
        _ = ((Shell j).card : ℝ) * (2 * (X_nat : ℝ) / ((H : ℝ) * rad)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 * rad / ((q : ℝ) * G)) * (2 * (X_nat : ℝ) / ((H : ℝ) * rad)) :=
            mul_le_mul_of_nonneg_right hcard_j (by positivity)
        _ = 8 * ((X_nat : ℝ) / (((q * H : ℕ) : ℝ) * G)) := by
            push_cast; field_simp [hqR_pos.ne', hG_lo.ne', hHR_pos.ne', (show 0 < rad by positivity).ne']; ring
        _ ≤ 16 * ((X_nat : ℝ) / (((q * H : ℕ) : ℝ) * G)) := by
            have : 0 ≤ (X_nat : ℝ) / (((q * H : ℕ) : ℝ) * G) := by positivity
            linarith
    have htot_shells :
        ∑ n₂ ∈ (Finset.range J).biUnion Shell,
            dirichletKernelBound (X_nat / N₀) ((h : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / (X_nat : ℝ)) ≤
          (J : ℝ) * (16 * ((X_nat : ℝ) / (((q * H : ℕ) : ℝ) * G))) := by
      calc ∑ n₂ ∈ (Finset.range J).biUnion Shell,
              dirichletKernelBound (X_nat / N₀) ((h : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / (X_nat : ℝ))
          ≤ ∑ j ∈ Finset.range J, ∑ n₂ ∈ Shell j,
              dirichletKernelBound (X_nat / N₀) ((h : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / (X_nat : ℝ)) :=
            sum_biUnion_le_sum_sum _ Shell _ (fun _ => dirichletKernelBound_nonneg _ _)
        _ ≤ ∑ _j ∈ Finset.range J, (16 * ((X_nat : ℝ) / (((q * H : ℕ) : ℝ) * G))) :=
            Finset.sum_le_sum hShell_sum
        _ = (J : ℝ) * (16 * ((X_nat : ℝ) / (((q * H : ℕ) : ℝ) * G))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hcomb : ∑ n₂ ∈ S_q, dirichletKernelBound (X_nat / N₀) ((h : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / (X_nat : ℝ)) ≤
        ∑ n₂ ∈ B₀, dirichletKernelBound (X_nat / N₀) ((h : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / (X_nat : ℝ)) +
        ∑ n₂ ∈ (Finset.range J).biUnion Shell,
          dirichletKernelBound (X_nat / N₀) ((h : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / (X_nat : ℝ)) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hS_cov fun _ _ _ => dirichletKernelBound_nonneg _ _).trans ?_
      have hun := Finset.sum_union_inter (s₁ := B₀) (s₂ := (Finset.range J).biUnion Shell)
        (f := fun n₂ => dirichletKernelBound (X_nat / N₀) ((h : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / (X_nat : ℝ)))
      have hi : 0 ≤ ∑ n₂ ∈ B₀ ∩ (Finset.range J).biUnion Shell,
          dirichletKernelBound (X_nat / N₀) ((h : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / (X_nat : ℝ)) :=
        Finset.sum_nonneg fun _ _ => dirichletKernelBound_nonneg _ _
      linarith only [hun, hi]
    have hJ_le : (4 + 16 * (J : ℝ)) ≤ 64 * ((Nat.log 2 (2 * H) + 3 : ℕ) : ℝ) := by
      dsimp [J]; push_cast; linarith
    have hnn : 0 ≤ (X_nat : ℝ) / (((q * H : ℕ) : ℝ) * G) := by positivity
    calc ∑ n₂ ∈ S_q, dirichletKernelBound (X_nat / N₀) ((h : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / (X_nat : ℝ))
        ≤ 4 * ((X_nat : ℝ) / (((q * H : ℕ) : ℝ) * G)) +
          (J : ℝ) * (16 * ((X_nat : ℝ) / (((q * H : ℕ) : ℝ) * G))) := by linarith only [hcomb, hB₀_sum, htot_shells]
      _ = (4 + 16 * (J : ℝ)) * ((X_nat : ℝ) / (((q * H : ℕ) : ℝ) * G)) := by ring
      _ ≤ 64 * ((Nat.log 2 (2 * H) + 3 : ℕ) : ℝ) * ((X_nat : ℝ) / (((q * H : ℕ) : ℝ) * G)) :=
          mul_le_mul_of_nonneg_right hJ_le hnn

end SmoothMajorSingleFreq

end Maynard2019PrimesMissingDecimalDigit
