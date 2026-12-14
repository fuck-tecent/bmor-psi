import Mathlib

theorem Conjectures.Erdos.E1191DyadicCriticalLowerBound : (by
  classical
  exact ∀ count : ℝ → ℝ, Monotone count →
    ((∃ c X₀ : ℝ, 0 < c ∧ 2 ≤ X₀ ∧
        ∀ x : ℝ, X₀ ≤ x → c * Real.sqrt (x / Real.log x) ≤ count x) ↔
      (∃ c : ℝ, 0 < c ∧ ∃ j₀ : ℕ, 1 ≤ j₀ ∧
        ∀ j : ℕ, j₀ ≤ j →
          c * Real.sqrt ((2 : ℝ) ^ j / (j : ℝ)) ≤ count ((2 : ℝ) ^ j)))) := by
  intro count hmono
  have hlog2 : (1/2:ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog2' : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  constructor
  · rintro ⟨c, X₀, hc, hX₀, hcount⟩
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt X₀ (by norm_num : (1:ℝ) < 2)
    refine ⟨c, hc, max n 1, le_max_right _ _, fun j hj => ?_⟩
    have hj1 : 1 ≤ j := le_trans (le_max_right _ _) hj
    have hjn : n ≤ j := le_trans (le_max_left _ _) hj
    have hpow : X₀ ≤ (2:ℝ)^j := le_trans hn.le (pow_le_pow_right₀ (by norm_num) hjn)
    have h := hcount _ hpow
    have hjpos : (0:ℝ) < j := by exact_mod_cast hj1
    have hlogpow : Real.log ((2:ℝ)^j) = j * Real.log 2 := by rw [Real.log_pow]
    rw [hlogpow] at h
    refine le_trans ?_ h
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ hjpos (by positivity)]
    have h2 : (0:ℝ) < 2^j := by positivity
    nlinarith [mul_pos h2 hjpos]
  · rintro ⟨d, hd, j₀, hj₀, hcount⟩
    have h2j0 : (2:ℝ) ≤ 2^j₀ := by
      calc (2:ℝ) = 2^1 := by norm_num
        _ ≤ 2^j₀ := pow_le_pow_right₀ (by norm_num) hj₀
    refine ⟨d/2, (2:ℝ)^j₀, by positivity, h2j0, fun x hx => ?_⟩
    have hx2 : 2 ≤ x := le_trans h2j0 hx
    have hn1 : 2^j₀ ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    have hn0 : ⌊x⌋₊ ≠ 0 := by
      have : 1 ≤ 2^j₀ := Nat.one_le_two_pow
      omega
    have hjj0 : j₀ ≤ Nat.log 2 ⌊x⌋₊ := Nat.le_log_of_pow_le (by norm_num) hn1
    have hpj : 2^(Nat.log 2 ⌊x⌋₊) ≤ ⌊x⌋₊ := Nat.pow_log_le_self 2 hn0
    have hnj : ⌊x⌋₊ < 2^((Nat.log 2 ⌊x⌋₊).succ) := Nat.lt_pow_succ_log_self (by norm_num) _
    set j := Nat.log 2 ⌊x⌋₊ with hjdef
    have h2jx : (2:ℝ)^j ≤ x := by
      have h1 : ((2^j : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hpj
      have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      push_cast at h1
      linarith
    have hx2j : x < 2 * (2:ℝ)^j := by
      have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ ((2^(j.succ) : ℕ) : ℝ) := by exact_mod_cast hnj
      push_cast at h2
      rw [pow_succ] at h2
      linarith
    have hj1 : 1 ≤ j := le_trans hj₀ hjj0
    have hjpos : (0:ℝ) < j := by exact_mod_cast hj1
    have hlogx : (j:ℝ) * Real.log 2 ≤ Real.log x := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2jx
    have hlogxpos : 0 < Real.log x := Real.log_pos (by linarith)
    have hc := hcount j hjj0
    have hm := hmono h2jx
    refine le_trans ?_ (le_trans hc hm)
    have hj2 : (j:ℝ) ≤ 2 * Real.log x := by nlinarith
    have h2p : (0:ℝ) < 2^j := by positivity
    have key : x / Real.log x ≤ 4 * ((2:ℝ)^j / j) := by
      rw [mul_div_assoc', div_le_div_iff₀ hlogxpos hjpos]
      have h3 : x * j ≤ 2 * 2^j * j := by nlinarith
      have h4 : 2 * (2:ℝ)^j * j ≤ 2 * 2^j * (2 * Real.log x) :=
        mul_le_mul_of_nonneg_left hj2 (by positivity)
      nlinarith
    have hs : Real.sqrt (x / Real.log x) ≤ 2 * Real.sqrt ((2:ℝ)^j / j) := by
      calc Real.sqrt (x / Real.log x) ≤ Real.sqrt (4 * ((2:ℝ)^j / j)) := Real.sqrt_le_sqrt key
        _ = 2 * Real.sqrt ((2:ℝ)^j / j) := by
          rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
    nlinarith [Real.sqrt_nonneg (x / Real.log x)]
