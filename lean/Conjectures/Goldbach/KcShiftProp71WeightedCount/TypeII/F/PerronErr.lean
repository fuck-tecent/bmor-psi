import Mathlib

/-! The error term of the truncated Perron formula in the proof of Corollary 6.2 (paper p. 36),
done by counting in progressions instead of divisor moments: for fixed `a` and `m` prime to `a`
the `n` with `a ∣ m n - N` and `m n` in a window of length `ℓ` number at most `ℓ/(m a) + 1`.
Windows of relative width `T^(-1/2)` around the endpoints carry the uniform bound `Λ₀` of the
truncated kernel; elsewhere the kernel error is at most `T^(-1/2)`. -/

namespace KcShiftTII.F

open Finset

/-- A set of naturals in `[A, A + ℓ]` with differences divisible by `r` has at most `ℓ/r + 1`
elements. -/
theorem card_le_of_dvd_sub (S : Finset ℕ) (r : ℕ) (hr : 0 < r) (A ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (hS : ∀ n ∈ S, A ≤ (n : ℝ) ∧ (n : ℝ) ≤ A + ℓ)
    (hd : ∀ n ∈ S, ∀ n' ∈ S, (r : ℤ) ∣ (n : ℤ) - (n' : ℤ)) :
    (S.card : ℝ) ≤ ℓ / r + 1 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rcases S.eq_empty_or_nonempty with h | hne
  · rw [h, Finset.card_empty, Nat.cast_zero]; positivity
  set n₀ := S.min' hne with hn₀
  have hn₀S : n₀ ∈ S := S.min'_mem hne
  have hle : ∀ n ∈ S, n₀ ≤ n := fun n hn => S.min'_le n hn
  have hdvd : ∀ n ∈ S, r ∣ n - n₀ := by
    intro n hn
    have e : ((n - n₀ : ℕ) : ℤ) = (n : ℤ) - n₀ := Nat.cast_sub (hle n hn)
    have h1 : (r : ℤ) ∣ ((n - n₀ : ℕ) : ℤ) := by rw [e]; exact hd n hn n₀ hn₀S
    exact Int.natCast_dvd_natCast.mp h1
  have hmap : ∀ n ∈ S, (n - n₀) / r ∈ Finset.range (⌊ℓ / r⌋₊ + 1) := by
    intro n hn
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.le_floor
    have h1 : ((n - n₀ : ℕ) : ℝ) ≤ ℓ := by
      rw [Nat.cast_sub (hle n hn)]
      have := (hS n hn).2; have := (hS n₀ hn₀S).1; linarith
    calc (((n - n₀) / r : ℕ) : ℝ) ≤ ((n - n₀ : ℕ) : ℝ) / r := Nat.cast_div_le
      _ ≤ ℓ / r := by gcongr
  have hinj : Set.InjOn (fun n => (n - n₀) / r) S := by
    intro n hn n' hn' h
    simp only at h
    have e1 := Nat.div_mul_cancel (hdvd n hn)
    have e2 := Nat.div_mul_cancel (hdvd n' hn')
    have : n - n₀ = n' - n₀ := by rw [← e1, ← e2, h]
    have := hle n hn; have := hle n' hn'
    omega
  have hc := Finset.card_le_card_of_injOn _ (fun n hn => hmap n hn) hinj
  rw [Finset.card_range] at hc
  have hfl := Nat.floor_le (div_nonneg hℓ hr'.le)
  calc (S.card : ℝ) ≤ ((⌊ℓ / r⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hc
    _ ≤ ℓ / r + 1 := by push_cast; linarith

/-- The `n` with `a ∣ m n - N` and `m n` in `[Y, Y + ℓ]`, for `m` prime to `a`. -/
theorem card_window_le (m a' : ℕ) (hm : 0 < m) (ha : 0 < a') (hcop : Nat.Coprime m a') (N : ℤ)
    (S : Finset ℕ) (Y ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (hS : ∀ n ∈ S, (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N ∧ Y ≤ ((m * n : ℕ) : ℝ) ∧
      ((m * n : ℕ) : ℝ) ≤ Y + ℓ) :
    (S.card : ℝ) ≤ ℓ / ((m : ℝ) * a') + 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h := card_le_of_dvd_sub S a' ha (Y / m) (ℓ / m) (by positivity) ?_ ?_
  · rw [div_div] at h; exact h
  · intro n hn
    obtain ⟨-, h1, h2⟩ := hS n hn
    push_cast at h1 h2
    constructor
    · rw [div_le_iff₀ hm']; linarith
    · rw [← add_div, le_div_iff₀ hm']; linarith
  · intro n hn n' hn'
    have d1 := (hS n hn).1
    have d2 := (hS n' hn').1
    have h3 : (a' : ℤ) ∣ ((n : ℤ) - n') * (m : ℤ) := by
      have := dvd_sub d1 d2
      push_cast at this
      convert this using 1; ring
    have hc : IsCoprime (a' : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
    exact hc.dvd_of_dvd_mul_right h3

/-- `|log (y/γ)| < δ₀ ≤ 1/2` gives `γ (1 - δ₀) ≤ y ≤ γ (1 + 2 δ₀)`. -/
theorem window_of_log_lt {y γ δ₀ : ℝ} (hy : 0 < y) (hγ : 0 < γ) (hδ : 0 < δ₀) (hδ2 : δ₀ ≤ 1 / 2)
    (h : |Real.log (y / γ)| < δ₀) : γ * (1 - δ₀) ≤ y ∧ y ≤ γ * (1 + 2 * δ₀) := by
  rw [abs_lt] at h
  have hyγ : 0 < y / γ := div_pos hy hγ
  constructor
  · have h1 : Real.exp (-δ₀) < y / γ := by
      rw [← Real.exp_log hyγ]; exact Real.exp_lt_exp.mpr h.1
    have h2 : 1 - δ₀ ≤ Real.exp (-δ₀) := by linarith [Real.add_one_le_exp (-δ₀)]
    have h3 := lt_of_le_of_lt h2 h1
    rw [lt_div_iff₀ hγ] at h3; linarith
  · have h1 : y / γ < Real.exp δ₀ := by
      rw [← Real.exp_log hyγ]; exact Real.exp_lt_exp.mpr h.2
    have h2 : Real.exp δ₀ ≤ 1 + 2 * δ₀ := by
      have h4 := Real.exp_bound_div_one_sub_of_interval' hδ (by linarith)
      have h3 : 1 / (1 - δ₀) ≤ 1 + 2 * δ₀ := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have h3 := lt_of_lt_of_le h1 h2
    rw [div_lt_iff₀ hγ] at h3; linarith

/-- The truncation error: at most `T^(-1/2)` away from the endpoints, at most `Λ₀` near them. -/
theorem min_le_split {T Λ₀ : ℝ} (hT : 4 ≤ T) (hΛ : 0 ≤ Λ₀) (y α β : ℝ) :
    min Λ₀ (1 / (Real.pi * T * |Real.log (y / α)|) + 1 / (Real.pi * T * |Real.log (y / β)|)) ≤
      1 / Real.sqrt T + ((if |Real.log (y / α)| < 1 / Real.sqrt T then Λ₀ else 0) +
        (if |Real.log (y / β)| < 1 / Real.sqrt T then Λ₀ else 0)) := by
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr (by linarith)
  have hδ : 0 < 1 / Real.sqrt T := by positivity
  have hm := min_le_left Λ₀ (1 / (Real.pi * T * |Real.log (y / α)|) +
    1 / (Real.pi * T * |Real.log (y / β)|))
  have i1 : 0 ≤ (if |Real.log (y / α)| < 1 / Real.sqrt T then Λ₀ else 0) := by
    split_ifs <;> linarith
  have i2 : 0 ≤ (if |Real.log (y / β)| < 1 / Real.sqrt T then Λ₀ else 0) := by
    split_ifs <;> linarith
  by_cases h1 : |Real.log (y / α)| < 1 / Real.sqrt T
  · rw [if_pos h1]; linarith
  by_cases h2 : |Real.log (y / β)| < 1 / Real.sqrt T
  · rw [if_pos h2]; linarith
  rw [if_neg h1, if_neg h2]
  push Not at h1 h2
  have hpi := Real.pi_gt_three
  have key : ∀ u : ℝ, 1 / Real.sqrt T ≤ |u| → 1 / (Real.pi * T * |u|) ≤ 1 / (2 * Real.sqrt T) := by
    intro u hu
    have hu0 : 0 < |u| := lt_of_lt_of_le hδ hu
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
    have h3 : 1 ≤ Real.sqrt T * |u| := by
      rw [div_le_iff₀ hsT] at hu; linarith
    calc 2 * Real.sqrt T ≤ Real.pi * Real.sqrt T * 1 := by nlinarith
      _ ≤ Real.pi * Real.sqrt T * (Real.sqrt T * |u|) := by
          apply mul_le_mul_of_nonneg_left h3; positivity
      _ = Real.pi * (Real.sqrt T * Real.sqrt T) * |u| := by ring
      _ = Real.pi * T * |u| := by rw [Real.mul_self_sqrt (by linarith)]
  have k1 := key _ h1
  have k2 := key _ h2
  have hm2 := min_le_right Λ₀ (1 / (Real.pi * T * |Real.log (y / α)|) +
    1 / (Real.pi * T * |Real.log (y / β)|))
  have : 1 / (2 * Real.sqrt T) + 1 / (2 * Real.sqrt T) = 1 / Real.sqrt T := by field_simp; ring
  linarith

/-- Counting `n` near one endpoint `γ`. -/
theorem card_near_le (M₁ M₂ m a' : ℕ) (hm : 0 < m) (hm2 : m ≤ 2 * M₁) (ha : 0 < a')
    (hcop : Nat.Coprime m a') (N : ℤ) (γ δ₀ : ℝ) (hγ : 0 < γ) (hδ : 0 < δ₀) (hδ2 : δ₀ ≤ 1 / 2) :
    ((((Finset.Ioc M₂ (2 * M₂)).filter (fun n => (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N)).filter
        (fun n => |Real.log (((m * n : ℕ) : ℝ) / γ)| < δ₀)).card : ℝ) ≤
      24 * ((M₁ : ℝ) * M₂) * δ₀ / ((m : ℝ) * a') + 1 := by
  set S := ((Finset.Ioc M₂ (2 * M₂)).filter (fun n => (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N)).filter
    (fun n => |Real.log (((m * n : ℕ) : ℝ) / γ)| < δ₀) with hS
  have hmem : ∀ n ∈ S, (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N ∧ γ * (1 - δ₀) ≤ ((m * n : ℕ) : ℝ) ∧
      ((m * n : ℕ) : ℝ) ≤ γ * (1 + 2 * δ₀) ∧ ((m * n : ℕ) : ℝ) ≤ 4 * ((M₁ : ℝ) * M₂) := by
    intro n hn
    rw [hS, Finset.mem_filter, Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨⟨⟨hn1, hn2⟩, hd⟩, hl⟩ := hn
    have hmn : (0 : ℝ) < ((m * n : ℕ) : ℝ) := by
      have : 0 < m * n := Nat.mul_pos hm (by omega)
      exact_mod_cast this
    obtain ⟨w1, w2⟩ := window_of_log_lt hmn hγ hδ hδ2 hl
    refine ⟨hd, w1, w2, ?_⟩
    have : m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul hm2 hn2
    have h' : ((m * n : ℕ) : ℝ) ≤ (((2 * M₁) * (2 * M₂) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h' ⊢; linarith
  by_cases hγX : γ * (1 - δ₀) ≤ 4 * ((M₁ : ℝ) * M₂)
  · have hγ8 : γ ≤ 8 * ((M₁ : ℝ) * M₂) := by nlinarith
    have hc := card_window_le m a' hm ha hcop N S (γ * (1 - δ₀)) (24 * ((M₁ : ℝ) * M₂) * δ₀)
      (by positivity) (fun n hn => by
        obtain ⟨d, w1, w2, -⟩ := hmem n hn
        refine ⟨d, w1, ?_⟩
        nlinarith)
    exact hc
  · have : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro n hn
      obtain ⟨-, w1, -, w4⟩ := hmem n hn
      exact hγX (le_trans w1 w4)
    rw [this, Finset.card_empty, Nat.cast_zero]; positivity

/-- The sum over `n` for fixed `a` and `m`. -/
theorem sum_n_le (M₁ M₂ m a' : ℕ) (hm : 0 < m) (hm2 : m ≤ 2 * M₁) (ha : 0 < a')
    (hcop : Nat.Coprime m a') (N : ℤ) (T Λ₀ : ℝ) (hT : 4 ≤ T) (hΛ : 0 ≤ Λ₀) (α β : ℝ)
    (hα : 0 < α) (hβ : 0 < β) :
    ∑ n ∈ Finset.Ioc M₂ (2 * M₂), (if (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N then
      min Λ₀ (1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / α)|) +
        1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / β)|)) else 0) ≤
      1 / Real.sqrt T * ((M₂ : ℝ) / a' + 1) +
        2 * Λ₀ * (24 * ((M₁ : ℝ) * M₂) * (1 / Real.sqrt T) / ((m : ℝ) * a') + 1) := by
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr (by linarith)
  have hδ2 : 1 / Real.sqrt T ≤ 1 / 2 := by
    have : (2 : ℝ) ≤ Real.sqrt T := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hT
    rw [div_le_div_iff₀ hsT (by norm_num)]; linarith
  set δ₀ := 1 / Real.sqrt T with hδ₀
  have hδ : 0 < δ₀ := by positivity
  set D : ℕ → Prop := fun n => (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N with hD
  set I := Finset.Ioc M₂ (2 * M₂) with hI
  have hterm : ∀ n ∈ I, (if D n then
      min Λ₀ (1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / α)|) +
        1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / β)|)) else 0) ≤
      (if D n then δ₀ else 0) +
        ((if D n ∧ |Real.log (((m * n : ℕ) : ℝ) / α)| < δ₀ then Λ₀ else 0) +
          (if D n ∧ |Real.log (((m * n : ℕ) : ℝ) / β)| < δ₀ then Λ₀ else 0)) := by
    intro n _
    by_cases hd : D n
    · rw [if_pos hd, if_pos hd]
      have := min_le_split hT hΛ (((m * n : ℕ) : ℝ)) α β
      simp only [hd, true_and]
      exact this
    · rw [if_neg hd, if_neg hd, if_neg (fun h => hd h.1), if_neg (fun h => hd h.1)]
      simp
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have e1 : ∑ n ∈ I, (if D n then δ₀ else 0) = ((I.filter D).card : ℝ) * δ₀ := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have e2 : ∀ γ : ℝ, ∑ n ∈ I, (if D n ∧ |Real.log (((m * n : ℕ) : ℝ) / γ)| < δ₀ then Λ₀ else 0) =
      (((I.filter D).filter (fun n => |Real.log (((m * n : ℕ) : ℝ) / γ)| < δ₀)).card : ℝ) * Λ₀ := by
    intro γ
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
  rw [e1, e2 α, e2 β]
  have c1 : ((I.filter D).card : ℝ) ≤ (M₂ : ℝ) / a' + 1 := by
    have hc := card_window_le m a' hm ha hcop N (I.filter D) ((m : ℝ) * M₂) ((m : ℝ) * M₂)
      (by positivity) (fun n hn => by
        rw [Finset.mem_filter, hI, Finset.mem_Ioc] at hn
        obtain ⟨⟨hn1, hn2⟩, hd⟩ := hn
        refine ⟨hd, ?_, ?_⟩
        · push_cast
          have : (M₂ : ℝ) ≤ n := by exact_mod_cast hn1.le
          exact mul_le_mul_of_nonneg_left this (by positivity)
        · push_cast
          have : (n : ℝ) ≤ 2 * M₂ := by exact_mod_cast hn2
          nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have : (m : ℝ) * M₂ / ((m : ℝ) * a') = M₂ / a' := by field_simp
    rw [this] at hc; exact hc
  have c2 := card_near_le M₁ M₂ m a' hm hm2 ha hcop N α δ₀ hα hδ hδ2
  have c3 := card_near_le M₁ M₂ m a' hm hm2 ha hcop N β δ₀ hβ hδ hδ2
  have p1 := mul_le_mul_of_nonneg_right c1 hδ.le
  have p2 := mul_le_mul_of_nonneg_right c2 hΛ
  have p3 := mul_le_mul_of_nonneg_right c3 hΛ
  nlinarith

/-- The sum over `m` and `n` for fixed `a`. -/
theorem sum_m_le (M₁ M₂ a b a' : ℕ) (hM₁ : 1 ≤ M₁) (ha : M₁ ≤ a) (hb : b ≤ 2 * M₁) (ha' : 0 < a')
    (N : ℤ) (R : Finset ℕ) (hR : R ⊆ Finset.Ioc M₂ (2 * M₂)) (T Λ₀ : ℝ) (hT : 4 ≤ T)
    (hΛ : 0 ≤ Λ₀) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ∑ m ∈ Finset.Ioc a b, ∑ n ∈ R, (if Nat.Coprime m a' ∧ (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N then
      min Λ₀ (1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / α)|) +
        1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / β)|)) else 0) ≤
      ((M₁ : ℝ) * M₂) * (1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T)) / a' +
        M₁ * (1 / Real.sqrt T + 2 * Λ₀) := by
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr (by linarith)
  have hM₁' : (0 : ℝ) < M₁ := by exact_mod_cast hM₁
  have ha'' : (0 : ℝ) < a' := by exact_mod_cast ha'
  set Bd : ℝ := 1 / Real.sqrt T * ((M₂ : ℝ) / a' + 1) +
    2 * Λ₀ * (24 * ((M₁ : ℝ) * M₂) * (1 / Real.sqrt T) / ((M₁ : ℝ) * a') + 1) with hBd
  have hBd0 : 0 ≤ Bd := by positivity
  have hg : ∀ m n : ℕ, 0 ≤ min Λ₀ (1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / α)|) +
        1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / β)|)) := by
    intro m n
    apply le_min hΛ
    have := Real.pi_pos
    positivity
  have hm : ∀ m ∈ Finset.Ioc a b, ∑ n ∈ R, (if Nat.Coprime m a' ∧
      (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N then
      min Λ₀ (1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / α)|) +
        1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / β)|)) else 0) ≤ Bd := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    by_cases hc : Nat.Coprime m a'
    · have e : ∀ n ∈ R, (if Nat.Coprime m a' ∧ (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N then
          min Λ₀ (1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / α)|) +
            1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / β)|)) else 0) =
          (if (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N then
          min Λ₀ (1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / α)|) +
            1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / β)|)) else 0) := by
        intro n _
        exact if_congr (and_iff_right hc) rfl rfl
      rw [Finset.sum_congr rfl e]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hR (fun n _ _ => by
        split_ifs
        · exact hg m n
        · exact le_rfl)) ?_
      refine le_trans (sum_n_le M₁ M₂ m a' (by omega) (by omega) ha' hc N T Λ₀ hT hΛ α β hα hβ) ?_
      rw [hBd]
      have hmM : (M₁ : ℝ) ≤ m := by exact_mod_cast (show M₁ ≤ m by omega)
      have : 24 * ((M₁ : ℝ) * M₂) * (1 / Real.sqrt T) / ((m : ℝ) * a') ≤
          24 * ((M₁ : ℝ) * M₂) * (1 / Real.sqrt T) / ((M₁ : ℝ) * a') := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hmM ha''.le
      nlinarith
    · rw [Finset.sum_eq_zero (fun n _ => by rw [if_neg (fun h => hc h.1)])]
      exact hBd0
  refine le_trans (Finset.sum_le_sum hm) ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
  have hcard : ((b - a : ℕ) : ℝ) ≤ M₁ := by exact_mod_cast (show b - a ≤ M₁ by omega)
  refine le_trans (mul_le_mul_of_nonneg_right hcard hBd0) (le_of_eq ?_)
  rw [hBd]
  field_simp
  ring

/-- The total error of the truncation. -/
theorem err_total (M₁ M₂ a b : ℕ) (hM₁ : 1 ≤ M₁) (ha : M₁ ≤ a) (hb : b ≤ 2 * M₁) (N : ℤ)
    (R A : Finset ℕ) (hR : R ⊆ Finset.Ioc M₂ (2 * M₂)) (hA : ∀ a' ∈ A, 0 < a')
    (F : (ℕ × ℕ) × ℕ → ℂ) (W : ℝ) (hW : 0 ≤ W)
    (hF : ∀ i ∈ (Finset.Ioc a b ×ˢ R) ×ˢ A, ‖F i‖ ≤
      if Nat.Coprime i.1.1 i.2 ∧ (i.2 : ℤ) ∣ ((i.1.1 * i.1.2 : ℕ) : ℤ) - N then W else 0)
    (T Λ₀ : ℝ) (hT : 4 ≤ T) (hΛ : 0 ≤ Λ₀) (α β : ℕ → ℝ) (hα : ∀ y, 0 < α y)
    (hβ : ∀ y, 0 < β y) :
    ∑ i ∈ (Finset.Ioc a b ×ˢ R) ×ˢ A, ‖F i‖ * min Λ₀
        (1 / (Real.pi * T * |Real.log (((i.1.1 * i.1.2 : ℕ) : ℝ) / α i.2)|) +
          1 / (Real.pi * T * |Real.log (((i.1.1 * i.1.2 : ℕ) : ℝ) / β i.2)|)) ≤
      W * ∑ a' ∈ A, (((M₁ : ℝ) * M₂) * (1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T)) / a' +
        M₁ * (1 / Real.sqrt T + 2 * Λ₀)) := by
  have hg : ∀ i : (ℕ × ℕ) × ℕ, 0 ≤ min Λ₀
      (1 / (Real.pi * T * |Real.log (((i.1.1 * i.1.2 : ℕ) : ℝ) / α i.2)|) +
        1 / (Real.pi * T * |Real.log (((i.1.1 * i.1.2 : ℕ) : ℝ) / β i.2)|)) := by
    intro i
    apply le_min hΛ
    have := Real.pi_pos
    positivity
  have step1 : ∑ i ∈ (Finset.Ioc a b ×ˢ R) ×ˢ A, ‖F i‖ * min Λ₀
        (1 / (Real.pi * T * |Real.log (((i.1.1 * i.1.2 : ℕ) : ℝ) / α i.2)|) +
          1 / (Real.pi * T * |Real.log (((i.1.1 * i.1.2 : ℕ) : ℝ) / β i.2)|)) ≤
      ∑ i ∈ (Finset.Ioc a b ×ˢ R) ×ˢ A, W * (if Nat.Coprime i.1.1 i.2 ∧
        (i.2 : ℤ) ∣ ((i.1.1 * i.1.2 : ℕ) : ℤ) - N then min Λ₀
        (1 / (Real.pi * T * |Real.log (((i.1.1 * i.1.2 : ℕ) : ℝ) / α i.2)|) +
          1 / (Real.pi * T * |Real.log (((i.1.1 * i.1.2 : ℕ) : ℝ) / β i.2)|)) else 0) := by
    apply Finset.sum_le_sum
    intro i hi
    have h1 := mul_le_mul_of_nonneg_right (hF i hi) (hg i)
    refine le_trans h1 (le_of_eq ?_)
    split_ifs <;> ring
  refine le_trans step1 ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hW
  rw [Finset.sum_product, Finset.sum_product]
  calc _ = ∑ m ∈ Finset.Ioc a b, ∑ a' ∈ A, ∑ n ∈ R, (if Nat.Coprime m a' ∧
        (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N then min Λ₀
        (1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / α a')|) +
          1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / β a')|)) else 0) :=
        Finset.sum_congr rfl (fun m _ => Finset.sum_comm)
    _ = ∑ a' ∈ A, ∑ m ∈ Finset.Ioc a b, ∑ n ∈ R, (if Nat.Coprime m a' ∧
        (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N then min Λ₀
        (1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / α a')|) +
          1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / β a')|)) else 0) := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum (fun a' ha' => sum_m_le M₁ M₂ a b a' hM₁ ha hb (hA a' ha') N R hR
        T Λ₀ hT hΛ (α a') (β a') (hα a') (hβ a'))

end KcShiftTII.F
