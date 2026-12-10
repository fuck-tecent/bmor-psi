import Mathlib

/-! H-C1, MinContrShift: numerical lemmas (real-variable inequalities in `L = log x`) used in the
assembly of Proposition 5.5 at the shift.  Partly forked from
KcTargetThm26BilinearV2/Minor/Contr.lean (`R_le`, `lam_sum_le`, `rpow_of_le_log`). -/

namespace KcThm26.CM.KSC

noncomputable section

theorem R_leS {ϱ L : ℝ} (hL : 1 ≤ L) (hϱ : 0 ≤ ϱ) :
    (((2 ^ ⌊ϱ * Real.log L / Real.log 2⌋₊ : ℕ) : ℝ)) ≤ L ^ ϱ := by
  have hp : 0 < L := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : 0 ≤ ϱ * Real.log L / Real.log 2 :=
    div_nonneg (mul_nonneg hϱ (Real.log_nonneg hL)) hl2.le
  push_cast
  calc (2 : ℝ) ^ ⌊ϱ * Real.log L / Real.log 2⌋₊
      = (2 : ℝ) ^ ((⌊ϱ * Real.log L / Real.log 2⌋₊ : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ) ^ (ϱ * Real.log L / Real.log 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le ht)
    _ = L ^ ϱ := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hp]
      congr 1
      field_simp

theorem rpow_of_le_logS {L B x : ℝ} (hL : 0 < L) (hx : B * Real.log L ≤ x) (c : ℝ) (hc : 0 < c) :
    Real.exp (-x / c) ≤ L ^ (-B / c) := by
  rw [Real.rpow_def_of_pos hL]
  apply Real.exp_le_exp.mpr
  have : -x / c ≤ -(B * Real.log L) / c := div_le_div_of_nonneg_right (by linarith) hc.le
  calc -x / c ≤ -(B * Real.log L) / c := this
    _ = Real.log L * (-B / c) := by ring

/-- Facts on an admissible family: the first scale is large, the scales grow by a factor 7,
and their sum is at most twice the last one. -/
theorem fam_facts {k : ℕ} {lam : ℕ → ℝ} (hk : 1 ≤ k) (h40 : 40 ≤ lam 1)
    (h7 : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) :
    (∀ i, 1 ≤ i → i ≤ k → lam 1 ≤ lam i) ∧
    (∀ a b, 1 ≤ a → a < b → b ≤ k → 7 * lam a ≤ lam b) ∧
    ∑ j ∈ Finset.range k, lam (j + 1) ≤ 2 * lam k := by
  have hmono : ∀ i, 1 ≤ i → i ≤ k → lam 1 ≤ lam i := by
    intro i hi hik
    induction i with
    | zero => omega
    | succ i ih =>
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · simp
      · have h1 := ih hpos (by omega)
        have h2 := h7 i hpos (by omega)
        linarith
  have hseven : ∀ d a, 1 ≤ a → a + d + 1 ≤ k → 7 * lam a ≤ lam (a + d + 1) := by
    intro d
    induction d with
    | zero => intro a ha hk'; simpa using h7 a ha (by omega)
    | succ d ih =>
      intro a ha hk'
      have h1 := ih a ha (by omega)
      have h2 := h7 (a + d + 1) (by omega) (by omega)
      have h3 := hmono (a + d + 1) (by omega) (by omega)
      have : a + (d + 1) + 1 = a + d + 1 + 1 := by ring
      rw [this]
      linarith
  refine ⟨hmono, ?_, ?_⟩
  · intro a b ha hab hbk
    obtain ⟨d, rfl⟩ : ∃ d, b = a + d + 1 := ⟨b - a - 1, by omega⟩
    exact hseven d a ha hbk
  · have key : ∀ n, 1 ≤ n → n ≤ k → ∑ i ∈ Finset.range n, lam (i + 1) ≤ 2 * lam n := by
      intro n hn hnk
      induction n with
      | zero => omega
      | succ n ih =>
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · simp only [zero_add, Finset.range_one, Finset.sum_singleton]
          linarith
        · have ih' := ih hpos (by omega)
          have h7' := h7 n hpos (by omega)
          have hnn := hmono n hpos (by omega)
          rw [Finset.sum_range_succ]
          linarith
    exact key k hk le_rfl

/-- The unlinked step is absorbed: `C (L^(-A) + Y^(-1/10)) (log Y + 1) ≤ L^(-E)/3`. -/
theorem absorb_unlS {L Y Cu A E t : ℝ} (hL : 2 ≤ L) (hCu : 0 < Cu) (hA : t + 1 ≤ A) (hA0 : 0 ≤ A)
    (hYlo : L ^ (10 * A) ≤ Y) (hlog : Real.log Y + 1 ≤ L) (hK : 6 * Cu ≤ L ^ (t - E)) :
    Cu * (1 / L ^ A + Y ^ (-(1 : ℝ) / 10)) * (Real.log Y + 1) ≤ L ^ (-E) / 3 := by
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hdec := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hLpos _) hYlo
    (by norm_num : -(1 : ℝ) / 10 ≤ 0)
  rw [← Real.rpow_mul hLpos.le, show 10 * A * (-(1 : ℝ) / 10) = -A by ring] at hdec
  have hinv : 1 / L ^ A = L ^ (-A) := by rw [Real.rpow_neg hLpos.le, one_div]
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.rpow_pos_of_pos hLpos _) hYlo
  have hlogY : 0 ≤ Real.log Y + 1 := by
    have : 1 ≤ L ^ (10 * A) := Real.one_le_rpow hL1 (by linarith)
    linarith [Real.log_nonneg (le_trans this hYlo)]
  rw [hinv]
  have hpos : 0 ≤ L ^ (-A) := (Real.rpow_pos_of_pos hLpos _).le
  calc Cu * (L ^ (-A) + Y ^ (-(1 : ℝ) / 10)) * (Real.log Y + 1)
      ≤ Cu * (L ^ (-A) + L ^ (-A)) * L := by
        apply mul_le_mul _ hlog hlogY (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) hCu.le
    _ = 2 * Cu * (L ^ (-A) * L) := by ring
    _ ≤ 2 * Cu * L ^ (-t) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc L ^ (-A) * L = L ^ (-A + 1) := by rw [Real.rpow_add hLpos, Real.rpow_one]
          _ ≤ L ^ (-t) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    _ ≤ L ^ (t - E) / 3 * L ^ (-t) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hLpos _).le
        linarith
    _ = L ^ (-E) / 3 := by
        rw [div_mul_eq_mul_div, ← Real.rpow_add hLpos]
        ring_nf

theorem pow_nat_le_rpow {L ms : ℝ} (hm0 : 0 ≤ ms) (hm1 : ms + 1 ≤ L) (k : ℕ) :
    (ms + 1) ^ k ≤ L ^ (k : ℝ) := by
  rw [Real.rpow_natCast]
  exact pow_le_pow_left₀ (by linarith) hm1 k

/-- The raw saving of one step. -/
theorem raw_numS {L ms sl fs B t ϱ ιk : ℝ} {k : ℕ} (hL : 1 ≤ L)
    (hm : ms ≤ 2 * k * L ^ ϱ) (hm0 : 0 ≤ ms) (hm1 : ms + 1 ≤ L) (hsl : L ^ ιk ≤ sl)
    (hexp : ϱ - ιk ≤ -2 * t) (hfs : B * Real.log L ≤ fs) (hB : (k : ℝ) - B / 4 ≤ -2 * t) :
    ms / sl + 100 * (ms + 1) ^ k * Real.exp (-fs / 4) ≤ (2 * k + 100) * L ^ (-2 * t) := by
  have hLpos : 0 < L := by linarith
  have hp : 0 < L ^ ιk := Real.rpow_pos_of_pos hLpos _
  have h1 : ms / sl ≤ 2 * k * L ^ (-2 * t) := by
    calc ms / sl ≤ ms / L ^ ιk := div_le_div_of_nonneg_left hm0 hp hsl
      _ ≤ 2 * k * L ^ ϱ / L ^ ιk := div_le_div_of_nonneg_right hm hp.le
      _ = 2 * k * L ^ (ϱ - ιk) := by rw [Real.rpow_sub hLpos]; ring
      _ ≤ 2 * k * L ^ (-2 * t) := by
          apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hexp)
          positivity
  have h2 : 100 * (ms + 1) ^ k * Real.exp (-fs / 4) ≤ 100 * L ^ (-2 * t) := by
    have e1 := pow_nat_le_rpow hm0 hm1 k
    have e2 := rpow_of_le_logS hLpos hfs 4 (by norm_num)
    calc 100 * (ms + 1) ^ k * Real.exp (-fs / 4) ≤ 100 * L ^ (k : ℝ) * L ^ (-B / 4) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left e1 (by norm_num)) e2 (Real.exp_pos _).le
          positivity
      _ = 100 * L ^ ((k : ℝ) - B / 4) := by
          rw [mul_assoc, ← Real.rpow_add hLpos]; ring_nf
      _ ≤ 100 * L ^ (-2 * t) := by
          apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hB)
          norm_num
  have : (2 * (k : ℝ) + 100) * L ^ (-2 * t) = 2 * k * L ^ (-2 * t) + 100 * L ^ (-2 * t) := by ring
  rw [this]
  linarith

/-- The major-arc saving of one step. -/
theorem maj_numS {L Y fs A B t K2 ms : ℝ} {k : ℕ} (hL : 1 ≤ L) (hK2 : 0 ≤ K2) (hA0 : 0 ≤ A)
    (hm0 : 0 ≤ ms) (hm1 : ms + 1 ≤ L) (hfs : B * Real.log L ≤ fs)
    (hY : L ^ (B - 1) ≤ Y) (hB : 6 * A + 2 * k - (B - 1) / 5 ≤ -2 * t) (hB1 : 1 ≤ B) :
    (K2 * (L ^ A) ^ 3 * (ms + 1) ^ k * (2 * Real.exp (-fs) + Y ^ (-(1 : ℝ) / 5))) *
      (K2 * (L ^ A) ^ 3 * (ms + 1) ^ k) ≤ 3 * K2 ^ 2 * L ^ (-2 * t) := by
  have hLpos : 0 < L := by linarith
  have hQ : K2 * (L ^ A) ^ 3 * (ms + 1) ^ k ≤ K2 * L ^ (3 * A + k) := by
    have e1 : (L ^ A) ^ 3 = L ^ (3 * A) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; push_cast; ring_nf
    rw [e1, Real.rpow_add hLpos, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_nat_le_rpow hm0 hm1 k)
      (mul_nonneg hK2 (Real.rpow_pos_of_pos hLpos _).le)
  have hQ0 : 0 ≤ K2 * (L ^ A) ^ 3 * (ms + 1) ^ k := by
    have := (Real.rpow_pos_of_pos hLpos A).le
    positivity
  have hmaj : 2 * Real.exp (-fs) + Y ^ (-(1 : ℝ) / 5) ≤ 3 * L ^ (-(B - 1) / 5) := by
    have e1 := rpow_of_le_logS hLpos hfs 1 one_pos
    rw [div_one, div_one] at e1
    have e2 : L ^ (-B) ≤ L ^ (-(B - 1) / 5) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    have e3 : Y ^ (-(1 : ℝ) / 5) ≤ L ^ (-(B - 1) / 5) := by
      have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hLpos _) hY
        (by norm_num : -(1 : ℝ) / 5 ≤ 0)
      rw [← Real.rpow_mul hLpos.le] at h
      convert h using 2
      ring
    linarith
  have hmaj0 : 0 ≤ 2 * Real.exp (-fs) + Y ^ (-(1 : ℝ) / 5) := by
    have : 0 ≤ Y := le_trans (Real.rpow_pos_of_pos hLpos _).le hY
    positivity
  calc (K2 * (L ^ A) ^ 3 * (ms + 1) ^ k * (2 * Real.exp (-fs) + Y ^ (-(1 : ℝ) / 5))) *
        (K2 * (L ^ A) ^ 3 * (ms + 1) ^ k)
      ≤ (K2 * L ^ (3 * A + k) * (3 * L ^ (-(B - 1) / 5))) * (K2 * L ^ (3 * A + k)) := by
        apply mul_le_mul (mul_le_mul hQ hmaj hmaj0 (by positivity)) hQ hQ0
        have := (Real.rpow_pos_of_pos hLpos (-(B - 1) / 5)).le
        positivity
    _ = 3 * K2 ^ 2 * (L ^ (3 * A + k) * L ^ (3 * A + k) * L ^ (-(B - 1) / 5)) := by ring
    _ = 3 * K2 ^ 2 * L ^ (6 * A + 2 * k - (B - 1) / 5) := by
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
        congr 2
        ring
    _ ≤ 3 * K2 ^ 2 * L ^ (-2 * t) := by
        apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hB)
        positivity

/-- Final absorption: a bound `X ≤ (K₁/36) L^(-2t)` with `K₁ ≤ L^(t-E)` gives `X ≤ (L^(-E)/6)²`. -/
theorem fin_numS {L X E t K1 : ℝ} (hL : 1 ≤ L) (hX : X ≤ K1 / 36 * L ^ (-2 * t))
    (hK1 : K1 ≤ L ^ (t - E)) (hK1a : 1 ≤ K1) : X ≤ (L ^ (-E) / 6) ^ 2 := by
  have hLp : 0 < L := by linarith
  have h2g : K1 ≤ L ^ (t - E) * L ^ (t - E) := by nlinarith
  have e : (L ^ (-E) / 6) ^ 2 = L ^ (t - E) * L ^ (t - E) / 36 * L ^ (-2 * t) := by
    rw [← Real.rpow_add hLp, div_mul_eq_mul_div, ← Real.rpow_add hLp, div_pow, sq,
      ← Real.rpow_add hLp]
    congr 2 <;> ring
  rw [e]
  refine hX.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hLp _).le)
  linarith

end

end KcThm26.CM.KSC
