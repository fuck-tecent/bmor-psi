import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Base
import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Blk1GrhArith
import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Blk2Scales
import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Blk3Sieve
import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Blk6cGlue
import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Blk7Fourier
import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Blk8Minor
import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Blk9Major

namespace Mr2016

open Real Finset

/-! ## Identification of the axiomatized `mu`, `lam` with Moebius and Liouville -/

theorem ident_mu (mu : ℕ → ℝ) (h0 : mu 0 = 0) (h1 : mu 1 = 1)
    (hmul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → mu (a * b) = mu a * mu b)
    (hpp : ∀ p r : ℕ, p.Prime → (r = 1 → mu (p ^ r) = -1) ∧ (2 ≤ r → mu (p ^ r) = 0)) :
    ∀ n, mu n = muR n := by
  let F : ArithmeticFunction ℝ := ⟨mu, h0⟩
  have hFapp : ∀ n, F n = mu n := fun n => rfl
  have hF : F.IsMultiplicative := by
    refine ⟨by rw [hFapp]; exact h1, ?_⟩
    intro m n hmn
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      have hn : n = 1 := (Nat.coprime_zero_left n).mp hmn
      subst hn
      simp [hFapp, h0]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have hm' : m = 1 := (Nat.coprime_zero_right m).mp hmn
      subst hm'
      simp [hFapp, h0]
    rw [hFapp, hFapp, hFapp]
    exact hmul m n hm hn hmn
  have hG : ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) :
      ArithmeticFunction ℝ).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_moebius.intCast
  have heq : F = ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers F hF _ hG]
    intro p i hp
    rw [hFapp, ArithmeticFunction.intCoe_apply]
    rcases Nat.lt_or_ge i 2 with hi | hi
    · interval_cases i
      · simp [h1]
      · rw [(hpp p 1 hp).1 rfl, ArithmeticFunction.moebius_apply_prime_pow hp (by norm_num)]
        simp
    · rw [(hpp p i hp).2 hi, ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
      have : i ≠ 1 := by omega
      simp [this]
  intro n
  have h := congrArg (fun G : ArithmeticFunction ℝ => G n) heq
  simp only [hFapp, ArithmeticFunction.intCoe_apply] at h
  rw [h]
  rfl

theorem ident_lam (lam : ℕ → ℝ) (h0 : lam 0 = 0) (h1 : lam 1 = 1)
    (hmul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → lam (a * b) = lam a * lam b)
    (hp : ∀ p : ℕ, p.Prime → lam p = -1) :
    ∀ n, lam n = lamR n := by
  let F : ArithmeticFunction ℝ := ⟨lam, h0⟩
  have hFapp : ∀ n, F n = lam n := fun n => rfl
  have hF : F.IsMultiplicative := by
    refine ⟨by rw [hFapp]; exact h1, ?_⟩
    intro m n hmn
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp [hFapp, h0]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp [hFapp, h0]
    rw [hFapp, hFapp, hFapp]
    exact hmul m n hm hn
  have hG : ((ArithmeticFunction.liouville : ArithmeticFunction ℤ) :
      ArithmeticFunction ℝ).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_liouville.intCast
  have hpow : ∀ p : ℕ, p.Prime → ∀ i : ℕ, lam (p ^ i) = (-1) ^ i := by
    intro p hpr i
    induction i with
    | zero => simpa using h1
    | succ i ih =>
      rw [pow_succ, hmul _ _ (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hpr.ne_zero))
        hpr.one_lt.le, ih, hp p hpr, pow_succ]
  have heq : F = ((ArithmeticFunction.liouville : ArithmeticFunction ℤ) :
      ArithmeticFunction ℝ) := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers F hF _ hG]
    intro p i hpr
    rw [hFapp, ArithmeticFunction.intCoe_apply, hpow p hpr i,
      ArithmeticFunction.liouville_apply (pow_ne_zero _ hpr.ne_zero),
      ArithmeticFunction.cardFactors_apply_prime_pow hpr]
    push_cast
    ring
  intro n
  have h := congrArg (fun G : ArithmeticFunction ℝ => G n) heq
  simp only [hFapp, ArithmeticFunction.intCoe_apply] at h
  rw [h]
  rfl

/-! ## Elementary bounds -/

theorem abs_muR_le_one (n : ℕ) : |muR n| ≤ 1 := by
  unfold muR
  rcases ArithmeticFunction.abs_moebius_le_one (n := n) with h
  exact_mod_cast h

theorem abs_lamR_le_one (n : ℕ) : |lamR n| ≤ 1 := by
  unfold lamR
  by_cases hn : n = 0
  · subst hn; simp
  · rw [ArithmeticFunction.liouville_apply hn]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]

theorem mrInd_mem (P₁ Q₁ Y : ℝ) (n : ℕ) : 0 ≤ mrInd P₁ Q₁ Y n ∧ mrInd P₁ Q₁ Y n ≤ 1 := by
  unfold mrInd
  split_ifs <;> norm_num

theorem dlt_nonneg {H : ℝ} (hH : 10 ≤ H) : 0 ≤ dlt H := by
  unfold dlt
  have hlog : 1 ≤ Real.log H := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  exact div_nonneg (Real.log_nonneg hlog) (by linarith)

/-- `∑_{n ∈ (x, x+m]} g n = ∑_{k < m} g (x + 1 + k)`. -/
theorem sum_Ioc_window (g : ℕ → ℝ) (x m : ℕ) :
    ∑ n ∈ Finset.Ioc x (x + m), g n = ∑ k ∈ Finset.range m, g (x + 1 + k) := by
  have hI : Finset.Ioc x (x + m) = Finset.Ico (x + 1) (x + 1 + m) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [hI, Finset.sum_Ico_eq_sum_range]
  have hm : x + 1 + m - (x + 1) = m := by omega
  rw [hm]

/-- Each `n` lies in at most `m` windows `(x, x + m]`. -/
theorem window_double_count (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (a b m : ℕ) :
    ∑ x ∈ Finset.Icc a b, ∑ n ∈ Finset.Ioc x (x + m), g n ≤
      (m : ℝ) * ∑ n ∈ Finset.Ioc a (b + m), g n := by
  simp_rw [sum_Ioc_window]
  rw [Finset.sum_comm]
  calc ∑ k ∈ Finset.range m, ∑ x ∈ Finset.Icc a b, g (x + 1 + k)
      ≤ ∑ _k ∈ Finset.range m, ∑ n ∈ Finset.Ioc a (b + m), g n := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_range] at hk
        have hmap : ∑ x ∈ Finset.Icc a b, g (x + 1 + k) =
            ∑ n ∈ (Finset.Icc a b).map (addRightEmbedding (1 + k)), g n := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp [add_assoc]
        rw [hmap]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          simp only [Finset.mem_map, Finset.mem_Icc, addRightEmbedding_apply] at hn
          obtain ⟨x, ⟨_, hx2⟩, rfl⟩ := hn
          simp only [Finset.mem_Ioc]
          omega
        · intro n _ _
          exact hg n
    _ = (m : ℝ) * ∑ n ∈ Finset.Ioc a (b + m), g n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ## Part 1: deterministic split into short-minus-long, long average and `S^c` -/

theorem part1_det (X h : ℝ) (ind : ℕ → ℝ) (h₂ : ℕ) (A Dsum Sc : ℝ)
    (hX : 1 ≤ X) (hh : 1 ≤ h) (hind : ∀ n, 0 ≤ ind n ∧ ind n ≤ 1)
    (hh₂ : 1 ≤ h₂) (hh₂N : h₂ ≤ ⌊X⌋₊) (hmh₂ : ⌊h⌋₊ ≤ h₂)
    (hA : ∀ x ∈ Finset.Icc ⌊X⌋₊ (2 * ⌊X⌋₊ - 1), |∑ n ∈ Finset.Ioc x (x + h₂), muR n| ≤ A)
    (hD : (1 / (⌊X⌋₊ : ℝ)) * ∑ x ∈ Finset.Icc ⌊X⌋₊ (2 * ⌊X⌋₊),
        (shortLongR (fun n => ind n * muR n) x ⌊h⌋₊ h₂) ^ 2 ≤ Dsum)
    (hSc : ∑ n ∈ Finset.Ioc ⌊X⌋₊ (3 * ⌊X⌋₊), (1 - ind n) ≤ Sc) :
    p1Sum muR X h ≤ 3 * (Dsum + 2 * (A / h₂) ^ 2 + 3 * Sc / X) := by
  set N := ⌊X⌋₊ with hNdef
  set m := ⌊h⌋₊ with hmdef
  have hN1 : 1 ≤ N := by rw [hNdef]; exact Nat.one_le_floor_iff _ |>.mpr hX
  have hm1 : 1 ≤ m := by rw [hmdef]; exact Nat.one_le_floor_iff _ |>.mpr hh
  have hNX : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hmh : (m : ℝ) ≤ h := Nat.floor_le (by linarith)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hh₂pos : (0 : ℝ) < h₂ := by exact_mod_cast hh₂
  have hXpos : (0 : ℝ) < X := by linarith
  -- the complement weight
  set g : ℕ → ℝ := fun n => 1 - ind n with hgdef
  have hg0 : ∀ n, 0 ≤ g n := fun n => by simp only [hgdef]; linarith [(hind n).2]
  have hg1 : ∀ n, g n ≤ 1 := fun n => by simp only [hgdef]; linarith [(hind n).1]
  have hSc0 : 0 ≤ Sc := le_trans (Finset.sum_nonneg fun n _ => hg0 n) hSc
  -- window bounds for the complement weight
  have hwin : ∀ (x k : ℕ), ∑ n ∈ Finset.Ioc x (x + k), g n ≤ k := by
    intro x k
    calc ∑ n ∈ Finset.Ioc x (x + k), g n ≤ ∑ _n ∈ Finset.Ioc x (x + k), (1 : ℝ) :=
          Finset.sum_le_sum fun n _ => hg1 n
      _ = k := by simp
  -- pointwise decomposition
  have hpt : ∀ x ∈ Finset.Icc N (2 * N - 1),
      ((1 / h) * |∑ n ∈ Finset.Icc (x + 1) (x + m), muR n|) ^ 2 ≤
        3 * ((shortLongR (fun n => ind n * muR n) x m h₂) ^ 2 +
          (2 * (A / h₂) ^ 2 + 2 * ((∑ n ∈ Finset.Ioc x (x + h₂), g n) / h₂)) +
          (∑ n ∈ Finset.Ioc x (x + m), g n) / m) := by
    intro x hx
    have hIcc : Finset.Icc (x + 1) (x + m) = Finset.Ioc x (x + m) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [hIcc]
    set D := shortLongR (fun n => ind n * muR n) x m h₂ with hDdef
    set L := (∑ n ∈ Finset.Ioc x (x + h₂), ind n * muR n) / h₂ with hLdef
    set E := (∑ n ∈ Finset.Ioc x (x + m), g n * muR n) / m with hEdef
    set e := (∑ n ∈ Finset.Ioc x (x + m), g n) / m with hedef
    set β := (∑ n ∈ Finset.Ioc x (x + h₂), g n) / h₂ with hβdef
    have hsplit : (∑ n ∈ Finset.Ioc x (x + m), muR n) / m = D + L + E := by
      have h1 : ∑ n ∈ Finset.Ioc x (x + m), muR n =
          ∑ n ∈ Finset.Ioc x (x + m), ind n * muR n + ∑ n ∈ Finset.Ioc x (x + m), g n * muR n := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [hgdef]; ring
      rw [hDdef, hLdef, hEdef, shortLongR, h1]
      field_simp
      ring
    have hE : |E| ≤ e := by
      rw [hEdef, hedef, abs_div, abs_of_pos hmpos]
      apply div_le_div_of_nonneg_right _ hmpos.le
      calc |∑ n ∈ Finset.Ioc x (x + m), g n * muR n|
          ≤ ∑ n ∈ Finset.Ioc x (x + m), |g n * muR n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Ioc x (x + m), g n := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [abs_mul, abs_of_nonneg (hg0 n)]
          calc g n * |muR n| ≤ g n * 1 :=
                mul_le_mul_of_nonneg_left (abs_muR_le_one n) (hg0 n)
            _ = g n := mul_one _
    have he1 : e ≤ 1 := by
      rw [hedef, div_le_one hmpos]
      exact hwin x m
    have he0 : 0 ≤ e := div_nonneg (Finset.sum_nonneg fun n _ => hg0 n) hmpos.le
    have hβ1 : β ≤ 1 := by
      rw [hβdef, div_le_one hh₂pos]
      exact hwin x h₂
    have hβ0 : 0 ≤ β := div_nonneg (Finset.sum_nonneg fun n _ => hg0 n) hh₂pos.le
    have hL : |L| ≤ A / h₂ + β := by
      have h1 : ∑ n ∈ Finset.Ioc x (x + h₂), ind n * muR n =
          ∑ n ∈ Finset.Ioc x (x + h₂), muR n - ∑ n ∈ Finset.Ioc x (x + h₂), g n * muR n := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [hgdef]; ring
      have h2 : |∑ n ∈ Finset.Ioc x (x + h₂), g n * muR n| ≤ ∑ n ∈ Finset.Ioc x (x + h₂), g n := by
        calc |∑ n ∈ Finset.Ioc x (x + h₂), g n * muR n|
            ≤ ∑ n ∈ Finset.Ioc x (x + h₂), |g n * muR n| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ n ∈ Finset.Ioc x (x + h₂), g n := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [abs_mul, abs_of_nonneg (hg0 n)]
            calc g n * |muR n| ≤ g n * 1 :=
                  mul_le_mul_of_nonneg_left (abs_muR_le_one n) (hg0 n)
              _ = g n := mul_one _
      rw [hLdef, h1, abs_div, abs_of_pos hh₂pos, hβdef, ← add_div]
      apply div_le_div_of_nonneg_right _ hh₂pos.le
      calc |∑ n ∈ Finset.Ioc x (x + h₂), muR n - ∑ n ∈ Finset.Ioc x (x + h₂), g n * muR n|
          ≤ |∑ n ∈ Finset.Ioc x (x + h₂), muR n| +
              |∑ n ∈ Finset.Ioc x (x + h₂), g n * muR n| := abs_sub _ _
        _ ≤ A + ∑ n ∈ Finset.Ioc x (x + h₂), g n := add_le_add (hA x hx) h2
    have hA0 : 0 ≤ A := le_trans (abs_nonneg _) (hA x hx)
    have hsq1 : ((1 / h) * |∑ n ∈ Finset.Ioc x (x + m), muR n|) ^ 2 ≤
        ((∑ n ∈ Finset.Ioc x (x + m), muR n) / m) ^ 2 := by
      rw [← sq_abs ((∑ n ∈ Finset.Ioc x (x + m), muR n) / m), abs_div, abs_of_pos hmpos]
      apply pow_le_pow_left₀ (by positivity)
      have hcoef : 1 / h ≤ 1 / (m : ℝ) := one_div_le_one_div_of_le hmpos hmh
      calc (1 / h) * |∑ n ∈ Finset.Ioc x (x + m), muR n|
          ≤ (1 / (m : ℝ)) * |∑ n ∈ Finset.Ioc x (x + m), muR n| :=
            mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
        _ = |∑ n ∈ Finset.Ioc x (x + m), muR n| / m := by ring
    rw [hsplit] at hsq1
    have hLsq : L ^ 2 ≤ 2 * (A / h₂) ^ 2 + 2 * β := by
      have := sq_abs L
      have hL0 : 0 ≤ |L| := abs_nonneg _
      have hAh : 0 ≤ A / h₂ := div_nonneg hA0 hh₂pos.le
      nlinarith [hL, hβ1, hβ0, sq_nonneg (A / h₂ - β)]
    have hEsq : E ^ 2 ≤ e := by
      have := sq_abs E
      nlinarith [hE, he1, he0, abs_nonneg E]
    nlinarith [sq_nonneg (D - L), sq_nonneg (D - E), sq_nonneg (L - E), hsq1, hLsq, hEsq]
  -- sum the pointwise bound
  have hsubset : Finset.Icc N (2 * N - 1) ⊆ Finset.Icc N (2 * N) := by
    intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
  have hcard : ((Finset.Icc N (2 * N - 1)).card : ℝ) ≤ X := by
    rw [Nat.card_Icc]
    have : 2 * N - 1 + 1 - N = N := by omega
    rw [this]
    exact hNX
  have hD' : ∑ x ∈ Finset.Icc N (2 * N - 1), (shortLongR (fun n => ind n * muR n) x m h₂) ^ 2 ≤
      X * Dsum := by
    have h1 : ∑ x ∈ Finset.Icc N (2 * N - 1), (shortLongR (fun n => ind n * muR n) x m h₂) ^ 2 ≤
        ∑ x ∈ Finset.Icc N (2 * N), (shortLongR (fun n => ind n * muR n) x m h₂) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset fun x _ _ => sq_nonneg _
    have h2 : ∑ x ∈ Finset.Icc N (2 * N), (shortLongR (fun n => ind n * muR n) x m h₂) ^ 2 ≤
        N * Dsum := by
      have := hD
      rw [one_div, inv_mul_le_iff₀ hNpos] at this
      exact this
    have hDs : 0 ≤ Dsum := le_trans (mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ =>
      sq_nonneg _)) hD
    nlinarith
  have hβsum : ∑ x ∈ Finset.Icc N (2 * N - 1), (∑ n ∈ Finset.Ioc x (x + h₂), g n) / h₂ ≤ Sc := by
    rw [← Finset.sum_div, div_le_iff₀ hh₂pos]
    calc ∑ x ∈ Finset.Icc N (2 * N - 1), ∑ n ∈ Finset.Ioc x (x + h₂), g n
        ≤ (h₂ : ℝ) * ∑ n ∈ Finset.Ioc N (2 * N - 1 + h₂), g n := window_double_count g hg0 _ _ _
      _ ≤ (h₂ : ℝ) * Sc := by
        apply mul_le_mul_of_nonneg_left _ hh₂pos.le
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => hg0 n) hSc
        intro n hn
        simp only [Finset.mem_Ioc] at hn ⊢
        omega
      _ = Sc * h₂ := by ring
  have hesum : ∑ x ∈ Finset.Icc N (2 * N - 1), (∑ n ∈ Finset.Ioc x (x + m), g n) / m ≤ Sc := by
    rw [← Finset.sum_div, div_le_iff₀ hmpos]
    calc ∑ x ∈ Finset.Icc N (2 * N - 1), ∑ n ∈ Finset.Ioc x (x + m), g n
        ≤ (m : ℝ) * ∑ n ∈ Finset.Ioc N (2 * N - 1 + m), g n := window_double_count g hg0 _ _ _
      _ ≤ (m : ℝ) * Sc := by
        apply mul_le_mul_of_nonneg_left _ hmpos.le
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => hg0 n) hSc
        intro n hn
        simp only [Finset.mem_Ioc] at hn ⊢
        omega
      _ = Sc * m := by ring
  have hconst : ∑ _x ∈ Finset.Icc N (2 * N - 1), 2 * (A / h₂) ^ 2 ≤ X * (2 * (A / h₂) ^ 2) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  unfold p1Sum
  rw [← hNdef, ← hmdef]
  calc (1 / X) * ∑ x ∈ Finset.Icc N (2 * N - 1),
        ((1 / h) * |∑ n ∈ Finset.Icc (x + 1) (x + m), muR n|) ^ 2
      ≤ (1 / X) * ∑ x ∈ Finset.Icc N (2 * N - 1),
          3 * ((shortLongR (fun n => ind n * muR n) x m h₂) ^ 2 +
            (2 * (A / h₂) ^ 2 + 2 * ((∑ n ∈ Finset.Ioc x (x + h₂), g n) / h₂)) +
            (∑ n ∈ Finset.Ioc x (x + m), g n) / m) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
    _ = (3 / X) * (∑ x ∈ Finset.Icc N (2 * N - 1),
            (shortLongR (fun n => ind n * muR n) x m h₂) ^ 2 +
          (∑ _x ∈ Finset.Icc N (2 * N - 1), 2 * (A / h₂) ^ 2 +
            2 * ∑ x ∈ Finset.Icc N (2 * N - 1), (∑ n ∈ Finset.Ioc x (x + h₂), g n) / h₂) +
          ∑ x ∈ Finset.Icc N (2 * N - 1), (∑ n ∈ Finset.Ioc x (x + m), g n) / m) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
    _ ≤ (3 / X) * (X * Dsum + (X * (2 * (A / h₂) ^ 2) + 2 * Sc) + Sc) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [hD', hconst, hβsum, hesum]
    _ = 3 * (Dsum + 2 * (A / h₂) ^ 2 + 3 * Sc / X) := by
        field_simp
        ring

/-! ## Part 1: asymptotic wiring (all powers of `X` are written as powers of `v = X^(1/200)`) -/

theorem rpow_k200 {X : ℝ} (hX : 0 ≤ X) (k : ℕ) (r : ℝ) (hr : r = (k : ℝ) / 200) :
    X ^ r = (X ^ (1 / 200 : ℝ)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hX, hr]
  congr 1
  ring

theorem v_ge {X K : ℝ} (hK : 0 ≤ K) (hX : K ^ 200 ≤ X) : K ≤ X ^ (1 / 200 : ℝ) := by
  have h1 : (K ^ 200) ^ (1 / 200 : ℝ) = K := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK]
    norm_num
  calc K = (K ^ 200) ^ (1 / 200 : ℝ) := h1.symm
    _ ≤ X ^ (1 / 200 : ℝ) := Real.rpow_le_rpow (by positivity) hX (by norm_num)

theorem pow_ge_self_of_one_le {v : ℝ} (hv : 1 ≤ v) (k : ℕ) (hk : 1 ≤ k) : v ≤ v ^ k := by
  calc v = v ^ 1 := (pow_one v).symm
    _ ≤ v ^ k := pow_le_pow_right₀ hv hk

set_option maxRecDepth 20000 in
theorem part1_core (hGRH : GRH) :
    ∀ ε : ℝ, 0 < ε → ∃ H₀ X₀ : ℝ, 4 ≤ H₀ ∧ 1 ≤ X₀ ∧ ∀ X h : ℝ, X₀ ≤ X → H₀ ≤ h →
      h ≤ X ^ (51 / 100 : ℝ) → p1Sum muR X h ≤ ε := by
  intro ε hε
  obtain ⟨C₁, hC₁, hM, -⟩ := grh_mertens hGRH
  obtain ⟨P₀, Y₀, C₅, -, hC₅, hSL⟩ := shortLong_mu hGRH
  obtain ⟨Cs, hCs, hsv⟩ := sieve_mrSet
  obtain ⟨Y₁, -, hT0⟩ := mrT0_bounds
  obtain ⟨ε₁, hε₁def⟩ : ∃ ε₁ : ℝ, ε₁ = ε / (27 * (C₅ + Cs + 1)) := ⟨_, rfl⟩
  have hε₁ : 0 < ε₁ := by rw [hε₁def]; positivity
  obtain ⟨H₀, X₀', hH₀, hX₀', hpar⟩ := s1_params P₀ ε₁ hε₁
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 4 + 1152 * C₁ ^ 2 / ε₁ := ⟨_, rfl⟩
  have hK4 : 4 ≤ K := by
    have : 0 ≤ 1152 * C₁ ^ 2 / ε₁ := by positivity
    rw [hKdef]; linarith
  refine ⟨H₀, max (max X₀' (max Y₀ Y₁)) (max (K ^ 200) (Real.exp (1 / ε₁ + 2))), hH₀,
    le_trans hX₀' (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro X h hX hh hhX
  have hXX₀' : X₀' ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXY₀ : Y₀ ≤ X :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hX
  have hXY₁ : Y₁ ≤ X :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hX
  have hXK : K ^ 200 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXe : Real.exp (1 / ε₁ + 2) ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hX1 : 1 ≤ X := le_trans hX₀' hXX₀'
  have hX0 : 0 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  obtain ⟨hP₀1, hP10, hPQ, hlog800, htwo, hQm, hPε, hratio⟩ := hpar X h hXX₀' hh hhX
  have hPe : Real.exp 1 ≤ s1P h :=
    le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) hP10
  obtain ⟨hT0lo, hT0hi⟩ := hT0 (s1P h) (s1Q h X) X hXY₁ hPe hPQ htwo
  obtain ⟨v, hvdef⟩ : ∃ v : ℝ, v = X ^ (1 / 200 : ℝ) := ⟨_, rfl⟩
  have hvK : K ≤ v := by rw [hvdef]; exact v_ge (by linarith) hXK
  have hv4 : 4 ≤ v := le_trans hK4 hvK
  have hv1 : 1 ≤ v := by linarith
  have hXv : X = v ^ 200 := by
    rw [hvdef, ← rpow_k200 hX0 200 1 (by norm_num), Real.rpow_one]
  -- the threshold frequency `T₀`
  have hlogX : 1 / ε₁ + 2 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]; exact hXe
  have hinv0 : 0 < 1 / ε₁ := by positivity
  have hlogX1 : 1 ≤ Real.log X := by linarith
  have hT0ge : 1 / ε₁ ≤ mrT0 (s1P h) (s1Q h X) X := by
    have h20 : Real.log X ≤ Real.log X ^ 20 := pow_ge_self_of_one_le hlogX1 20 (by norm_num)
    linarith
  have hT01 : 1 ≤ mrT0 (s1P h) (s1Q h X) X := by
    have : 1 ≤ Real.log X ^ 20 := one_le_pow₀ hlogX1
    linarith
  have hT0pos : 0 < mrT0 (s1P h) (s1Q h X) X := by linarith
  have hinvT0 : 1 / mrT0 (s1P h) (s1Q h X) X ≤ ε₁ := by
    rw [div_le_iff₀ hT0pos]
    have h1 := mul_le_mul_of_nonneg_left hT0ge hε₁.le
    rw [mul_one_div_cancel hε₁.ne'] at h1
    linarith
  have hT0v : mrT0 (s1P h) (s1Q h X) X ≤ v ^ 2 := by
    rw [hvdef, ← rpow_k200 hX0 2 (1 / 100) (by norm_num)]; exact hT0hi
  have hT03 : mrT0 (s1P h) (s1Q h X) X ^ 3 ≤ v ^ 6 := by
    calc mrT0 (s1P h) (s1Q h X) X ^ 3 ≤ (v ^ 2) ^ 3 := pow_le_pow_left₀ hT0pos.le hT0v 3
      _ = v ^ 6 := by ring
  have hT03pos : 0 < mrT0 (s1P h) (s1Q h X) X ^ 3 := by positivity
  -- `N = ⌊X⌋` and the long length `h₂ = ⌊N / T₀³⌋`
  have hNX : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX0
  have hX2 : 2 ≤ X := by
    have := pow_ge_self_of_one_le hv1 200 (by norm_num)
    rw [hXv]; linarith only [this, hv4]
  have hN2 : X / 2 ≤ (⌊X⌋₊ : ℝ) := by
    have := Nat.sub_one_lt_floor X
    linarith only [this, hX2]
  have hNT : v ^ 194 / 2 ≤ (⌊X⌋₊ : ℝ) / mrT0 (s1P h) (s1Q h X) X ^ 3 := by
    rw [le_div_iff₀ hT03pos]
    calc v ^ 194 / 2 * mrT0 (s1P h) (s1Q h X) X ^ 3 ≤ v ^ 194 / 2 * v ^ 6 := by
          apply mul_le_mul_of_nonneg_left hT03; positivity
      _ = v ^ 200 / 2 := by ring
      _ = X / 2 := by rw [hXv]
      _ ≤ (⌊X⌋₊ : ℝ) := hN2
  have hhv : h ≤ v ^ 102 := by
    rw [hvdef, ← rpow_k200 hX0 102 (51 / 100) (by norm_num)]; exact hhX
  have hv92 : 4 ≤ v ^ 92 := le_trans hv4 (pow_ge_self_of_one_le hv1 92 (by norm_num))
  have hhN : h ≤ (⌊X⌋₊ : ℝ) / mrT0 (s1P h) (s1Q h X) X ^ 3 := by
    have h1 : v ^ 102 ≤ v ^ 194 / 2 := by
      have h102 : 0 ≤ v ^ 102 := by positivity
      have e : v ^ 194 = v ^ 102 * v ^ 92 := by ring
      rw [e]; nlinarith
    linarith
  have hmh₂ : ⌊h⌋₊ ≤ ⌊(⌊X⌋₊ : ℝ) / mrT0 (s1P h) (s1Q h X) X ^ 3⌋₊ := Nat.floor_mono hhN
  have hh1 : 1 ≤ h := by linarith
  have hm1 : 1 ≤ ⌊h⌋₊ := (Nat.one_le_floor_iff _).mpr hh1
  have hh₂1 : 1 ≤ ⌊(⌊X⌋₊ : ℝ) / mrT0 (s1P h) (s1Q h X) X ^ 3⌋₊ := le_trans hm1 hmh₂
  have hh₂N : ⌊(⌊X⌋₊ : ℝ) / mrT0 (s1P h) (s1Q h X) X ^ 3⌋₊ ≤ ⌊X⌋₊ := by
    have h1 : (⌊X⌋₊ : ℝ) / mrT0 (s1P h) (s1Q h X) X ^ 3 ≤ (⌊X⌋₊ : ℝ) :=
      div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hT01)
    calc ⌊(⌊X⌋₊ : ℝ) / mrT0 (s1P h) (s1Q h X) X ^ 3⌋₊ ≤ ⌊(⌊X⌋₊ : ℝ)⌋₊ := Nat.floor_mono h1
      _ = ⌊X⌋₊ := Nat.floor_natCast _
  -- the GRH bound for the long averages of mu
  have hA : ∀ x ∈ Finset.Icc ⌊X⌋₊ (2 * ⌊X⌋₊ - 1),
      |∑ n ∈ Finset.Ioc x (x + ⌊(⌊X⌋₊ : ℝ) / mrT0 (s1P h) (s1Q h X) X ^ 3⌋₊), muR n| ≤
        2 * C₁ * (3 * X) ^ (101 / 200 : ℝ) := by
    intro x hx
    simp only [Finset.mem_Icc] at hx
    set h₂ := ⌊(⌊X⌋₊ : ℝ) / mrT0 (s1P h) (s1Q h X) X ^ 3⌋₊ with hh₂def
    have hsplit : ∑ n ∈ Finset.Ioc x (x + h₂), muR n =
        ∑ n ∈ Finset.Icc 1 (x + h₂), muR n - ∑ n ∈ Finset.Icc 1 x, muR n := by
      have e1 : Finset.Icc 1 (x + h₂) = Finset.Ioc 0 (x + h₂) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
      have e2 : Finset.Icc 1 x = Finset.Ioc 0 x := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
      rw [e1, e2, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le x) (Nat.le_add_right x h₂)]
      ring
    have hb : ∀ y : ℕ, y ≤ 3 * ⌊X⌋₊ →
        |∑ n ∈ Finset.Icc 1 y, muR n| ≤ C₁ * (3 * X) ^ (101 / 200 : ℝ) := by
      intro y hy
      have h1 := hM (y : ℝ) (Nat.cast_nonneg y)
      rw [Nat.floor_natCast] at h1
      refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ hC₁.le)
      apply Real.rpow_le_rpow (Nat.cast_nonneg y) _ (by norm_num)
      have : (y : ℝ) ≤ 3 * (⌊X⌋₊ : ℝ) := by exact_mod_cast hy
      linarith
    rw [hsplit]
    calc |∑ n ∈ Finset.Icc 1 (x + h₂), muR n - ∑ n ∈ Finset.Icc 1 x, muR n|
        ≤ |∑ n ∈ Finset.Icc 1 (x + h₂), muR n| + |∑ n ∈ Finset.Icc 1 x, muR n| := abs_sub _ _
      _ ≤ C₁ * (3 * X) ^ (101 / 200 : ℝ) + C₁ * (3 * X) ^ (101 / 200 : ℝ) := by
          gcongr
          · exact hb _ (by omega)
          · exact hb _ (by omega)
      _ = 2 * C₁ * (3 * X) ^ (101 / 200 : ℝ) := by ring
  -- the short-minus-long term
  have hZlo : X ^ (1 / 2 : ℝ) ≤ (⌊X⌋₊ : ℝ) := by
    rw [rpow_k200 hX0 100 (1 / 2) (by norm_num), ← hvdef]
    have h1 : v ^ 100 ≤ X / 2 := by
      rw [hXv]
      have hv100 : 2 ≤ v ^ 100 := le_trans (by linarith) (pow_ge_self_of_one_le hv1 100 (by norm_num))
      have h100 : 0 ≤ v ^ 100 := by positivity
      have e : v ^ 200 = v ^ 100 * v ^ 100 := by ring
      rw [e]; nlinarith only [hv100, h100]
    linarith only [h1, hN2]
  have hZhi : (⌊X⌋₊ : ℝ) ≤ 3 * X := by linarith
  have hD := hSL X (s1P h) (s1Q h X) hXY₀ hP₀1 hPQ hlog800 htwo ⌊X⌋₊ ⌊h⌋₊ hZlo hZhi hQm hmh₂
  have hD' := le_trans hD (mul_le_mul_of_nonneg_left (add_le_add hPε hinvT0) hC₅.le)
  -- the complement of the MR set
  have hT40 : mrT0 (s1P h) (s1Q h X) X ^ 40 ≤ 3 * X := by
    calc mrT0 (s1P h) (s1Q h X) X ^ 40 ≤ (v ^ 2) ^ 40 := pow_le_pow_left₀ hT0pos.le hT0v 40
      _ = v ^ 80 := by ring
      _ ≤ v ^ 200 := pow_le_pow_right₀ hv1 (by norm_num)
      _ = X := hXv.symm
      _ ≤ 3 * X := by linarith
  have hScraw := hsv (s1P h) (s1Q h X) X 0 (3 * X) hP10 hPQ hT40 le_rfl
  simp only [Nat.floor_zero, zero_add] at hScraw
  have hSc : ∑ n ∈ Finset.Ioc ⌊X⌋₊ (3 * ⌊X⌋₊), (1 - mrInd (s1P h) (s1Q h X) X n) ≤
      Cs * (3 * X) * ε₁ := by
    have hsub : Finset.Ioc ⌊X⌋₊ (3 * ⌊X⌋₊) ⊆ Finset.Ioc 0 ⌊3 * X⌋₊ := by
      intro n hn
      simp only [Finset.mem_Ioc] at hn ⊢
      have : 3 * ⌊X⌋₊ ≤ ⌊3 * X⌋₊ := Nat.le_floor (by push_cast; linarith)
      omega
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => by
      linarith [(mrInd_mem (s1P h) (s1Q h X) X n).2]) ?_
    exact le_trans hScraw (mul_le_mul_of_nonneg_left hratio (by positivity))
  have hdet := part1_det X h (mrInd (s1P h) (s1Q h X) X)
    ⌊(⌊X⌋₊ : ℝ) / mrT0 (s1P h) (s1Q h X) X ^ 3⌋₊ (2 * C₁ * (3 * X) ^ (101 / 200 : ℝ))
    (C₅ * (ε₁ + ε₁)) (Cs * (3 * X) * ε₁) hX1 hh1 (mrInd_mem _ _ _) hh₂1 hh₂N hmh₂ hA hD' hSc
  -- the long-average term is small
  have hAh : 2 * (2 * C₁ * (3 * X) ^ (101 / 200 : ℝ) /
      (⌊(⌊X⌋₊ : ℝ) / mrT0 (s1P h) (s1Q h X) X ^ 3⌋₊ : ℝ)) ^ 2 ≤ ε₁ := by
    have hfl := Nat.sub_one_lt_floor ((⌊X⌋₊ : ℝ) / mrT0 (s1P h) (s1Q h X) X ^ 3)
    obtain ⟨h₂, hh₂def⟩ : ∃ h₂ : ℕ, h₂ = ⌊(⌊X⌋₊ : ℝ) / mrT0 (s1P h) (s1Q h X) X ^ 3⌋₊ := ⟨_, rfl⟩
    rw [← hh₂def] at hfl ⊢
    have h3 : (3 * X) ^ (101 / 200 : ℝ) ≤ 3 * v ^ 101 := by
      rw [Real.mul_rpow (by norm_num) hX0, rpow_k200 hX0 101 (101 / 200) (by norm_num), ← hvdef]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc (3 : ℝ) ^ (101 / 200 : ℝ) ≤ 3 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 3 := Real.rpow_one 3
    have hh₂lb : v ^ 194 / 2 - 1 < (h₂ : ℝ) := by
      linarith only [hfl, hNT]
    have hh₂v : v ^ 194 / 4 ≤ (h₂ : ℝ) := by
      have : 4 ≤ v ^ 194 := le_trans hv4 (pow_ge_self_of_one_le hv1 194 (by norm_num))
      linarith only [this, hh₂lb]
    have hh₂pos : 0 < (h₂ : ℝ) := by
      have : (0 : ℝ) < v ^ 194 / 4 := by positivity
      linarith only [this, hh₂v]
    have hA0 : 0 ≤ 2 * C₁ * (3 * X) ^ (101 / 200 : ℝ) := by positivity
    have hAle : 2 * C₁ * (3 * X) ^ (101 / 200 : ℝ) ≤ 6 * C₁ * v ^ 101 := by
      calc 2 * C₁ * (3 * X) ^ (101 / 200 : ℝ) ≤ 2 * C₁ * (3 * v ^ 101) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 6 * C₁ * v ^ 101 := by ring
    have hr : 2 * C₁ * (3 * X) ^ (101 / 200 : ℝ) / h₂ ≤ 24 * C₁ / v ^ 93 := by
      rw [div_le_div_iff₀ hh₂pos (by positivity)]
      calc 2 * C₁ * (3 * X) ^ (101 / 200 : ℝ) * v ^ 93 ≤ 6 * C₁ * v ^ 101 * v ^ 93 :=
            mul_le_mul_of_nonneg_right hAle (by positivity)
        _ = 24 * C₁ * (v ^ 194 / 4) := by ring
        _ ≤ 24 * C₁ * h₂ := mul_le_mul_of_nonneg_left hh₂v (by positivity)
    have hv186 : 1152 * C₁ ^ 2 / ε₁ ≤ v ^ 186 := by
      calc 1152 * C₁ ^ 2 / ε₁ ≤ K := by rw [hKdef]; linarith
        _ ≤ v := hvK
        _ ≤ v ^ 186 := pow_ge_self_of_one_le hv1 186 (by norm_num)
    have hr0 : 0 ≤ 2 * C₁ * (3 * X) ^ (101 / 200 : ℝ) / h₂ := div_nonneg hA0 hh₂pos.le
    calc 2 * (2 * C₁ * (3 * X) ^ (101 / 200 : ℝ) / h₂) ^ 2 ≤ 2 * (24 * C₁ / v ^ 93) ^ 2 := by
          have := pow_le_pow_left₀ hr0 hr 2
          linarith only [this]
      _ = 1152 * C₁ ^ 2 / v ^ 186 := by ring
      _ ≤ ε₁ := by
          rw [div_le_iff₀ (by positivity)]
          have h1 := mul_le_mul_of_nonneg_left hv186 hε₁.le
          rw [mul_div_cancel₀ _ hε₁.ne'] at h1
          linarith only [h1]
  have hfin : 3 * (C₅ * (ε₁ + ε₁) + 2 * (2 * C₁ * (3 * X) ^ (101 / 200 : ℝ) /
      (⌊(⌊X⌋₊ : ℝ) / mrT0 (s1P h) (s1Q h X) X ^ 3⌋₊ : ℝ)) ^ 2 + 3 * (Cs * (3 * X) * ε₁) / X) ≤ ε := by
    have e1 : 3 * (Cs * (3 * X) * ε₁) / X = 9 * Cs * ε₁ := by field_simp; ring
    rw [e1]
    have e2 : ε = 27 * (C₅ + Cs + 1) * ε₁ := by rw [hε₁def]; field_simp
    rw [e2]
    have p1 := mul_pos hC₅ hε₁
    have p2 := mul_pos hCs hε₁
    linarith only [hAh, p1, p2, hε₁]
  linarith only [hdet, hfin]

theorem part1_main (hGRH : GRH) :
    ∀ ε : ℝ, 0 < ε → ∃ H₀ X₀ : ℝ, 2 ≤ H₀ ∧ H₀ ≤ X₀ ∧ ∀ X h : ℝ, X₀ ≤ X → H₀ ≤ h → h ≤ X →
      p1Sum muR X h ≤ ε := by
  intro ε hε
  obtain ⟨H₀, X₀, hH₀, -, hcore⟩ := part1_core hGRH ε hε
  obtain ⟨XA, -, hA⟩ := part1_regimeA hGRH ε hε
  refine ⟨H₀, max (max X₀ XA) H₀, by linarith, le_max_right _ _, ?_⟩
  intro X h hX hh hhX
  rcases le_or_gt (X ^ (51 / 100 : ℝ)) h with h1 | h1
  · exact hA X h (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX) h1 hhX
  · exact hcore X h (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX) hh h1.le

/-! ## Part 2: from one shift to `k` shifts -/

theorem kfold_reduce (k N X : ℕ) (hk : 1 ≤ k) (inst : Fintype (Fin k → Fin N)) (lam : ℕ → ℝ)
    (hlam : ∀ n, |lam n| ≤ 1) (B : ℝ)
    (hone : ∀ f : ℕ → ℝ, (∀ n, |f n| ≤ 1) →
      ∑ h ∈ Finset.range N, |∑ n ∈ Finset.Icc 1 X, f n * lam (n + h + 1)| ≤ B) :
    ∑ h ∈ @Finset.univ _ inst, |∑ n ∈ Finset.Icc 1 X, ∏ i : Fin k, lam (n + (h i).val + 1)| ≤
      (N : ℝ) ^ (k - 1) * B := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have huniv : @Finset.univ _ inst = Finset.univ := by
    congr 1
  rw [huniv, ← (Fin.consEquiv (fun _ : Fin (m + 1) => Fin N)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [Finset.sum_comm]
  calc ∑ y : Fin m → Fin N, ∑ x : Fin N,
        |∑ n ∈ Finset.Icc 1 X, lam (n + (x : ℕ) + 1) * ∏ i : Fin m, lam (n + ((y i : Fin N) : ℕ) + 1)|
      ≤ ∑ _y : Fin m → Fin N, B := by
        apply Finset.sum_le_sum
        intro y _
        have hf : ∀ n, |∏ i : Fin m, lam (n + ((y i : Fin N) : ℕ) + 1)| ≤ 1 := by
          intro n
          rw [Finset.abs_prod]
          exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => hlam _)
        have h1 := hone (fun n => ∏ i : Fin m, lam (n + ((y i : Fin N) : ℕ) + 1)) hf
        rw [← Fin.sum_univ_eq_sum_range] at h1
        refine le_trans (le_of_eq ?_) h1
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun n _ => ?_
        ring
    _ = (N : ℝ) ^ (m + 1 - 1) * B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        simp

/-! ## Part 2: deterministic split (remove `S^c`, then the local Fourier reduction) -/

theorem part2_det (N M : ℕ) (f : ℕ → ℝ) (ind : ℕ → ℝ) (B Sc : ℝ)
    (hf : ∀ n, |f n| ≤ 1) (hind : ∀ n, 0 ≤ ind n ∧ ind n ≤ 1)
    (hB : ∀ α : ℝ, expL2 (fun n => ((ind n * lamR n : ℝ) : ℂ)) N M α ≤ B)
    (hSc : ∑ n ∈ Finset.Ioc 0 (N + M), (1 - ind n) ≤ Sc) :
    ∑ h ∈ Finset.range M, |∑ n ∈ Finset.Icc 1 N, f n * lamR (n + h + 1)| ≤
      Real.sqrt ((N : ℝ) + 1) * Real.sqrt B + (M : ℝ) ^ 2 + M * Sc := by
  have hfl := fourier_local (fun n => (f n : ℂ)) (fun n => ((ind n * lamR n : ℝ) : ℂ)) N M B
    (fun n => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hf n)
    (fun n => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hind n).1]
      calc ind n * |lamR n| ≤ 1 * 1 :=
            mul_le_mul (hind n).2 (abs_lamR_le_one n) (abs_nonneg _) zero_le_one
        _ = 1 := by ring)
    hB
  beta_reduce at hfl
  have hsplit : ∀ h ∈ Finset.range M, |∑ n ∈ Finset.Icc 1 N, f n * lamR (n + h + 1)| ≤
      ‖∑ n ∈ Finset.Icc 1 N, (f n : ℂ) * ((ind (n + h + 1) * lamR (n + h + 1) : ℝ) : ℂ)‖ +
        ∑ n ∈ Finset.Icc 1 N, (1 - ind (n + h + 1)) := by
    intro h _
    have h1 : ∑ n ∈ Finset.Icc 1 N, f n * lamR (n + h + 1) =
        ∑ n ∈ Finset.Icc 1 N, f n * (ind (n + h + 1) * lamR (n + h + 1)) +
          ∑ n ∈ Finset.Icc 1 N, f n * ((1 - ind (n + h + 1)) * lamR (n + h + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    have h2 : ‖∑ n ∈ Finset.Icc 1 N, (f n : ℂ) * ((ind (n + h + 1) * lamR (n + h + 1) : ℝ) : ℂ)‖ =
        |∑ n ∈ Finset.Icc 1 N, f n * (ind (n + h + 1) * lamR (n + h + 1))| := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      push_cast
      rfl
    rw [h1, h2]
    refine le_trans (abs_add_le _ _) (add_le_add le_rfl ?_)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun n _ => ?_)
    have hg : (0 : ℝ) ≤ 1 - ind (n + h + 1) := by linarith [(hind (n + h + 1)).2]
    rw [abs_mul, abs_mul, abs_of_nonneg hg]
    calc |f n| * ((1 - ind (n + h + 1)) * |lamR (n + h + 1)|)
        ≤ 1 * ((1 - ind (n + h + 1)) * 1) := by
          apply mul_le_mul (hf n) _ (by positivity) zero_le_one
          exact mul_le_mul_of_nonneg_left (abs_lamR_le_one _) hg
      _ = 1 - ind (n + h + 1) := by ring
  have hshift : ∀ h ∈ Finset.range M, ∑ n ∈ Finset.Icc 1 N, (1 - ind (n + h + 1)) ≤ Sc := by
    intro h hh
    rw [Finset.mem_range] at hh
    have e : ∑ n ∈ Finset.Icc 1 N, (1 - ind (n + h + 1)) =
        ∑ k ∈ (Finset.Icc 1 N).map (addRightEmbedding (h + 1)), (1 - ind k) := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp [add_assoc]
    rw [e]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => by
      linarith [(hind k).2]) hSc
    intro k hk
    simp only [Finset.mem_map, Finset.mem_Icc, addRightEmbedding_apply] at hk
    obtain ⟨n, ⟨_, hn2⟩, rfl⟩ := hk
    simp only [Finset.mem_Ioc]
    omega
  calc ∑ h ∈ Finset.range M, |∑ n ∈ Finset.Icc 1 N, f n * lamR (n + h + 1)|
      ≤ ∑ h ∈ Finset.range M,
          (‖∑ n ∈ Finset.Icc 1 N, (f n : ℂ) * ((ind (n + h + 1) * lamR (n + h + 1) : ℝ) : ℂ)‖ + Sc) := by
        apply Finset.sum_le_sum
        intro h hh
        exact le_trans (hsplit h hh) (add_le_add le_rfl (hshift h hh))
    _ = ∑ h ∈ Finset.range M,
          ‖∑ n ∈ Finset.Icc 1 N, (f n : ℂ) * ((ind (n + h + 1) * lamR (n + h + 1) : ℝ) : ℂ)‖ +
          M * Sc := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ Real.sqrt ((N : ℝ) + 1) * Real.sqrt B + (M : ℝ) ^ 2 + M * Sc := by
        linarith [hfl]

/-! ## Part 2: all frequencies (Dirichlet approximation, major and minor arcs) -/

theorem expL2_all (hGRH : GRH) :
    ∃ C H₁ : ℝ, 0 < C ∧ 16 ≤ H₁ ∧ ∀ X H : ℝ, H₁ ≤ H → H ≤ X ^ (51 / 100 : ℝ) → H ≤ X →
      ∀ α : ℝ, expL2 (lamS H X) ⌊X⌋₊ ⌊H⌋₊ α ≤ C * dlt H ^ 2 * H ^ 2 * X := by
  obtain ⟨C₈, H₈, hC₈, hH₈, hmaj⟩ := major_arcs hGRH
  obtain ⟨C₉, H₉, hC₉, -, hmin⟩ := minor_arcs
  obtain ⟨H₂, C₂, -, -, hpar⟩ := s2_params 0
  refine ⟨C₈ + C₉, max (max H₈ H₉) (max H₂ (Real.exp (Real.exp 1))), by positivity,
    le_trans hH₈ (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro X H hH hHX hHX' α
  have hH8 : H₈ ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
  have hH9 : H₉ ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH
  have hH2 : H₂ ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hH
  have hHee : Real.exp (Real.exp 1) ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hH
  have hH16 : 16 ≤ H := le_trans hH₈ hH8
  have hHpos : 0 < H := by linarith
  obtain ⟨-, -, -, -, -, -, -, hW1, hWH, -⟩ := hpar X H hH2 hHX
  have hWpos : 0 < wPar H := by linarith
  have hX0 : 0 ≤ X := by linarith
  -- logarithmic comparison `(log H)^(-3) ≤ dlt H ^ 2`
  have hL : Real.exp 1 ≤ Real.log H := by
    rw [Real.le_log_iff_exp_le hHpos]; exact hHee
  have hL1 : 1 ≤ Real.log H := le_trans (Real.one_le_exp zero_le_one) hL
  have hLL : 1 ≤ Real.log (Real.log H) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; exact hL
  have hδ : Real.log H ^ (-3 : ℝ) ≤ dlt H ^ 2 := by
    have hLpos : 0 < Real.log H := by linarith
    have e3 : Real.log H ^ (-3 : ℝ) = 1 / Real.log H ^ 3 := by
      rw [Real.rpow_neg hLpos.le, one_div, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    rw [e3]
    unfold dlt
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hL3 : Real.log H ^ 2 ≤ Real.log H ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
    have hLL2 : 1 ≤ Real.log (Real.log H) ^ 2 := one_le_pow₀ hLL
    have hm := mul_le_mul_of_nonneg_right hLL2 (by positivity : (0 : ℝ) ≤ Real.log H ^ 3)
    linarith only [hm, hL3]
  have hδ0 : 0 ≤ dlt H ^ 2 := sq_nonneg _
  -- Dirichlet approximation with denominator at most `H / W`
  have hHW : 1 ≤ H / wPar H := (one_le_div hWpos).mpr hWH
  have hn1 : 0 < ⌊H / wPar H⌋₊ := Nat.floor_pos.mpr hHW
  obtain ⟨r, hr1, hr2⟩ := Real.exists_rat_abs_sub_le_and_den_le α hn1
  have hq1 : 1 ≤ r.den := r.den_pos
  have hqpos : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hcop : Int.gcd r.num r.den = 1 := r.reduced
  have hrcast : ((r : ℚ) : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
  rw [hrcast] at hr1
  have hnlt : H / wPar H < (⌊H / wPar H⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hbound0 : 0 ≤ C₈ * dlt H ^ 2 * H ^ 2 * X := by positivity
  rcases le_or_gt (r.den : ℝ) (wPar H) with hqW | hqW
  · -- major arc
    have hα : |α - (r.num : ℝ) / (r.den : ℝ)| ≤ wPar H / ((r.den : ℝ) * H) := by
      refine le_trans hr1 ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : H ≤ wPar H * ((⌊H / wPar H⌋₊ : ℝ) + 1) := by
        rw [div_lt_iff₀ hWpos] at hnlt
        linarith
      nlinarith
    have := hmaj X H hH8 hHX α r.num r.den hq1 hqW hcop hα
    calc expL2 (lamS H X) ⌊X⌋₊ ⌊H⌋₊ α ≤ C₈ * dlt H ^ 2 * H ^ 2 * X := this
      _ ≤ (C₈ + C₉) * dlt H ^ 2 * H ^ 2 * X := by
          have : 0 ≤ C₉ * dlt H ^ 2 * H ^ 2 * X := by positivity
          nlinarith
  · -- minor arc
    have hqn : (r.den : ℝ) ≤ H / wPar H :=
      le_trans (by exact_mod_cast hr2) (Nat.floor_le (by positivity))
    have hα : |α - (r.num : ℝ) / (r.den : ℝ)| ≤ 1 / (r.den : ℝ) ^ 2 := by
      refine le_trans hr1 ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (r.den : ℝ) ≤ (⌊H / wPar H⌋₊ : ℝ) + 1 := by
        have : (r.den : ℝ) ≤ (⌊H / wPar H⌋₊ : ℝ) := by exact_mod_cast hr2
        linarith
      nlinarith
    have := hmin X H hH9 hHX α r.num r.den hqW hqn hcop hα
    calc expL2 (lamS H X) ⌊X⌋₊ ⌊H⌋₊ α ≤ C₉ * Real.log H ^ (-3 : ℝ) * H ^ 2 * X := this
      _ ≤ C₉ * dlt H ^ 2 * H ^ 2 * X := by
          have hH2X : 0 ≤ H ^ 2 * X := by positivity
          have := mul_le_mul_of_nonneg_left hδ hC₉.le
          nlinarith
      _ ≤ (C₈ + C₉) * dlt H ^ 2 * H ^ 2 * X := by nlinarith

/-! ## Part 2: wiring of the three regimes -/

theorem part2_core (hGRH : GRH) :
    ∃ C H₁ : ℝ, 0 < C ∧ 16 ≤ H₁ ∧ ∀ X H : ℝ, H₁ ≤ H → H ≤ X ^ (51 / 100 : ℝ) → H ≤ X →
      ∀ f : ℕ → ℝ, (∀ n, |f n| ≤ 1) →
        ∑ h ∈ Finset.range ⌊H⌋₊, |∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f n * lamR (n + h + 1)| ≤
          C * dlt H * H * X := by
  obtain ⟨C₇, H₇, hC₇, hH₇, hexp⟩ := expL2_all hGRH
  obtain ⟨Cs, hCs, hsv⟩ := sieve_mrSet
  obtain ⟨H₂, C₂, -, hC₂, hpar⟩ := s2_params 0
  obtain ⟨Y₁, -, hT0⟩ := mrT0_bounds
  refine ⟨(2 * C₇ + 1) + 3 + 3 * Cs * C₂,
    max (max H₇ H₂) (max Y₁ (Real.exp (Real.exp 1))), by positivity,
    le_trans hH₇ (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro X H hH hHX hHX' f hf
  have hH7 : H₇ ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
  have hH2 : H₂ ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH
  have hHY : Y₁ ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hH
  have hHee : Real.exp (Real.exp 1) ≤ H :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hH
  have hH16 : 16 ≤ H := le_trans hH₇ hH7
  have hH0 : 0 ≤ H := by linarith
  have hHpos : 0 < H := by linarith
  have hXpos : 0 < X := by linarith
  have hX0 : 0 ≤ X := hXpos.le
  have hXY : Y₁ ≤ X := le_trans hHY hHX'
  obtain ⟨-, hP10, -, hPQ, -, htwo, -, -, -, hratio⟩ := hpar X H hH2 hHX
  have hPe : Real.exp 1 ≤ s2P H :=
    le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) hP10
  obtain ⟨-, hT0hi⟩ := hT0 (s2P H) (s2Q H X) X hXY hPe hPQ htwo
  have hδ0 : 0 ≤ dlt H := dlt_nonneg (by linarith)
  -- the complement of the MR set on `[1, X + H]`
  have hT0pos : 0 ≤ mrT0 (s2P H) (s2Q H X) X := by
    have h1 := (mrJ_spec (Y := X) hPe hPQ).2.1
    have h2 := (mr_scale_order hPe hPQ (mrJ (s2P H) (s2Q H X) X) (mrJ_spec (Y := X) hPe hPQ).1).2.1
    have h3 : (0 : ℝ) ≤ Real.log X ^ 20 := by positivity
    unfold mrT0
    linarith only [h1, h2, h3]
  have hT40 : mrT0 (s2P H) (s2Q H X) X ^ 40 ≤ 3 * X := by
    have h1 : mrT0 (s2P H) (s2Q H X) X ^ 40 ≤ (X ^ (1 / 100 : ℝ)) ^ 40 :=
      pow_le_pow_left₀ hT0pos hT0hi 40
    have h2 : (X ^ (1 / 100 : ℝ)) ^ 40 = X ^ (40 / 100 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0]
      norm_num
    have h3 : X ^ (40 / 100 : ℝ) ≤ X ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_one] at h3
    linarith only [h1, h2, h3, hXpos]
  have hScraw := hsv (s2P H) (s2Q H X) X 0 (3 * X) hP10 hPQ hT40 le_rfl
  simp only [Nat.floor_zero, zero_add] at hScraw
  have hSc : ∑ n ∈ Finset.Ioc 0 (⌊X⌋₊ + ⌊H⌋₊), (1 - mrInd (s2P H) (s2Q H X) X n) ≤
      Cs * (3 * X) * (C₂ * dlt H) := by
    have hsub : Finset.Ioc 0 (⌊X⌋₊ + ⌊H⌋₊) ⊆ Finset.Ioc 0 ⌊3 * X⌋₊ := by
      intro n hn
      simp only [Finset.mem_Ioc] at hn ⊢
      have hfX := Nat.floor_le hX0
      have hfH := Nat.floor_le hH0
      have : ⌊X⌋₊ + ⌊H⌋₊ ≤ ⌊3 * X⌋₊ := Nat.le_floor (by push_cast; linarith)
      omega
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => by
      linarith [(mrInd_mem (s2P H) (s2Q H X) X n).2]) ?_
    exact le_trans hScraw (mul_le_mul_of_nonneg_left hratio (by positivity))
  have hdet := part2_det ⌊X⌋₊ ⌊H⌋₊ f (mrInd (s2P H) (s2Q H X) X) (C₇ * dlt H ^ 2 * H ^ 2 * X)
    (Cs * (3 * X) * (C₂ * dlt H)) hf (mrInd_mem _ _ _) (fun α => hexp X H hH7 hHX hHX' α) hSc
  -- first term: the local Fourier bound
  have hB0 : 0 ≤ C₇ * dlt H ^ 2 * H ^ 2 * X := by positivity
  have hN1 : (⌊X⌋₊ : ℝ) + 1 ≤ 2 * X := by
    have := Nat.floor_le hX0
    linarith
  have t1 : Real.sqrt ((⌊X⌋₊ : ℝ) + 1) * Real.sqrt (C₇ * dlt H ^ 2 * H ^ 2 * X) ≤
      (2 * C₇ + 1) * dlt H * H * X := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hw : 0 ≤ dlt H ^ 2 * H ^ 2 * X ^ 2 := by positivity
    have hc : 2 * C₇ ≤ (2 * C₇ + 1) ^ 2 := by nlinarith
    calc ((⌊X⌋₊ : ℝ) + 1) * (C₇ * dlt H ^ 2 * H ^ 2 * X)
        ≤ (2 * X) * (C₇ * dlt H ^ 2 * H ^ 2 * X) := mul_le_mul_of_nonneg_right hN1 hB0
      _ = 2 * C₇ * (dlt H ^ 2 * H ^ 2 * X ^ 2) := by ring
      _ ≤ (2 * C₇ + 1) ^ 2 * (dlt H ^ 2 * H ^ 2 * X ^ 2) := mul_le_mul_of_nonneg_right hc hw
      _ = ((2 * C₇ + 1) * dlt H * H * X) ^ 2 := by ring
  -- second term: `⌊H⌋² ≤ 3 dlt(H) H X`
  have hLH : 0 < Real.log H := Real.log_pos (by linarith)
  have hL : Real.exp 1 ≤ Real.log H := by
    rw [Real.le_log_iff_exp_le hHpos]; exact hHee
  have hlogH : 1 ≤ Real.log (Real.log H) := by
    rw [Real.le_log_iff_exp_le hLH]; exact hL
  have hδge : 1 / Real.log H ≤ dlt H := by
    unfold dlt
    exact div_le_div_of_nonneg_right hlogH hLH.le
  have hlogHX : Real.log H ≤ Real.log X := Real.log_le_log hHpos hHX'
  have hlogX : Real.log X ≤ X ^ (49 / 100 : ℝ) / (49 / 100) := Real.log_le_rpow_div hX0 (by norm_num)
  have hXrp : X ^ (51 / 100 : ℝ) * X ^ (49 / 100 : ℝ) = X := by
    rw [← Real.rpow_add hXpos]; norm_num
  have hHle : H ≤ 3 * dlt H * X := by
    have h1 : H * Real.log H ≤ X / (49 / 100) := by
      calc H * Real.log H ≤ X ^ (51 / 100 : ℝ) * Real.log X :=
            mul_le_mul hHX hlogHX hLH.le (by positivity)
        _ ≤ X ^ (51 / 100 : ℝ) * (X ^ (49 / 100 : ℝ) / (49 / 100)) :=
            mul_le_mul_of_nonneg_left hlogX (by positivity)
        _ = X / (49 / 100) := by rw [mul_div_assoc', hXrp]
    have h2 : H = H * Real.log H * (1 / Real.log H) := by field_simp
    calc H = H * Real.log H * (1 / Real.log H) := h2
      _ ≤ X / (49 / 100) * dlt H := mul_le_mul h1 hδge (by positivity) (by positivity)
      _ ≤ 3 * dlt H * X := by nlinarith [hδ0, hX0]
  have t2 : (⌊H⌋₊ : ℝ) ^ 2 ≤ 3 * dlt H * H * X := by
    have hM : (⌊H⌋₊ : ℝ) ≤ H := Nat.floor_le hH0
    calc (⌊H⌋₊ : ℝ) ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM 2
      _ = H * H := by ring
      _ ≤ H * (3 * dlt H * X) := mul_le_mul_of_nonneg_left hHle hH0
      _ = 3 * dlt H * H * X := by ring
  -- third term: the complement of the MR set
  have t3 : (⌊H⌋₊ : ℝ) * (Cs * (3 * X) * (C₂ * dlt H)) ≤ 3 * Cs * C₂ * dlt H * H * X := by
    have hM : (⌊H⌋₊ : ℝ) ≤ H := Nat.floor_le hH0
    calc (⌊H⌋₊ : ℝ) * (Cs * (3 * X) * (C₂ * dlt H)) ≤ H * (Cs * (3 * X) * (C₂ * dlt H)) :=
          mul_le_mul_of_nonneg_right hM (by positivity)
      _ = 3 * Cs * C₂ * dlt H * H * X := by ring
  have e : ((2 * C₇ + 1) + 3 + 3 * Cs * C₂) * dlt H * H * X =
      (2 * C₇ + 1) * dlt H * H * X + 3 * dlt H * H * X + 3 * Cs * C₂ * dlt H * H * X := by ring
  rw [e]
  linarith only [hdet, t1, t2, t3]

theorem part2_small (Hb : ℝ) (_hHb : 10 ≤ Hb) :
    ∀ X H : ℝ, 10 ≤ H → H ≤ Hb → H ≤ X → ∀ f : ℕ → ℝ, (∀ n, |f n| ≤ 1) →
      ∑ h ∈ Finset.range ⌊H⌋₊, |∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f n * lamR (n + h + 1)| ≤
        (Real.log Hb / Real.log (Real.log 10)) * dlt H * H * X := by
  intro X H hH10 hHb' hHX f hf
  have hX0 : 0 ≤ X := by linarith
  have hH0 : 0 ≤ H := by linarith
  have hinner : ∀ h, |∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f n * lamR (n + h + 1)| ≤ X := by
    intro h
    calc |∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f n * lamR (n + h + 1)|
        ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, |f n * lamR (n + h + 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊X⌋₊, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [abs_mul]
          calc |f n| * |lamR (n + h + 1)| ≤ 1 * 1 :=
                mul_le_mul (hf n) (abs_lamR_le_one _) (abs_nonneg _) zero_le_one
            _ = 1 := by ring
      _ = ⌊X⌋₊ := by simp
      _ ≤ X := Nat.floor_le hX0
  have hsum : ∑ h ∈ Finset.range ⌊H⌋₊, |∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f n * lamR (n + h + 1)| ≤
      H * X := by
    calc _ ≤ ∑ _h ∈ Finset.range ⌊H⌋₊, X := Finset.sum_le_sum fun h _ => hinner h
      _ = ⌊H⌋₊ * X := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ H * X := mul_le_mul_of_nonneg_right (Nat.floor_le hH0) hX0
  have hl10 : 1 < Real.log 10 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hll10 : 0 < Real.log (Real.log 10) := Real.log_pos hl10
  have hLH : 0 < Real.log H := Real.log_pos (by linarith)
  have hLHb : Real.log H ≤ Real.log Hb := Real.log_le_log (by linarith) hHb'
  have hLLH : Real.log (Real.log 10) ≤ Real.log (Real.log H) :=
    Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) hH10)
  have hone : 1 ≤ (Real.log Hb / Real.log (Real.log 10)) * dlt H := by
    unfold dlt
    rw [div_mul_div_comm, le_div_iff₀ (by positivity), one_mul]
    calc Real.log (Real.log 10) * Real.log H ≤ Real.log (Real.log H) * Real.log H :=
          mul_le_mul_of_nonneg_right hLLH hLH.le
      _ ≤ Real.log (Real.log H) * Real.log Hb := mul_le_mul_of_nonneg_left hLHb (by linarith)
      _ = Real.log Hb * Real.log (Real.log H) := by ring
  calc _ ≤ H * X := hsum
    _ = 1 * (H * X) := by ring
    _ ≤ (Real.log Hb / Real.log (Real.log 10)) * dlt H * (H * X) :=
        mul_le_mul_of_nonneg_right hone (by positivity)
    _ = (Real.log Hb / Real.log (Real.log 10)) * dlt H * H * X := by ring

theorem part2_one (hGRH : GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ X H : ℝ, 10 ≤ H → H ≤ X → ∀ f : ℕ → ℝ, (∀ n, |f n| ≤ 1) →
      ∑ h ∈ Finset.range ⌊H⌋₊, |∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f n * lamR (n + h + 1)| ≤
        C * dlt H * H * X := by
  obtain ⟨CA, XA, hCA, hXA, hA⟩ := part2_regimeA hGRH
  obtain ⟨Cc, Hc, hCc, hHc, hcore⟩ := part2_core hGRH
  have hHb : 10 ≤ max Hc XA := le_trans (by linarith) (le_max_left _ _)
  have hl10 : 1 < Real.log 10 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hCb : 0 < Real.log (max Hc XA) / Real.log (Real.log 10) := by
    apply div_pos (Real.log_pos (by linarith)) (Real.log_pos hl10)
  refine ⟨CA + Cc + Real.log (max Hc XA) / Real.log (Real.log 10), by positivity, ?_⟩
  intro X H hH10 hHX f hf
  have hδ0 := dlt_nonneg hH10
  have hδHX : 0 ≤ dlt H * H * X := by
    have : 0 ≤ X := by linarith
    have : 0 ≤ H := by linarith
    positivity
  have e : (CA + Cc + Real.log (max Hc XA) / Real.log (Real.log 10)) * dlt H * H * X =
      CA * (dlt H * H * X) + Cc * (dlt H * H * X) +
        Real.log (max Hc XA) / Real.log (Real.log 10) * (dlt H * H * X) := by ring
  rw [e]
  have p1 := mul_nonneg hCA.le hδHX
  have p2 := mul_nonneg hCc.le hδHX
  have p3 := mul_nonneg hCb.le hδHX
  rcases le_or_gt H (max Hc XA) with hsmall | hbig
  · have h1 := part2_small (max Hc XA) hHb X H hH10 hsmall hHX f hf
    have e1 : Real.log (max Hc XA) / Real.log (Real.log 10) * dlt H * H * X =
        Real.log (max Hc XA) / Real.log (Real.log 10) * (dlt H * H * X) := by ring
    linarith only [h1, e1, p1, p2]
  · have hHc' : Hc ≤ H := le_trans (le_max_left _ _) hbig.le
    have hXA' : XA ≤ H := le_trans (le_max_right _ _) hbig.le
    rcases le_or_gt (X ^ (51 / 100 : ℝ)) H with h1 | h1
    · have h2 := hA X H (le_trans hXA' hHX) h1 hHX f hf
      have e2 : CA * dlt H * H * X = CA * (dlt H * H * X) := by ring
      linarith only [h2, e2, p2, p3]
    · have h2 := hcore X H hHc' h1.le hHX f hf
      have e2 : Cc * dlt H * H * X = Cc * (dlt H * H * X) := by ring
      linarith only [h2, e2, p1, p3]

/-! ## The frozen statement under GRH -/

theorem main_of_grh (hGRH : GRH) : (letI := Classical.propDecidable;
(∀ (ε : ℝ), 0 < ε →
  ∃ (H₀ X₀ : ℝ), 2 ≤ H₀ ∧ H₀ ≤ X₀ ∧
    ∀ (X h : ℝ) (mu : ℕ → ℝ),
      X₀ ≤ X → H₀ ≤ h → h ≤ X →
      mu 0 = 0 → mu 1 = 1 →
      (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → mu (a * b) = mu a * mu b) →
      (∀ p r : ℕ, p.Prime → (r = 1 → mu (p ^ r) = -1) ∧ (2 ≤ r → mu (p ^ r) = 0)) →
      (1 / X) *
        (∑ x ∈ Finset.Icc ⌊X⌋₊ (2 * ⌊X⌋₊ - 1),
          ((1 / h) * |(∑ n ∈ Finset.Icc (x + 1) (x + ⌊h⌋₊), mu n)|) ^ 2) ≤ ε) ∧
(∀ (k : ℕ), 1 ≤ k →
  ∃ C_mrt : ℝ, 0 < C_mrt ∧
    ∀ (X H : ℝ) (lam : ℕ → ℝ),
      10 ≤ H → H ≤ X →
      lam 0 = 0 → lam 1 = 1 →
      (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → lam (a * b) = lam a * lam b) →
      (∀ p : ℕ, p.Prime → lam p = -1) →
      ∑ h ∈ (Finset.univ : Finset (Fin k → Fin ⌊H⌋₊)),
        |∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
          Finset.prod (Finset.univ : Finset (Fin k))
            (fun i : Fin k => lam (n + (h i).val + 1))| ≤
      C_mrt * (Real.log (Real.log H) / Real.log H) * (H ^ k) * X)) := by
  refine ⟨?_, ?_⟩
  · intro ε hε
    obtain ⟨H₀, X₀, hH₀, hH₀X₀, hmain⟩ := part1_main hGRH ε hε
    refine ⟨H₀, X₀, hH₀, hH₀X₀, ?_⟩
    intro X h mu hX hh hhX h0 h1 hmul hpp
    have hfun : mu = muR := funext (ident_mu mu h0 h1 hmul hpp)
    subst hfun
    exact hmain X h hX hh hhX
  · intro k hk
    obtain ⟨C, hC, hone⟩ := part2_one hGRH
    refine ⟨C, hC, ?_⟩
    intro X H lam h10 hHX h0 h1 hmul hp
    have hfun : lam = lamR := funext (ident_lam lam h0 h1 hmul hp)
    subst hfun
    have hX0 : 0 ≤ X := by linarith
    have hH0 : 0 ≤ H := by linarith
    have hδ := dlt_nonneg h10
    refine le_trans (kfold_reduce k ⌊H⌋₊ ⌊X⌋₊ hk _ lamR abs_lamR_le_one (C * dlt H * H * X)
      (fun f hf => hone X H h10 hHX f hf)) ?_
    have hfl : (⌊H⌋₊ : ℝ) ^ (k - 1) ≤ H ^ (k - 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hH0) _
    have hpow : H ^ k = H ^ (k - 1) * H := by
      rw [← pow_succ]
      congr 1
      omega
    have hB : 0 ≤ C * dlt H * H * X := mul_nonneg (mul_nonneg (mul_nonneg hC.le hδ) hH0) hX0
    calc (⌊H⌋₊ : ℝ) ^ (k - 1) * (C * dlt H * H * X) ≤ H ^ (k - 1) * (C * dlt H * H * X) :=
          mul_le_mul_of_nonneg_right hfl hB
      _ = C * (Real.log (Real.log H) / Real.log H) * H ^ k * X := by
          rw [hpow]
          unfold dlt
          ring

end Mr2016
