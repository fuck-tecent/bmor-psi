import Mathlib
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.Basic
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.SingularSeries
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.Digits

namespace Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares

open Finset MeasureTheory Filter
open scoped BigOperators ComplexConjugate Classical
open Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

noncomputable section

/-! ## Part 1: Singular Kernel cKernel(N, n) -/

def wSqrt (m : ℕ) : ℝ :=
  Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)

def cKernel (N n : ℕ) : ℝ :=
  ∑ m₁ ∈ Finset.Icc 1 N, ∑ m₂ ∈ Finset.Icc 1 N,
    if m₁ + m₂ = n then wSqrt m₁ * wSqrt m₂ else 0

lemma wSqrt_nonneg (m : ℕ) : 0 ≤ wSqrt m := by
  unfold wSqrt
  have h : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
  linarith [Real.sqrt_le_sqrt h]

lemma wSqrt_eq_inv {m : ℕ} (hm : 1 ≤ m) :
    wSqrt m = 1 / (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) := by
  unfold wSqrt
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hden_pos : 0 < Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) := by
    exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hm_pos) (Real.sqrt_nonneg _)
  rw [eq_div_iff hden_pos.ne']
  have hdiff : (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) *
      (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) =
      (m : ℝ) - ((m - 1 : ℕ) : ℝ) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt (Nat.cast_nonneg (m - 1))]
  rw [hdiff]
  have hnat : (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_sub hm, Nat.cast_one]; ring
  exact hnat

lemma wSqrt_ge {m : ℕ} (hm : 1 ≤ m) : 1 / (2 * Real.sqrt (m : ℝ)) ≤ wSqrt m := by
  rw [wSqrt_eq_inv hm]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsqrt_le : Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le m 1)
  have hden_pos : 0 < Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) := by
    exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hm_pos) (Real.sqrt_nonneg _)
  exact one_div_le_one_div_of_le hden_pos (by linarith)

lemma wSqrt_le {m : ℕ} (hm : 1 ≤ m) : wSqrt m ≤ 1 / Real.sqrt (m : ℝ) := by
  rw [wSqrt_eq_inv hm]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hm_pos)
    (by linarith [Real.sqrt_nonneg ((m - 1 : ℕ) : ℝ)])

lemma wSqrt_anti {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hle : m₁ ≤ m₂) : wSqrt m₂ ≤ wSqrt m₁ := by
  rw [wSqrt_eq_inv hm₁, wSqrt_eq_inv (hm₁.trans hle)]
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast hm₁
  have hden_pos : 0 < Real.sqrt (m₁ : ℝ) + Real.sqrt ((m₁ - 1 : ℕ) : ℝ) := by
    exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hm₁_pos) (Real.sqrt_nonneg _)
  have h1 : Real.sqrt (m₁ : ℝ) ≤ Real.sqrt (m₂ : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hle)
  have h2 : Real.sqrt ((m₁ - 1 : ℕ) : ℝ) ≤ Real.sqrt ((m₂ - 1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le_sub_right hle 1)
  exact one_div_le_one_div_of_le hden_pos (by linarith)

lemma sum_wSqrt_eq (M : ℕ) : (∑ m ∈ Finset.Icc 1 M, wSqrt m) = Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot, ih]
    unfold wSqrt
    simp

lemma cKernel_nonneg (N n : ℕ) : 0 ≤ cKernel N n := by
  unfold cKernel
  refine Finset.sum_nonneg (fun m₁ _ => Finset.sum_nonneg (fun m₂ _ => ?_))
  split_ifs
  · exact mul_nonneg (wSqrt_nonneg m₁) (wSqrt_nonneg m₂)
  · exact le_rfl

lemma cKernel_eq_sum {N n : ℕ} (hn2 : 2 ≤ n) (hnN : n ≤ N) :
    cKernel N n = ∑ m ∈ Finset.Icc 1 (n - 1), wSqrt m * wSqrt (n - m) := by
  unfold cKernel
  have hinner : ∀ m₁ ∈ Finset.Icc 1 N,
      (∑ m₂ ∈ Finset.Icc 1 N, if m₁ + m₂ = n then wSqrt m₁ * wSqrt m₂ else 0) =
        if m₁ ∈ Finset.Icc 1 (n - 1) then wSqrt m₁ * wSqrt (n - m₁) else 0 := by
    intro m₁ hm₁
    have hm1_ge : 1 ≤ m₁ := (Finset.mem_Icc.mp hm₁).1
    by_cases hlt : m₁ ≤ n - 1
    · have hmem : m₁ ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨hm1_ge, hlt⟩
      rw [if_pos hmem]
      have hnm_mem : n - m₁ ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr (by omega)
      rw [Finset.sum_eq_single (n - m₁)]
      · rw [if_pos (by omega)]
      · intro m₂ _ hne
        rw [if_neg (by omega)]
      · intro hnot; exact (hnot hnm_mem).elim
    · have hnot : m₁ ∉ Finset.Icc 1 (n - 1) := by simp only [Finset.mem_Icc]; omega
      rw [if_neg hnot]
      refine Finset.sum_eq_zero (fun m₂ hm₂ => ?_)
      have hm2_ge : 1 ≤ m₂ := (Finset.mem_Icc.mp hm₂).1
      rw [if_neg (by omega)]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  have hfilt : (Finset.Icc 1 N).filter (fun m₁ => m₁ ∈ Finset.Icc 1 (n - 1)) =
      Finset.Icc 1 (n - 1) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hfilt]

lemma cKernel_lower {N n : ℕ} (hn4 : 4 ≤ n) (hnN : n ≤ N) :
    (3 : ℝ) / 8 ≤ cKernel N n := by
  rw [cKernel_eq_sum (by omega) hnN]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hterm : ∀ m ∈ Finset.Icc 1 (n - 1), 1 / (2 * (n : ℝ)) ≤ wSqrt m * wSqrt (n - m) := by
    intro m hm
    obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - m by omega)
    have hprod_le : Real.sqrt (m : ℝ) * Real.sqrt ((n - m : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have hsq : (Real.sqrt (m : ℝ) * Real.sqrt ((n - m : ℕ) : ℝ)) ^ 2 ≤ ((n : ℝ) / 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hm_pos.le, Real.sq_sqrt hnm_pos.le]
        have hsum : (m : ℝ) + ((n - m : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast Nat.add_sub_of_le (by omega : m ≤ n)
        nlinarith [sq_nonneg ((m : ℝ) - ((n - m : ℕ) : ℝ))]
      nlinarith [mul_nonneg (Real.sqrt_nonneg (m : ℝ)) (Real.sqrt_nonneg ((n - m : ℕ) : ℝ))]
    have h1 : 1 / (2 * Real.sqrt (m : ℝ)) ≤ wSqrt m := wSqrt_ge hm1
    have h2 : 1 / (2 * Real.sqrt ((n - m : ℕ) : ℝ)) ≤ wSqrt (n - m) := wSqrt_ge (by omega)
    have hmul : (1 / (2 * Real.sqrt (m : ℝ))) * (1 / (2 * Real.sqrt ((n - m : ℕ) : ℝ))) ≤
        wSqrt m * wSqrt (n - m) :=
      mul_le_mul h1 h2 (by positivity) (wSqrt_nonneg m)
    have hden_pos : 0 < 4 * (Real.sqrt (m : ℝ) * Real.sqrt ((n - m : ℕ) : ℝ)) := by positivity
    have hlow : 1 / (2 * (n : ℝ)) ≤ 1 / (4 * (Real.sqrt (m : ℝ) * Real.sqrt ((n - m : ℕ) : ℝ))) :=
      one_div_le_one_div_of_le hden_pos (by linarith)
    have heq : (1 / (2 * Real.sqrt (m : ℝ))) * (1 / (2 * Real.sqrt ((n - m : ℕ) : ℝ))) =
        1 / (4 * (Real.sqrt (m : ℝ) * Real.sqrt ((n - m : ℕ) : ℝ))) := by ring
    linarith
  calc (3 : ℝ) / 8
      ≤ ((n - 1 : ℕ) : ℝ) / (2 * (n : ℝ)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hsub]; linarith
    _ = ∑ _m ∈ Finset.Icc 1 (n - 1), (1 / (2 * (n : ℝ))) := by
        simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have : n - 1 + 1 - 1 = n - 1 := by omega
        rw [this]; ring
    _ ≤ ∑ m ∈ Finset.Icc 1 (n - 1), wSqrt m * wSqrt (n - m) := Finset.sum_le_sum hterm

lemma cKernel_upper {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) : cKernel N n ≤ 2 := by
  by_cases hn2 : n = 1
  · subst hn2
    unfold cKernel
    have h0 : ∀ m₁ ∈ Finset.Icc 1 N, ∀ m₂ ∈ Finset.Icc 1 N,
        (if m₁ + m₂ = 1 then wSqrt m₁ * wSqrt m₂ else 0) = 0 := by
      intro m₁ hm₁ m₂ hm₂
      have := (Finset.mem_Icc.mp hm₁).1
      have := (Finset.mem_Icc.mp hm₂).1
      rw [if_neg (by omega)]
    rw [Finset.sum_eq_zero (fun m₁ hm₁ => Finset.sum_eq_zero (fun m₂ hm₂ => h0 m₁ hm₁ m₂ hm₂))]
    norm_num
  rw [cKernel_eq_sum (by omega) hnN]
  set H : ℕ := n / 2
  have hpart : Finset.Icc 1 (n - 1) = Finset.Icc 1 H ∪ Finset.Icc (H + 1) (n - 1) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 H) (Finset.Icc (H + 1) (n - 1)) := by
    rw [Finset.disjoint_left]; intro m h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hpart, Finset.sum_union hdisj]
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hleft : (∑ m ∈ Finset.Icc 1 H, wSqrt m * wSqrt (n - m)) ≤ 1 := by
    have hterm : ∀ m ∈ Finset.Icc 1 H, wSqrt m * wSqrt (n - m) ≤ wSqrt m / Real.sqrt (H : ℝ) := by
      intro m hm
      have hm_le : m ≤ H := (Finset.mem_Icc.mp hm).2
      have hnm_ge : H ≤ n - m := by omega
      have hw : wSqrt (n - m) ≤ 1 / Real.sqrt (H : ℝ) :=
        (wSqrt_anti (by omega) hnm_ge).trans (wSqrt_le (by omega))
      calc wSqrt m * wSqrt (n - m) ≤ wSqrt m * (1 / Real.sqrt (H : ℝ)) :=
            mul_le_mul_of_nonneg_left hw (wSqrt_nonneg m)
        _ = wSqrt m / Real.sqrt (H : ℝ) := by ring
    calc (∑ m ∈ Finset.Icc 1 H, wSqrt m * wSqrt (n - m))
        ≤ ∑ m ∈ Finset.Icc 1 H, wSqrt m / Real.sqrt (H : ℝ) := Finset.sum_le_sum hterm
      _ = (∑ m ∈ Finset.Icc 1 H, wSqrt m) / Real.sqrt (H : ℝ) := (Finset.sum_div _ _ _).symm
      _ = Real.sqrt (H : ℝ) / Real.sqrt (H : ℝ) := by rw [sum_wSqrt_eq]
      _ = 1 := div_self (Real.sqrt_pos.mpr hH_pos).ne'
  have hright : (∑ m ∈ Finset.Icc (H + 1) (n - 1), wSqrt m * wSqrt (n - m)) ≤ 1 := by
    have hsym : (∑ m ∈ Finset.Icc (H + 1) (n - 1), wSqrt m * wSqrt (n - m)) =
        ∑ k ∈ Finset.Icc 1 (n - 1 - H), wSqrt k * wSqrt (n - k) := by
      refine Finset.sum_nbij' (fun m => n - m) (fun k => n - k)
        (fun m hm => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hm; omega))
        (fun k hk => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun m hm => by have := Finset.mem_Icc.mp hm; omega)
        (fun k hk => by have := Finset.mem_Icc.mp hk; omega)
        (fun m hm => by
          have := Finset.mem_Icc.mp hm
          have : n - (n - m) = m := by omega
          rw [this, mul_comm])
    rw [hsym]
    have hsub : Finset.Icc 1 (n - 1 - H) ⊆ Finset.Icc 1 H := by
      intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => mul_nonneg (wSqrt_nonneg _) (wSqrt_nonneg _))).trans hleft
  linarith

lemma wSqrt_diff_le {m : ℕ} (hm : 1 ≤ m) :
    wSqrt m - wSqrt (m + 1) ≤ 1 / ((m : ℝ) * Real.sqrt (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h1 : wSqrt m ≤ 1 / Real.sqrt (m : ℝ) := wSqrt_le hm
  by_cases hm1 : m = 1
  · subst hm1
    have h2 : 0 ≤ wSqrt 2 := wSqrt_nonneg 2
    simp only [Nat.cast_one, Real.sqrt_one, mul_one, div_one] at h1 ⊢
    linarith
  have hm2 : 2 ≤ m := by omega
  -- Use exact difference of reciprocals:
  -- wSqrt m - wSqrt (m+1) = (√(m+1) - √(m-1)) / ((√m + √(m-1))(√(m+1) + √m))
  -- = 2 / ((√(m+1) + √(m-1)) * (√m + √(m-1)) * (√(m+1) + √m))
  rw [wSqrt_eq_inv hm, wSqrt_eq_inv (by omega)]
  set a : ℝ := Real.sqrt ((m - 1 : ℕ) : ℝ)
  set b : ℝ := Real.sqrt (m : ℝ)
  set c : ℝ := Real.sqrt ((m + 1 : ℕ) : ℝ)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < m - 1 by omega))
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hm_pos
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < m + 1 by omega))
  have hba : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le m 1)
  have hcb : b ≤ c := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
  have hsq_diff : c ^ 2 - a ^ 2 = 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    have : ((m + 1 : ℕ) : ℝ) - ((m - 1 : ℕ) : ℝ) = 2 := by
      rw [Nat.cast_add, Nat.cast_sub hm, Nat.cast_one]; ring
    exact this
  have hcm_eq : c - a = 2 / (c + a) := by
    rw [eq_div_iff (by positivity)]
    nlinarith
  have hsub_eq : 1 / (b + a) - 1 / (c + b) = 2 / ((c + a) * (b + a) * (c + b)) := by
    have h1 : 1 / (b + a) - 1 / (c + b) = (c - a) / ((b + a) * (c + b)) := by
      field_simp [show b + a ≠ 0 by positivity, show c + b ≠ 0 by positivity]
      ring
    rw [h1, hcm_eq]
    field_simp [show c + a ≠ 0 by positivity, show b + a ≠ 0 by positivity, show c + b ≠ 0 by positivity]
  have hsimp : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by simp
  change 1 / (b + a) - 1 / (c + Real.sqrt ((m + 1 - 1 : ℕ) : ℝ)) ≤ 1 / ((m : ℝ) * b)
  rw [hsimp, hsub_eq]
  -- Bound denominator: c + b ≥ 2 b, c + a ≥ b, b + a ≥ b → product ≥ 2 b^3 = 2 m √m
  have hden_ge : 2 * ((m : ℝ) * b) ≤ (c + a) * (b + a) * (c + b) := by
    have hmb : (m : ℝ) * b = b ^ 3 := by
      have : b ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
      nlinarith
    rw [hmb]
    have h1 : b ≤ c + a := by linarith
    have h2 : b ≤ b + a := by linarith
    have h3 : 2 * b ≤ c + b := by linarith
    have h12 : b * b ≤ (c + a) * (b + a) := mul_le_mul h1 h2 hb_pos.le (by positivity)
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma cKernel_diff_le {N n : ℕ} (hn2 : 2 ≤ n) (hnN : n < N) :
    |cKernel N (n + 1) - cKernel N n| ≤ 4 / Real.sqrt (n : ℝ) := by
  rw [cKernel_eq_sum (by omega) (by omega), cKernel_eq_sum hn2 (by omega)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hrew : (∑ m ∈ Finset.Icc 1 n, wSqrt m * wSqrt (n + 1 - m)) -
      (∑ m ∈ Finset.Icc 1 (n - 1), wSqrt m * wSqrt (n - m)) =
      wSqrt 1 * wSqrt n - ∑ m ∈ Finset.Icc 1 (n - 1), (wSqrt m - wSqrt (m + 1)) * wSqrt (n - m) := by
    have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : 1 ∉ Finset.Icc 2 n := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot]
    have hshift : (∑ m ∈ Finset.Icc 2 n, wSqrt m * wSqrt (n + 1 - m)) =
        ∑ m ∈ Finset.Icc 1 (n - 1), wSqrt (m + 1) * wSqrt (n - m) := by
      refine Finset.sum_nbij' (fun m => m - 1) (fun k => k + 1)
        (fun m hm => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hm; omega))
        (fun k hk => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun m hm => by have := Finset.mem_Icc.mp hm; omega)
        (fun k hk => by omega)
        (fun m hm => by
          have := Finset.mem_Icc.mp hm
          have h1 : m - 1 + 1 = m := by omega
          have h2 : n - (m - 1) = n + 1 - m := by omega
          rw [h1, h2])
    rw [hshift, show n + 1 - 1 = n by omega]
    have hsub : (∑ m ∈ Finset.Icc 1 (n - 1), wSqrt (m + 1) * wSqrt (n - m)) -
        (∑ m ∈ Finset.Icc 1 (n - 1), wSqrt m * wSqrt (n - m)) =
        -∑ m ∈ Finset.Icc 1 (n - 1), (wSqrt m - wSqrt (m + 1)) * wSqrt (n - m) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun m _ => by ring)
    linarith
  have hn1_sub : n + 1 - 1 = n := by omega
  rw [hn1_sub, hrew]
  have hw1 : wSqrt 1 = 1 := by unfold wSqrt; simp
  have hwn_le : wSqrt n ≤ 1 / Real.sqrt (n : ℝ) := wSqrt_le (by omega)
  have hsum_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 (n - 1), (wSqrt m - wSqrt (m + 1)) * wSqrt (n - m) := by
    refine Finset.sum_nonneg (fun m hm => ?_)
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    exact mul_nonneg (sub_nonneg.mpr (wSqrt_anti hm1 (Nat.le_succ m))) (wSqrt_nonneg _)
  -- Bound the nonnegative sum by 4 / √n by splitting at H = n / 2
  set H : ℕ := n / 2
  have hH1 : 1 ≤ H := by omega
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hH_ge : (n : ℝ) / 3 ≤ (H : ℝ) := by
    have : n ≤ 3 * H := by omega
    have hR : (n : ℝ) ≤ 3 * (H : ℝ) := by exact_mod_cast this
    linarith
  have hpart : Finset.Icc 1 (n - 1) = Finset.Icc 1 H ∪ Finset.Icc (H + 1) (n - 1) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 H) (Finset.Icc (H + 1) (n - 1)) := by
    rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hsum_le : (∑ m ∈ Finset.Icc 1 (n - 1), (wSqrt m - wSqrt (m + 1)) * wSqrt (n - m)) ≤
      4 / Real.sqrt (n : ℝ) := by
    rw [hpart, Finset.sum_union hdisj]
    have hleft : (∑ m ∈ Finset.Icc 1 H, (wSqrt m - wSqrt (m + 1)) * wSqrt (n - m)) ≤
        1 / Real.sqrt (H : ℝ) := by
      have hterm : ∀ m ∈ Finset.Icc 1 H,
          (wSqrt m - wSqrt (m + 1)) * wSqrt (n - m) ≤
            (wSqrt m - wSqrt (m + 1)) * (1 / Real.sqrt (H : ℝ)) := by
        intro m hm
        obtain ⟨hm1, hmH⟩ := Finset.mem_Icc.mp hm
        have hw : wSqrt (n - m) ≤ 1 / Real.sqrt (H : ℝ) :=
          (wSqrt_anti hH1 (by omega)).trans (wSqrt_le hH1)
        exact mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr (wSqrt_anti hm1 (Nat.le_succ m)))
      have htel : (∑ m ∈ Finset.Icc 1 H, (wSqrt m - wSqrt (m + 1))) = wSqrt 1 - wSqrt (H + 1) := by
        have hgen : ∀ K : ℕ, 1 ≤ K →
            (∑ m ∈ Finset.Icc 1 K, (wSqrt m - wSqrt (m + 1))) = wSqrt 1 - wSqrt (K + 1) := by
          intro K hK
          induction K, hK using Nat.le_induction with
          | base => simp
          | succ k hk ih =>
            have hsp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
              ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnt : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
            rw [hsp, Finset.sum_insert hnt, ih]
            ring
        exact hgen H hH1
      calc (∑ m ∈ Finset.Icc 1 H, (wSqrt m - wSqrt (m + 1)) * wSqrt (n - m))
          ≤ ∑ m ∈ Finset.Icc 1 H, (wSqrt m - wSqrt (m + 1)) * (1 / Real.sqrt (H : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = (wSqrt 1 - wSqrt (H + 1)) * (1 / Real.sqrt (H : ℝ)) := by
            rw [← Finset.sum_mul, htel]
        _ ≤ 1 * (1 / Real.sqrt (H : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [hw1]; linarith [wSqrt_nonneg (H + 1)]
        _ = 1 / Real.sqrt (H : ℝ) := one_mul _
    have hright : (∑ m ∈ Finset.Icc (H + 1) (n - 1), (wSqrt m - wSqrt (m + 1)) * wSqrt (n - m)) ≤
        1 / Real.sqrt (H : ℝ) := by
      have hterm : ∀ m ∈ Finset.Icc (H + 1) (n - 1),
          (wSqrt m - wSqrt (m + 1)) * wSqrt (n - m) ≤
            (1 / ((H : ℝ) * Real.sqrt (H : ℝ))) * wSqrt (n - m) := by
        intro m hm
        have hm1 : H ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
        have hdiff : wSqrt m - wSqrt (m + 1) ≤ 1 / ((H : ℝ) * Real.sqrt (H : ℝ)) := by
          refine (wSqrt_diff_le (by omega)).trans ?_
          apply one_div_le_one_div_of_le (by positivity)
          exact mul_le_mul (by exact_mod_cast hm1) (Real.sqrt_le_sqrt (by exact_mod_cast hm1))
            (Real.sqrt_nonneg _) (Nat.cast_nonneg m)
        exact mul_le_mul_of_nonneg_right hdiff (wSqrt_nonneg _)
      have hsum_w : (∑ m ∈ Finset.Icc (H + 1) (n - 1), wSqrt (n - m)) ≤ Real.sqrt (H : ℝ) := by
        have hsym : (∑ m ∈ Finset.Icc (H + 1) (n - 1), wSqrt (n - m)) =
            ∑ k ∈ Finset.Icc 1 (n - 1 - H), wSqrt k := by
          refine Finset.sum_nbij' (fun m => n - m) (fun k => n - k)
            (fun m hm => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hm; omega))
            (fun k hk => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hk; omega))
            (fun m hm => by have := Finset.mem_Icc.mp hm; omega)
            (fun k hk => by have := Finset.mem_Icc.mp hk; omega)
            (fun _ _ => rfl)
        rw [hsym, sum_wSqrt_eq]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (show n - 1 - H ≤ H by omega))
      calc (∑ m ∈ Finset.Icc (H + 1) (n - 1), (wSqrt m - wSqrt (m + 1)) * wSqrt (n - m))
          ≤ ∑ m ∈ Finset.Icc (H + 1) (n - 1), (1 / ((H : ℝ) * Real.sqrt (H : ℝ))) * wSqrt (n - m) :=
            Finset.sum_le_sum hterm
        _ = (1 / ((H : ℝ) * Real.sqrt (H : ℝ))) * ∑ m ∈ Finset.Icc (H + 1) (n - 1), wSqrt (n - m) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / ((H : ℝ) * Real.sqrt (H : ℝ))) * Real.sqrt (H : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_w (by positivity)
        _ = 1 / (H : ℝ) := by field_simp [(Real.sqrt_pos.mpr hH_pos).ne']
        _ ≤ 1 / Real.sqrt (H : ℝ) := by
            apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr hH_pos)
            have hH1R : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
            have : Real.sqrt (H : ℝ) ≤ (H : ℝ) := by
              nlinarith [Real.sq_sqrt hH_pos.le, Real.sqrt_nonneg (H : ℝ)]
            exact this
    have hsqrt_cmp : 2 / Real.sqrt (H : ℝ) ≤ 4 / Real.sqrt (n : ℝ) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hH_pos) (Real.sqrt_pos.mpr hn_pos)]
      have hsq : (2 * Real.sqrt (n : ℝ)) ^ 2 ≤ (4 * Real.sqrt (H : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt hH_pos.le]
        linarith
      nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sqrt_nonneg (H : ℝ)]
    have hadd_inv : 1 / Real.sqrt (H : ℝ) + 1 / Real.sqrt (H : ℝ) = 2 / Real.sqrt (H : ℝ) := by ring
    linarith
  rw [hw1, one_mul, abs_le]
  have h14 : 1 / Real.sqrt (n : ℝ) ≤ 4 / Real.sqrt (n : ℝ) := by
    have : 0 ≤ 1 / Real.sqrt (n : ℝ) := by positivity
    linarith [show 4 / Real.sqrt (n : ℝ) = 4 * (1 / Real.sqrt (n : ℝ)) by ring]
  constructor
  · linarith [wSqrt_nonneg n]
  · linarith

lemma cKernel_sub_le {N n₀ u : ℕ} (hn₀ : 2 ≤ n₀) (hbound : n₀ + u ≤ N) :
    |cKernel N (n₀ + u) - cKernel N n₀| ≤ 4 * (u : ℝ) / Real.sqrt (n₀ : ℝ) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have h1 := ih (by omega)
    have h2 := cKernel_diff_le (N := N) (n := n₀ + u) (by omega) (by omega)
    have hsqrt_le : Real.sqrt (n₀ : ℝ) ≤ Real.sqrt ((n₀ + u : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_add_right n₀ u)
    have h2' : |cKernel N (n₀ + u + 1) - cKernel N (n₀ + u)| ≤ 4 / Real.sqrt (n₀ : ℝ) := by
      refine h2.trans ?_
      exact div_le_div_of_nonneg_left (by norm_num)
        (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n₀ by omega))) hsqrt_le
    have htri : |cKernel N (n₀ + (u + 1)) - cKernel N n₀| ≤
        |cKernel N (n₀ + u + 1) - cKernel N (n₀ + u)| + |cKernel N (n₀ + u) - cKernel N n₀| := by
      have : cKernel N (n₀ + (u + 1)) - cKernel N n₀ =
          (cKernel N (n₀ + u + 1) - cKernel N (n₀ + u)) + (cKernel N (n₀ + u) - cKernel N n₀) := by
        rw [Nat.add_assoc]; ring
      rw [this]
      exact abs_add_le _ _
    have hcast : 4 * ((u + 1 : ℕ) : ℝ) / Real.sqrt (n₀ : ℝ) =
        4 / Real.sqrt (n₀ : ℝ) + 4 * (u : ℝ) / Real.sqrt (n₀ : ℝ) := by
      push_cast; ring
    linarith

lemma integral_F_set_mul_W_kernel_sq (S : Finset ℕ) (N q a : ℕ) :
    (∫ β in (-(1 / 2) : ℝ)..(1 / 2),
        F_set S (-((a : ℝ) / (q : ℝ)) - β) * W_kernel N β ^ 2) =
      ∑ n ∈ S, ((cKernel N n : ℝ) : ℂ) * ePhase (-((a : ℝ) * (n : ℝ) / (q : ℝ))) := by
  have hrew : ∀ β : ℝ,
      F_set S (-((a : ℝ) / (q : ℝ)) - β) * W_kernel N β ^ 2 =
        ∑ n ∈ S, ∑ m₁ ∈ Finset.Icc 1 N, ∑ m₂ ∈ Finset.Icc 1 N,
          ((wSqrt m₁ * wSqrt m₂ : ℝ) : ℂ) * ePhase (-((a : ℝ) * (n : ℝ) / (q : ℝ))) *
            ePhase ((((m₁ + m₂ : ℕ) : ℝ) - (n : ℝ)) * β) := by
    intro β
    unfold F_set W_kernel
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m₁ _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m₂ _ => ?_)
    have hph : ePhase ((-((a : ℝ) / (q : ℝ)) - β) * (n : ℝ)) *
        (ePhase (β * (m₁ : ℝ)) * ePhase (β * (m₂ : ℝ))) =
        ePhase (-((a : ℝ) * (n : ℝ) / (q : ℝ))) *
          ePhase ((((m₁ + m₂ : ℕ) : ℝ) - (n : ℝ)) * β) := by
      rw [← ePhase_add, ← ePhase_add, ← ePhase_add]
      congr 1; push_cast; ring
    have hcoeff : ((wSqrt m₁ * wSqrt m₂ : ℝ) : ℂ) =
        (((Real.sqrt (m₁ : ℝ) - Real.sqrt ((m₁ - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
          (((Real.sqrt (m₂ : ℝ) - Real.sqrt ((m₂ - 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
      unfold wSqrt; rw [Complex.ofReal_mul]
    rw [hcoeff]
    linear_combination
      (((Real.sqrt (m₁ : ℝ) - Real.sqrt ((m₁ - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
        (((Real.sqrt (m₂ : ℝ) - Real.sqrt ((m₂ - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * hph
  have hint_eq : (∫ β in (-(1 / 2) : ℝ)..(1 / 2),
      F_set S (-((a : ℝ) / (q : ℝ)) - β) * W_kernel N β ^ 2) =
      ∑ n ∈ S, ∑ m₁ ∈ Finset.Icc 1 N, ∑ m₂ ∈ Finset.Icc 1 N,
        ((wSqrt m₁ * wSqrt m₂ : ℝ) : ℂ) * ePhase (-((a : ℝ) * (n : ℝ) / (q : ℝ))) *
          ∫ β in (-(1 / 2) : ℝ)..(1 / 2), ePhase ((((m₁ + m₂ : ℕ) : ℝ) - (n : ℝ)) * β) := by
    rw [intervalIntegral.integral_congr (fun β _ => hrew β)]
    rw [intervalIntegral_sum_finset_aux]
    · refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [intervalIntegral_sum_finset_aux]
      · refine Finset.sum_congr rfl (fun m₁ _ => ?_)
        rw [intervalIntegral_sum_finset_aux]
        · refine Finset.sum_congr rfl (fun m₂ _ => intervalIntegral.integral_const_mul _ _)
        · intro m₂ _; exact continuous_const.mul (continuous_ePhase.comp (by fun_prop))
      · intro m₁ _
        exact continuous_sum_finset_aux _ _ (fun m₂ _ =>
          continuous_const.mul (continuous_ePhase.comp (by fun_prop)))
    · intro n _
      exact continuous_sum_finset_aux _ _ (fun m₁ _ =>
        continuous_sum_finset_aux _ _ (fun m₂ _ =>
          continuous_const.mul (continuous_ePhase.comp (by fun_prop))))
  rw [hint_eq]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  unfold cKernel
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun m₁ _ => ?_)
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun m₂ _ => ?_)
  have horth := intervalIntegral_ePhase_sub_nat (-(1 / 2) : ℝ) (m₁ + m₂) n
  have hhalf : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [hhalf] at horth
  rw [horth]
  by_cases h : m₁ + m₂ = n
  · simp [h]
  · simp [h]

/-! ## Part 2: Admissible Moduli and Gauss Sum Bounds -/

def IsAdm (q : ℕ) : Prop :=
  ∃ e ≤ 3, ∃ m : ℕ, Odd m ∧ Squarefree m ∧ q = 2 ^ e * m

lemma isAdm_one : IsAdm 1 := ⟨0, by omega, 1, odd_one, squarefree_one, by simp⟩

lemma isAdm_of_odd_squarefree {m : ℕ} (hodd : Odd m) (hsq : Squarefree m) : IsAdm m :=
  ⟨0, by omega, m, hodd, hsq, by simp⟩

lemma G_gauss_eq_zero_of_not_isAdm {q a : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime a q)
    (hnadm : ¬ IsAdm q) : G_gauss q a = 0 := by
  have hq0 : q ≠ 0 := by omega
  set e : ℕ := q.factorization 2
  set m : ℕ := q / 2 ^ e
  have h2e_dvd : 2 ^ e ∣ q := Nat.ordProj_dvd q 2
  have hqm : q = 2 ^ e * m := (Nat.mul_div_cancel' h2e_dvd).symm
  have hm_odd : Odd m := by
    rw [Nat.odd_iff]
    by_contra h
    have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    have h2e1 : 2 ^ (e + 1) ∣ q := by
      obtain ⟨t, ht⟩ := h2m
      refine ⟨t, ?_⟩
      rw [hqm, ht, pow_succ]; ring
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hq0).mp h2e1
    omega
  have hcop2m : Nat.Coprime (2 ^ e) m := by
    have h2ndvd : ¬ 2 ∣ m := by
      intro h; obtain ⟨k, hk⟩ := hm_odd; omega
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2ndvd).pow_left e
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0] at hqm; simp at hqm; omega
    · exact hpos
  by_cases he4 : 4 ≤ e
  · rw [hqm, G_gauss_mul (2 ^ e) m a (pow_pos (by omega) e) hm_pos hcop2m]
    have hcop_a : Nat.Coprime (a * m) (2 ^ e) := by
      have ha2 : Nat.Coprime a (2 ^ e) := hcop.coprime_dvd_right h2e_dvd
      exact ha2.mul_left hcop2m.symm
    rw [G_gauss_two_pow_eq_zero e (a * m) he4 hcop_a, zero_mul]
  · have hnsq : ¬ Squarefree m := by
      intro hsq
      exact hnadm ⟨e, by omega, m, hm_odd, hsq, hqm⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hnsq
    push_neg at hnsq
    obtain ⟨p, hp, hp2m⟩ := hnsq
    have hp2 : p ≠ 2 := by
      intro rfl
      have h2m : 2 ∣ m := dvd_trans (dvd_mul_left 2 2) hp2m
      obtain ⟨k, hk⟩ := hm_odd; omega
    set k : ℕ := q.factorization p
    have hk2 : 2 ≤ k := by
      have hp2q : p ^ 2 ∣ q := by
        rw [hqm, sq]; exact dvd_mul_of_dvd_right hp2m (2 ^ e)
      exact (hp.pow_dvd_iff_le_factorization hq0).mp hp2q
    set r : ℕ := q / p ^ k
    have hpk_dvd : p ^ k ∣ q := Nat.ordProj_dvd q p
    have hqr : q = p ^ k * r := (Nat.mul_div_cancel' hpk_dvd).symm
    have hr_pos : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h0 | hpos
      · rw [h0] at hqr; simp at hqr; omega
      · exact hpos
    have hndvd_pr : ¬ p ∣ r := by
      intro hpr
      obtain ⟨t, ht⟩ := hpr
      have hpk1 : p ^ (k + 1) ∣ q := ⟨t, by rw [hqr, ht, pow_succ]; ring⟩
      have hle := (hp.pow_dvd_iff_le_factorization hq0).mp hpk1
      omega
    have hcop_pr : Nat.Coprime (p ^ k) r :=
      (hp.coprime_iff_not_dvd.mpr hndvd_pr).pow_left k
    rw [hqr, G_gauss_mul (p ^ k) r a (pow_pos hp.pos k) hr_pos hcop_pr]
    have hcop_ap : Nat.Coprime (a * r) p := by
      have hap : Nat.Coprime a p :=
        hcop.coprime_dvd_right (dvd_trans (dvd_pow_self p (by omega)) hpk_dvd)
      exact hap.mul_left (hp.coprime_iff_not_dvd.mpr hndvd_pr).symm
    rw [G_gauss_odd_prime_pow_eq_zero p k (a * r) hp hp2 hk2 hcop_ap, zero_mul]

lemma sum_norm_sq_G_gauss_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (∑ a ∈ redRes p, ‖G_gauss p a‖ ^ 2) = ((p - 1 : ℝ) * (p + 1 : ℝ)) := by
  have hp_pos : 0 < p := hp.pos
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hsum_all : (∑ a ∈ Finset.range p, ‖G_gauss p a‖ ^ 2) = 2 * (p : ℝ) * ((p : ℝ) - 1) := by
    have hrew : ∀ a ∈ Finset.range p,
        ((‖G_gauss p a‖ : ℂ) ^ 2) =
          ∑ r₁ ∈ redRes p, ∑ r₂ ∈ redRes p,
            ePhase ((a : ℝ) * (((r₁ : ℝ) ^ 2 - (r₂ : ℝ) ^ 2) / (p : ℝ))) := by
      intro a _
      rw [← Complex.mul_conj', G_gauss_eq_sum_redRes, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun r₁ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r₂ _ => ?_)
      rw [star_ePhase, ← ePhase_add]
      congr 1; ring
    have hC : ((∑ a ∈ Finset.range p, ‖G_gauss p a‖ ^ 2 : ℝ) : ℂ) =
        ∑ r₁ ∈ redRes p, ∑ r₂ ∈ redRes p,
          ∑ a ∈ Finset.range p, ePhase ((a : ℝ) * (((r₁ : ℝ) ^ 2 - (r₂ : ℝ) ^ 2) / (p : ℝ))) := by
      push_cast
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r₁ _ => Finset.sum_comm)
    have hinner : ∀ r₁ ∈ redRes p, ∀ r₂ ∈ redRes p,
        (∑ a ∈ Finset.range p, ePhase ((a : ℝ) * (((r₁ : ℝ) ^ 2 - (r₂ : ℝ) ^ 2) / (p : ℝ)))) =
          if r₂ = r₁ ∨ r₂ = p - r₁ then (p : ℂ) else 0 := by
      intro r₁ hr₁ r₂ hr₂
      have hr1_lt : r₁ < p := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
      have hr1_cop : Nat.Coprime r₁ p := (Finset.mem_filter.mp hr₁).2
      have hr2_lt : r₂ < p := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
      have hr1_pos : 0 < r₁ := by
        rcases Nat.eq_zero_or_pos r₁ with rfl | hpos
        · simp [hp.ne_one] at hr1_cop
        · exact hpos
      have hdiff_mod : ((p : ℤ) ∣ (r₁ : ℤ) ^ 2 - (r₂ : ℤ) ^ 2) ↔ (r₂ = r₁ ∨ r₂ = p - r₁) := by
        have hfac : (r₁ : ℤ) ^ 2 - (r₂ : ℤ) ^ 2 = ((r₁ : ℤ) - (r₂ : ℤ)) * ((r₁ : ℤ) + (r₂ : ℤ)) := by ring
        rw [hfac, (Nat.prime_iff_prime_int.mp hp).dvd_mul]
        constructor
        · rintro (h1 | h2)
          · left
            obtain ⟨t, ht⟩ := h1
            have hlt1 : -(p : ℤ) < (r₁ : ℤ) - (r₂ : ℤ) := by omega
            have hlt2 : (r₁ : ℤ) - (r₂ : ℤ) < (p : ℤ) := by omega
            have ht0 : t = 0 := by nlinarith
            rw [ht0] at ht
            omega
          · right
            obtain ⟨t, ht⟩ := h2
            have hgt : (0 : ℤ) < (r₁ : ℤ) + (r₂ : ℤ) := by omega
            have hlt : (r₁ : ℤ) + (r₂ : ℤ) < 2 * (p : ℤ) := by omega
            have ht1 : t = 1 := by nlinarith
            rw [ht1] at ht
            omega
        · rintro (rfl | rfl)
          · left; simp
          · right
            refine ⟨1, ?_⟩
            omega
      by_cases hcase : r₂ = r₁ ∨ r₂ = p - r₁
      · rw [if_pos hcase]
        obtain ⟨k, hk⟩ := hdiff_mod.mpr hcase
        have h1 : ∀ a ∈ Finset.range p,
            ePhase ((a : ℝ) * (((r₁ : ℝ) ^ 2 - (r₂ : ℝ) ^ 2) / (p : ℝ))) = 1 := by
          intro a _
          have hkR : (r₁ : ℝ) ^ 2 - (r₂ : ℝ) ^ 2 = (p : ℝ) * (k : ℝ) := by exact_mod_cast hk
          have harg : (a : ℝ) * (((r₁ : ℝ) ^ 2 - (r₂ : ℝ) ^ 2) / (p : ℝ)) =
              (((a : ℤ) * k : ℤ) : ℝ) := by
            rw [hkR]; push_cast; field_simp [hpR.ne']
          rw [harg, ePhase_int]
        rw [Finset.sum_congr rfl h1]
        simp
      · rw [if_neg hcase]
        let θ : ℝ := ((r₁ : ℝ) ^ 2 - (r₂ : ℝ) ^ 2) / (p : ℝ)
        let ζ : ℂ := ePhase θ
        have hζ_ne : ζ ≠ 1 := by
          intro h1
          have hdist : 4 * distInt θ ≤ ‖ζ - 1‖ := norm_ePhase_sub_one_ge θ
          rw [h1, sub_self, norm_zero] at hdist
          have hdist0 : distInt θ = 0 := le_antisymm (by linarith) (distInt_nonneg _)
          unfold distInt at hdist0
          have hsub0 : θ - (round θ : ℝ) = 0 := abs_eq_zero.mp hdist0
          set k : ℤ := round θ
          have hkR : (r₁ : ℝ) ^ 2 - (r₂ : ℝ) ^ 2 = (p : ℝ) * (k : ℝ) := by
            have hθ : θ = (k : ℝ) := sub_eq_zero.mp hsub0
            dsimp only [θ] at hθ
            have := (div_eq_iff hpR.ne').mp hθ
            linarith
          have hkZ : (r₁ : ℤ) ^ 2 - (r₂ : ℤ) ^ 2 = (p : ℤ) * k := by exact_mod_cast hkR
          exact hcase (hdiff_mod.mp ⟨k, hkZ⟩)
        have hζ_pow : ζ ^ p = 1 := by
          have h1 : ∀ m : ℕ, ζ ^ m = ePhase ((m : ℝ) * θ) := by
            intro m; induction m with
            | zero => simp [ePhase_zero]
            | succ m ih => rw [pow_succ, ih, ← ePhase_add]; congr 1; push_cast; ring
          rw [h1 p]
          have harg : (p : ℝ) * θ = (((r₁ : ℤ) ^ 2 - (r₂ : ℤ) ^ 2 : ℤ) : ℝ) := by
            dsimp only [θ]; push_cast; field_simp [hpR.ne']
          rw [harg, ePhase_int]
        have hsum_eq : (∑ a ∈ Finset.range p, ePhase ((a : ℝ) * θ)) = ∑ a ∈ Finset.range p, ζ ^ a := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          have h1 : ∀ m : ℕ, ζ ^ m = ePhase ((m : ℝ) * θ) := by
            intro m; induction m with
            | zero => simp [ePhase_zero]
            | succ m ih => rw [pow_succ, ih, ← ePhase_add]; congr 1; push_cast; ring
          exact (h1 a).symm
        rw [hsum_eq]
        have hmul : (ζ - 1) * ∑ a ∈ Finset.range p, ζ ^ a = ζ ^ p - 1 := by
          simpa [mul_comm] using geom_sum_mul ζ p
        rw [hζ_pow, sub_self] at hmul
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hζ_ne)
    have hsum_r2 : ∀ r₁ ∈ redRes p,
        (∑ r₂ ∈ redRes p, if r₂ = r₁ ∨ r₂ = p - r₁ then (p : ℂ) else 0) = 2 * (p : ℂ) := by
      intro r₁ hr₁
      have hr1_lt : r₁ < p := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
      have hr1_cop : Nat.Coprime r₁ p := (Finset.mem_filter.mp hr₁).2
      have hr1_pos : 0 < r₁ := by
        rcases Nat.eq_zero_or_pos r₁ with rfl | hpos
        · simp [hp.ne_one] at hr1_cop
        · exact hpos
      have hne : r₁ ≠ p - r₁ := by
        intro heq
        have : p = 2 * r₁ := by omega
        have h2p : 2 ∣ p := ⟨r₁, this⟩
        exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
      have hmem2 : p - r₁ ∈ redRes p := by
        unfold redRes
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        refine (hp.coprime_iff_not_dvd.mpr ?_).symm
        intro hdvd
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      rw [← Finset.sum_filter]
      have hfilt : (redRes p).filter (fun r₂ => r₂ = r₁ ∨ r₂ = p - r₁) = {r₁, p - r₁} := by
        ext r₂; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl)
          · exact ⟨hr₁, Or.inl rfl⟩
          · exact ⟨hmem2, Or.inr rfl⟩
      rw [hfilt, Finset.sum_pair hne]
      ring
    have hC2 : ((∑ a ∈ Finset.range p, ‖G_gauss p a‖ ^ 2 : ℝ) : ℂ) =
        ((2 * (p : ℝ) * ((p : ℝ) - 1) : ℝ) : ℂ) := by
      rw [hC]
      have h1 : (∑ r₁ ∈ redRes p, ∑ r₂ ∈ redRes p,
          ∑ a ∈ Finset.range p, ePhase ((a : ℝ) * (((r₁ : ℝ) ^ 2 - (r₂ : ℝ) ^ 2) / (p : ℝ)))) =
          ∑ r₁ ∈ redRes p, (2 * (p : ℂ)) := by
        refine Finset.sum_congr rfl (fun r₁ hr₁ => ?_)
        rw [Finset.sum_congr rfl (fun r₂ hr₂ => hinner r₁ hr₁ r₂ hr₂)]
        exact hsum_r2 r₁ hr₁
      rw [h1, Finset.sum_const, card_redRes, Nat.totient_prime hp, nsmul_eq_mul]
      push_cast [Nat.cast_sub hp.one_lt.le]
      ring
    exact Complex.ofReal_injective hC2
  have hrange : Finset.range p = insert 0 (redRes p) := by
    ext a
    simp only [Finset.mem_range, Finset.mem_insert, redRes, Finset.mem_filter]
    constructor
    · intro ha
      by_cases ha0 : a = 0
      · exact Or.inl ha0
      · refine Or.inr ⟨ha, (hp.coprime_iff_not_dvd.mpr ?_).symm⟩
        intro hdvd; have := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hdvd; omega
    · rintro (rfl | ⟨ha, _⟩)
      · exact hp_pos
      · exact ha
  have hnot0 : 0 ∉ redRes p := by
    simp [redRes, hp.ne_one]
  rw [hrange, Finset.sum_insert hnot0] at hsum_all
  have hG0 : ‖G_gauss p 0‖ ^ 2 = ((p : ℝ) - 1) ^ 2 := by
    rw [G_gauss_eq_sum_redRes]
    have h1 : (∑ r ∈ redRes p, ePhase (((0 : ℕ) : ℝ) * (r : ℝ) ^ 2 / (p : ℝ))) = (Nat.totient p : ℂ) := by
      simp [ePhase_zero, card_redRes]
    rw [h1, Nat.totient_prime hp, Complex.norm_natCast, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  rw [hG0] at hsum_all
  linarith

lemma norm_G_gauss_div_totient_sq_le :
    ∃ C_G : ℝ, 0 < C_G ∧ ∀ q a : ℕ, 1 ≤ q → Nat.Coprime a q → IsAdm q →
      ‖G_gauss q a / (Nat.totient q : ℂ)‖ ^ 2 ≤ C_G * (q : ℝ) ^ (-(3 : ℝ) / 4) := by
  let C_G : ℝ := 8 * (16 : ℝ) ^ 65536
  refine ⟨C_G, by positivity, fun q a hq hcop hadm => ?_⟩
  obtain ⟨e, he3, m, hm_odd, hm_sq, rfl⟩ := hadm
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp at hq
    · exact hpos
  have h2e_pos : 0 < 2 ^ e := pow_pos (by omega) e
  have hcop2m : Nat.Coprime (2 ^ e) m := by
    have h2ndvd : ¬ 2 ∣ m := by intro h; obtain ⟨k, hk⟩ := hm_odd; omega
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2ndvd).pow_left e
  rw [G_gauss_mul (2 ^ e) m a h2e_pos hm_pos hcop2m, Nat.totient_mul hcop2m]
  push_cast
  rw [mul_div_mul_comm, norm_mul, mul_pow]
  -- Bound the 2^e factor trivially by 1 ≤ 8 * (2^e)^(-3/4)
  have h2e_bound : ‖G_gauss (2 ^ e) (a * m) / ((Nat.totient (2 ^ e) : ℕ) : ℂ)‖ ^ 2 ≤
      8 * ((2 ^ e : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) := by
    have htriv : ‖G_gauss (2 ^ e) (a * m)‖ ≤ (Nat.totient (2 ^ e) : ℝ) := by
      rw [G_gauss_eq_sum_redRes]
      calc ‖∑ r ∈ redRes (2 ^ e), ePhase _‖
          ≤ ∑ r ∈ redRes (2 ^ e), ‖ePhase _‖ := norm_sum_le _ _
        _ = (Nat.totient (2 ^ e) : ℝ) := by simp [norm_ePhase, card_redRes]
    have hphi_pos : (0 : ℝ) < (Nat.totient (2 ^ e) : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr h2e_pos
    have hdiv1 : ‖G_gauss (2 ^ e) (a * m) / ((Nat.totient (2 ^ e) : ℕ) : ℂ)‖ ^ 2 ≤ 1 := by
      rw [norm_div, Complex.norm_natCast]
      have : ‖G_gauss (2 ^ e) (a * m)‖ / (Nat.totient (2 ^ e) : ℝ) ≤ 1 :=
        (div_le_one hphi_pos).mpr htriv
      nlinarith [div_nonneg (norm_nonneg (G_gauss (2 ^ e) (a * m))) hphi_pos.le]
    have h2e_le8 : ((2 ^ e : ℕ) : ℝ) ≤ 8 := by
      have : 2 ^ e ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) he3
      exact_mod_cast this
    have h2e_rpow : ((2 ^ e : ℕ) : ℝ) ^ ((3 : ℝ) / 4) ≤ 8 := by
      calc ((2 ^ e : ℕ) : ℝ) ^ ((3 : ℝ) / 4)
          ≤ ((2 ^ e : ℕ) : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_pow e 2 (by omega))
              (by norm_num)
        _ = ((2 ^ e : ℕ) : ℝ) := Real.rpow_one _
        _ ≤ 8 := h2e_le8
    have hrpow_pos : 0 < ((2 ^ e : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by positivity
    have hneg : 1 ≤ 8 * ((2 ^ e : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) := by
      rw [show -(3 : ℝ) / 4 = -((3 : ℝ) / 4) by ring, Real.rpow_neg (by positivity),
        ← div_eq_mul_inv, one_le_div hrpow_pos]
      exact h2e_rpow
    linarith
  -- Bound the odd squarefree m factor by 16^65536 * m^(-3/4) by induction on m.primeFactors
  have hm_bound : ∀ (n b : ℕ), 0 < n → Odd n → Squarefree n → Nat.Coprime b n →
      ‖G_gauss n b / (Nat.totient n : ℂ)‖ ^ 2 ≤
        (16 : ℝ) ^ (n.primeFactors.filter (fun p => p < 65536)).card *
          (n : ℝ) ^ (-(3 : ℝ) / 4) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro b hn hodd hsq hcopb
      by_cases hn1 : n = 1
      · subst hn1
        simp [G_gauss, redRes, ePhase_zero]
      · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
        have hp2 : p ≠ 2 := by
          intro rfl; obtain ⟨k, hk⟩ := hodd; obtain ⟨t, ht⟩ := hpn; omega
        set n' : ℕ := n / p
        have hn_eq : n = p * n' := (Nat.mul_div_cancel' hpn).symm
        have hn'_pos : 0 < n' := by
          rcases Nat.eq_zero_or_pos n' with h0 | hpos
          · rw [h0] at hn_eq; simp at hn_eq; omega
          · exact hpos
        have hn'_lt : n' < n := by
          have := hp.one_lt
          nlinarith
        have hndvd : ¬ p ∣ n' := by
          intro hpn'
          have hp2n : p * p ∣ n := by rw [hn_eq]; exact mul_dvd_mul_left p hpn'
          exact hp.not_isUnit (hsq p hp2n)
        have hcop_pn' : Nat.Coprime p n' := hp.coprime_iff_not_dvd.mpr hndvd
        have hn'_odd : Odd n' := by
          rw [Nat.odd_iff]
          by_contra h
          have h2n' : 2 ∣ n' := Nat.dvd_of_mod_eq_zero (by omega)
          have h2n : 2 ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_right h2n' p
          obtain ⟨k, hk⟩ := hodd; omega
        have hn'_sq : Squarefree n' := hsq.squarefree_of_dvd (by rw [hn_eq]; exact dvd_mul_left n' p)
        rw [hn_eq, G_gauss_mul p n' b hp.pos hn'_pos hcop_pn', Nat.totient_mul hcop_pn']
        push_cast
        rw [mul_div_mul_comm, norm_mul, mul_pow]
        have hcop_bp : Nat.Coprime (b * n') p :=
          (hcopb.coprime_dvd_right hpn).mul_left hcop_pn'.symm
        have hcop_bn' : Nat.Coprime (b * p) n' :=
          (hcopb.coprime_dvd_right (by rw [hn_eq]; exact dvd_mul_left n' p)).mul_left hcop_pn'
        have hp_le : ‖G_gauss p (b * n') / (Nat.totient p : ℂ)‖ ^ 2 ≤
            (if p < 65536 then (16 : ℝ) else 1) * (p : ℝ) ^ (-(3 : ℝ) / 4) := by
          rw [norm_div, Complex.norm_natCast, Nat.totient_prime hp]
          have hG := norm_G_gauss_prime_le p (b * n') hp hp2 hcop_bp
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
          have hsq_le : (‖G_gauss p (b * n')‖ / ((p - 1 : ℕ) : ℝ)) ^ 2 ≤ 16 / (p : ℝ) := by
            have h1 : Real.sqrt (p : ℝ) + 1 ≤ 2 * Real.sqrt (p : ℝ) := by
              have : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
                rw [Real.one_le_sqrt]; linarith
              linarith
            have h2 : (p : ℝ) / 2 ≤ ((p - 1 : ℕ) : ℝ) := by
              rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]; linarith
            have h3 : ‖G_gauss p (b * n')‖ / ((p - 1 : ℕ) : ℝ) ≤ (2 * Real.sqrt (p : ℝ)) / ((p : ℝ) / 2) :=
              div_le_div₀ (by positivity) (hG.trans h1) (by positivity) h2
            have h4 : ((2 * Real.sqrt (p : ℝ)) / ((p : ℝ) / 2)) ^ 2 = 16 / (p : ℝ) := by
              rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]
              field_simp [show (p : ℝ) ≠ 0 by linarith]
              ring
            calc (‖G_gauss p (b * n')‖ / ((p - 1 : ℕ) : ℝ)) ^ 2
                ≤ ((2 * Real.sqrt (p : ℝ)) / ((p : ℝ) / 2)) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) h3 2
              _ = 16 / (p : ℝ) := h4
          have hrpow_id : 16 / (p : ℝ) = 16 * (p : ℝ) ^ (-(1 : ℝ) / 4) * (p : ℝ) ^ (-(3 : ℝ) / 4) := by
            rw [mul_assoc, ← Real.rpow_add (by linarith)]
            norm_num
            rw [Real.rpow_neg_one, div_eq_mul_inv]
          rw [hrpow_id] at hsq_le
          split_ifs with hlt
          · refine hsq_le.trans ?_
            have hp_neg : (p : ℝ) ^ (-(1 : ℝ) / 4) ≤ 1 := by
              rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, Real.rpow_neg (by linarith)]
              exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by norm_num))
            have h16 : 16 * (p : ℝ) ^ (-(1 : ℝ) / 4) ≤ 16 := by linarith
            exact mul_le_mul_of_nonneg_right h16 (by positivity)
          · refine hsq_le.trans ?_
            have hp_big : (65536 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (not_lt.mp hlt)
            have h16_le : (16 : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 4) := by
              have h16_eq : (16 : ℝ) = (65536 : ℝ) ^ ((1 : ℝ) / 4) := by
                rw [show (65536 : ℝ) = (16 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
                  ← Real.rpow_mul (by norm_num)]
                norm_num
              rw [h16_eq]
              exact Real.rpow_le_rpow (by norm_num) hp_big (by norm_num)
            have hprod1 : 16 * (p : ℝ) ^ (-(1 : ℝ) / 4) ≤ 1 := by
              rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, Real.rpow_neg (by linarith),
                ← div_eq_mul_inv, div_le_one (by positivity)]
              exact h16_le
            exact mul_le_mul_of_nonneg_right hprod1 (by positivity)
        have hih := ih n' hn'_lt (b * p) hn'_pos hn'_odd hn'_sq hcop_bn'
        have hpf : (p * n').primeFactors = insert p n'.primeFactors := by
          rw [Nat.primeFactors_mul hp.ne_zero hn'_pos.ne', hp.primeFactors]
          simp
        have hp_notmem : p ∉ n'.primeFactors := by
          intro hm; exact hndvd (Nat.dvd_of_mem_primeFactors hm)
        have hcard_eq : ((p * n').primeFactors.filter (fun q => q < 65536)).card =
            (if p < 65536 then 1 else 0) + (n'.primeFactors.filter (fun q => q < 65536)).card := by
          rw [hpf, Finset.filter_insert]
          by_cases hlt : p < 65536
          · simp only [hlt, ite_true]
            rw [Finset.card_insert_of_notMem (by intro h; exact hp_notmem (Finset.mem_filter.mp h).1)]
            ring
          · simp only [hlt, ite_false, zero_add]
        have hmul_rpow : ((p : ℝ) * (n' : ℝ)) ^ (-(3 : ℝ) / 4) =
            (p : ℝ) ^ (-(3 : ℝ) / 4) * (n' : ℝ) ^ (-(3 : ℝ) / 4) :=
          Real.mul_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg n')
        calc ‖G_gauss p (b * n') / (Nat.totient p : ℂ)‖ ^ 2 *
              ‖G_gauss n' (b * p) / (Nat.totient n' : ℂ)‖ ^ 2
            ≤ ((if p < 65536 then (16 : ℝ) else 1) * (p : ℝ) ^ (-(3 : ℝ) / 4)) *
                ((16 : ℝ) ^ (n'.primeFactors.filter (fun q => q < 65536)).card *
                  (n' : ℝ) ^ (-(3 : ℝ) / 4)) :=
              mul_le_mul hp_le hih (by positivity) (by positivity)
          _ = (16 : ℝ) ^ ((p * n').primeFactors.filter (fun q => q < 65536)).card *
                ((p : ℝ) * (n' : ℝ)) ^ (-(3 : ℝ) / 4) := by
              rw [hcard_eq, pow_add, hmul_rpow]
              by_cases hlt : p < 65536
              · simp only [hlt, ite_true, pow_one]; ring
              · simp only [hlt, ite_false, pow_zero, one_mul]
                ring
  have hm_cop : Nat.Coprime (a * 2 ^ e) m :=
    (hcop.coprime_dvd_right (dvd_mul_left m (2 ^ e))).mul_left hcop2m
  have hm_b := hm_bound m (a * 2 ^ e) hm_pos hm_odd hm_sq hm_cop
  have hcard_le : (m.primeFactors.filter (fun p => p < 65536)).card ≤ 65536 := by
    have hsub : m.primeFactors.filter (fun p => p < 65536) ⊆ Finset.range 65536 := by
      intro p hp; exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_range 65536)
  have hm_b2 : ‖G_gauss m (a * 2 ^ e) / (Nat.totient m : ℂ)‖ ^ 2 ≤
      (16 : ℝ) ^ 65536 * (m : ℝ) ^ (-(3 : ℝ) / 4) := by
    refine hm_b.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact pow_le_pow_right₀ (by norm_num) hcard_le
  have hprod_rpow : ((2 : ℝ) ^ e * (m : ℝ)) ^ (-(3 : ℝ) / 4) =
      ((2 ^ e : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) * (m : ℝ) ^ (-(3 : ℝ) / 4) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact Real.mul_rpow (by positivity) (by positivity)
  rw [hprod_rpow]
  calc ‖G_gauss (2 ^ e) (a * m) / ((Nat.totient (2 ^ e) : ℕ) : ℂ)‖ ^ 2 *
        ‖G_gauss m (a * 2 ^ e) / ((Nat.totient m : ℕ) : ℂ)‖ ^ 2
      ≤ (8 * ((2 ^ e : ℕ) : ℝ) ^ (-(3 : ℝ) / 4)) *
          ((16 : ℝ) ^ 65536 * (m : ℝ) ^ (-(3 : ℝ) / 4)) :=
        mul_le_mul h2e_bound hm_b2 (by positivity) (by positivity)
    _ = C_G * (((2 ^ e : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) * (m : ℝ) ^ (-(3 : ℝ) / 4)) := by
        dsimp only [C_G]; ring

lemma sum_redRes_norm_G_gauss_sq_odd_sqfree {q b : ℕ} (hq : 0 < q) (hodd : Odd q)
    (hsq : Squarefree q) (hcop : Nat.Coprime b q) :
    (∑ a ∈ redRes q, ‖G_gauss q (a * b) / (Nat.totient q : ℂ)‖ ^ 2) =
      ∏ p ∈ q.primeFactors, (((p : ℝ) + 1) / ((p : ℝ) - 1)) := by
  -- First eliminate the coprime multiplier b via bijection on redRes q
  have hshift : (∑ a ∈ redRes q, ‖G_gauss q (a * b) / (Nat.totient q : ℂ)‖ ^ 2) =
      ∑ a ∈ redRes q, ‖G_gauss q a / (Nat.totient q : ℂ)‖ ^ 2 := by
    let f : ℕ → ℕ := fun a => (a * b) % q
    have hmaps : ∀ a ∈ redRes q, f a ∈ redRes q := by
      intro a ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq), ?_⟩
      have ha_cop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
      have hprod : Nat.Coprime (a * b) q := ha_cop.mul_left hcop
      have hmod : Nat.gcd ((a * b) % q) q = Nat.gcd (a * b) q := by
        rw [← Nat.gcd_rec, Nat.gcd_comm]
      exact hmod.trans hprod
    have hinj : Set.InjOn f (redRes q : Set ℕ) := by
      intro a₁ ha₁ a₂ ha₂ heq
      have h1 : a₁ < q := Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1
      have h2 : a₂ < q := Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1
      have hme : a₁ * b ≡ a₂ * b [MOD q] := heq
      have hc := Nat.ModEq.cancel_right_of_coprime hcop.symm hme
      rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hc
      exact hc
    have himg : (redRes q).image f = redRes q := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; exact hmaps a ha
      · rw [Finset.card_image_of_injOn hinj]
    conv_rhs => rw [← himg, Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [G_gauss_mod q (a * b) (f a) hq (Nat.mod_mod (a * b) q).symm]
  rw [hshift]
  clear hshift hcop b
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases hq1 : q = 1
    · subst hq1
      simp [G_gauss, redRes, ePhase_zero]
    · obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hq1
      have hp2 : p ≠ 2 := by
        intro rfl; obtain ⟨k, hk⟩ := hodd; obtain ⟨t, ht⟩ := hpq; omega
      set q' : ℕ := q / p
      have hq_eq : q = p * q' := (Nat.mul_div_cancel' hpq).symm
      have hq'_pos : 0 < q' := by
        rcases Nat.eq_zero_or_pos q' with h0 | hpos
        · rw [h0] at hq_eq; simp at hq_eq; omega
        · exact hpos
      have hq'_lt : q' < q := by have := hp.one_lt; nlinarith
      have hndvd : ¬ p ∣ q' := by
        intro hpq'
        exact hp.not_isUnit (hsq p (by rw [hq_eq]; exact mul_dvd_mul_left p hpq'))
      have hcop_pq' : Nat.Coprime p q' := hp.coprime_iff_not_dvd.mpr hndvd
      have hq'_odd : Odd q' := by
        rw [Nat.odd_iff]; by_contra h
        have h2q' : 2 ∣ q' := Nat.dvd_of_mod_eq_zero (by omega)
        have h2q : 2 ∣ q := by rw [hq_eq]; exact dvd_mul_of_dvd_right h2q' p
        obtain ⟨k, hk⟩ := hodd; omega
      have hq'_sq : Squarefree q' := hsq.squarefree_of_dvd (by rw [hq_eq]; exact dvd_mul_left q' p)
      -- CRT bijection on redRes (p * q')
      let g_crt : ℕ × ℕ → ℕ := fun uv => (uv.1 * q' + uv.2 * p) % (p * q')
      have hmaps : ∀ uv ∈ redRes p ×ˢ redRes q', g_crt uv ∈ redRes (p * q') := by
        intro uv huv
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
        have hu_cop : Nat.Coprime uv.1 p := (Finset.mem_filter.mp hu).2
        have hv_cop : Nat.Coprime uv.2 q' := (Finset.mem_filter.mp hv).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hp.pos hq'_pos)), ?_⟩
        have hc1 : Nat.Coprime (uv.1 * q' + uv.2 * p) p := by
          have h1 : (uv.1 * q' + uv.2 * p) % p = (uv.1 * q') % p := Nat.add_mul_mod_self_right _ _ _
          have h2 : Nat.gcd (uv.1 * q' + uv.2 * p) p = Nat.gcd (uv.1 * q') p := by
            rw [Nat.gcd_comm, Nat.gcd_rec, h1, ← Nat.gcd_rec, Nat.gcd_comm]
          exact h2.trans (hu_cop.mul_left hcop_pq'.symm)
        have hc2 : Nat.Coprime (uv.1 * q' + uv.2 * p) q' := by
          have h1 : (uv.1 * q' + uv.2 * p) % q' = (uv.2 * p) % q' := by
            rw [add_comm, Nat.add_mul_mod_self_right]
          have h2 : Nat.gcd (uv.1 * q' + uv.2 * p) q' = Nat.gcd (uv.2 * p) q' := by
            rw [Nat.gcd_comm, Nat.gcd_rec, h1, ← Nat.gcd_rec, Nat.gcd_comm]
          exact h2.trans (hv_cop.mul_left hcop_pq')
        have hmod : Nat.gcd ((uv.1 * q' + uv.2 * p) % (p * q')) (p * q') =
            Nat.gcd (uv.1 * q' + uv.2 * p) (p * q') := by
          rw [← Nat.gcd_rec, Nat.gcd_comm]
        exact hmod.trans (hc1.mul_right hc2)
      have hinj : Set.InjOn g_crt ((redRes p ×ˢ redRes q' : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro x hx y hy hxy
        obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
        obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp hy
        have hx1_lt : x.1 < p := Finset.mem_range.mp (Finset.mem_filter.mp hx1).1
        have hx2_lt : x.2 < q' := Finset.mem_range.mp (Finset.mem_filter.mp hx2).1
        have hy1_lt : y.1 < p := Finset.mem_range.mp (Finset.mem_filter.mp hy1).1
        have hy2_lt : y.2 < q' := Finset.mem_range.mp (Finset.mem_filter.mp hy2).1
        have hm1 : x.1 * q' ≡ y.1 * q' [MOD p] := by
          have hm := (show x.1 * q' + x.2 * p ≡ y.1 * q' + y.2 * p [MOD p * q'] from hxy).of_dvd
            (dvd_mul_right p q')
          change (x.1 * q') % p = (y.1 * q') % p
          have e1 : (x.1 * q' + x.2 * p) % p = (x.1 * q') % p := Nat.add_mul_mod_self_right _ _ _
          have e2 : (y.1 * q' + y.2 * p) % p = (y.1 * q') % p := Nat.add_mul_mod_self_right _ _ _
          exact e1.symm.trans (hm.trans e2)
        have hm2 : x.2 * p ≡ y.2 * p [MOD q'] := by
          have hm := (show x.1 * q' + x.2 * p ≡ y.1 * q' + y.2 * p [MOD p * q'] from hxy).of_dvd
            (dvd_mul_left q' p)
          change (x.2 * p) % q' = (y.2 * p) % q'
          have e1 : (x.1 * q' + x.2 * p) % q' = (x.2 * p) % q' := by
            rw [add_comm, Nat.add_mul_mod_self_right]
          have e2 : (y.1 * q' + y.2 * p) % q' = (y.2 * p) % q' := by
            rw [add_comm, Nat.add_mul_mod_self_right]
          exact e1.symm.trans (hm.trans e2)
        have h1 : x.1 = y.1 := by
          have hc := Nat.ModEq.cancel_right_of_coprime hcop_pq' hm1
          rw [Nat.ModEq, Nat.mod_eq_of_lt hx1_lt, Nat.mod_eq_of_lt hy1_lt] at hc; exact hc
        have h2 : x.2 = y.2 := by
          have hc := Nat.ModEq.cancel_right_of_coprime hcop_pq'.symm hm2
          rw [Nat.ModEq, Nat.mod_eq_of_lt hx2_lt, Nat.mod_eq_of_lt hy2_lt] at hc; exact hc
        exact Prod.ext h1 h2
      have himg : (redRes p ×ˢ redRes q').image g_crt = redRes (p * q') := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro x hx; obtain ⟨uv, huv, rfl⟩ := Finset.mem_image.mp hx; exact hmaps uv huv
        · rw [Finset.card_image_of_injOn hinj, Finset.card_product, card_redRes, card_redRes,
            card_redRes, Nat.totient_mul hcop_pq']
      rw [hq_eq, ← himg, Finset.sum_image (fun x hx y hy h => hinj hx hy h), Finset.sum_product]
      have hfactor : ∀ a₁ ∈ redRes p, ∀ a₂ ∈ redRes q',
          ‖G_gauss (p * q') (g_crt (a₁, a₂)) / (Nat.totient (p * q') : ℂ)‖ ^ 2 =
            ‖G_gauss p (a₁ * (q' * q')) / (Nat.totient p : ℂ)‖ ^ 2 *
              ‖G_gauss q' (a₂ * (p * p)) / (Nat.totient q' : ℂ)‖ ^ 2 := by
        intro a₁ _ a₂ _
        rw [G_gauss_mul p q' _ hp.pos hq'_pos hcop_pq', Nat.totient_mul hcop_pq']
        push_cast
        rw [mul_div_mul_comm, norm_mul, mul_pow]
        have hm1 : (g_crt (a₁, a₂) * q') % p = (a₁ * (q' * q')) % p := by
          dsimp only [g_crt]
          rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (dvd_mul_right p q'),
            Nat.add_mul_mod_self_right, ← Nat.mul_mod, mul_assoc]
        have hm2 : (g_crt (a₁, a₂) * p) % q' = (a₂ * (p * p)) % q' := by
          dsimp only [g_crt]
          rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (dvd_mul_left q' p), add_comm,
            Nat.add_mul_mod_self_right, ← Nat.mul_mod, mul_assoc]
        rw [G_gauss_mod p _ _ hp.pos hm1, G_gauss_mod q' _ _ hq'_pos hm2]
      rw [Finset.sum_congr rfl (fun a₁ ha₁ => Finset.sum_congr rfl (fun a₂ ha₂ => hfactor a₁ ha₁ a₂ ha₂)),
        ← Finset.sum_mul_sum]
      -- Simplify each sum using coprime shift
      have hcop_q'2 : Nat.Coprime (q' * q') p := hcop_pq'.symm.mul_left hcop_pq'.symm
      have hcop_p2 : Nat.Coprime (p * p) q' := hcop_pq'.mul_left hcop_pq'
      have hs1 : (∑ a₁ ∈ redRes p, ‖G_gauss p (a₁ * (q' * q')) / (Nat.totient p : ℂ)‖ ^ 2) =
          ((p : ℝ) + 1) / ((p : ℝ) - 1) := by
        have hbi : (∑ a₁ ∈ redRes p, ‖G_gauss p (a₁ * (q' * q')) / (Nat.totient p : ℂ)‖ ^ 2) =
            ∑ a₁ ∈ redRes p, ‖G_gauss p a₁ / (Nat.totient p : ℂ)‖ ^ 2 := by
          let f : ℕ → ℕ := fun a => (a * (q' * q')) % p
          have hmp : ∀ a ∈ redRes p, f a ∈ redRes p := by
            intro a ha
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp.pos), ?_⟩
            have hmod : Nat.gcd ((a * (q' * q')) % p) p = Nat.gcd (a * (q' * q')) p := by
              rw [← Nat.gcd_rec, Nat.gcd_comm]
            exact hmod.trans ((Finset.mem_filter.mp ha).2.mul_left hcop_q'2)
          have hnj : Set.InjOn f (redRes p : Set ℕ) := by
            intro x hx y hy heq
            have hxlt : x < p := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
            have hylt : y < p := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
            have hc := Nat.ModEq.cancel_right_of_coprime hcop_q'2.symm heq
            rw [Nat.ModEq, Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] at hc; exact hc
          have him : (redRes p).image f = redRes p :=
            Finset.eq_of_subset_of_card_le
              (fun x hx => by obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; exact hmp a ha)
              (by rw [Finset.card_image_of_injOn hnj])
          conv_rhs => rw [← him, Finset.sum_image (fun x hx y hy h => hnj hx hy h)]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [G_gauss_mod p _ _ hp.pos (Nat.mod_mod _ p).symm]
        rw [hbi]
        have hdiv : ∀ a ∈ redRes p,
            ‖G_gauss p a / (Nat.totient p : ℂ)‖ ^ 2 = ‖G_gauss p a‖ ^ 2 / ((p : ℝ) - 1) ^ 2 := by
          intro a _
          rw [norm_div, div_pow, Complex.norm_natCast, Nat.totient_prime hp,
            Nat.cast_sub hp.one_lt.le, Nat.cast_one]
        rw [Finset.sum_congr rfl hdiv, ← Finset.sum_div, sum_norm_sq_G_gauss_prime hp hp2]
        have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          linarith
        field_simp [hp1_ne]
      have hs2 : (∑ a₂ ∈ redRes q', ‖G_gauss q' (a₂ * (p * p)) / (Nat.totient q' : ℂ)‖ ^ 2) =
          ∏ r ∈ q'.primeFactors, (((r : ℝ) + 1) / ((r : ℝ) - 1)) := by
        have hbi : (∑ a₂ ∈ redRes q', ‖G_gauss q' (a₂ * (p * p)) / (Nat.totient q' : ℂ)‖ ^ 2) =
            ∑ a₂ ∈ redRes q', ‖G_gauss q' a₂ / (Nat.totient q' : ℂ)‖ ^ 2 := by
          let f : ℕ → ℕ := fun a => (a * (p * p)) % q'
          have hmp : ∀ a ∈ redRes q', f a ∈ redRes q' := by
            intro a ha
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq'_pos), ?_⟩
            have hmod : Nat.gcd ((a * (p * p)) % q') q' = Nat.gcd (a * (p * p)) q' := by
              rw [← Nat.gcd_rec, Nat.gcd_comm]
            exact hmod.trans ((Finset.mem_filter.mp ha).2.mul_left hcop_p2)
          have hnj : Set.InjOn f (redRes q' : Set ℕ) := by
            intro x hx y hy heq
            have hxlt : x < q' := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
            have hylt : y < q' := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
            have hc := Nat.ModEq.cancel_right_of_coprime hcop_p2.symm heq
            rw [Nat.ModEq, Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] at hc; exact hc
          have him : (redRes q').image f = redRes q' :=
            Finset.eq_of_subset_of_card_le
              (fun x hx => by obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; exact hmp a ha)
              (by rw [Finset.card_image_of_injOn hnj])
          conv_rhs => rw [← him, Finset.sum_image (fun x hx y hy h => hnj hx hy h)]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [G_gauss_mod q' _ _ hq'_pos (Nat.mod_mod _ q').symm]
        rw [hbi]
        exact ih q' hq'_lt hq'_pos hq'_odd hq'_sq
      have hpf : (p * q').primeFactors = insert p q'.primeFactors := by
        rw [Nat.primeFactors_mul hp.ne_zero hq'_pos.ne', hp.primeFactors]; simp
      have hp_notmem : p ∉ q'.primeFactors := fun h => hndvd (Nat.dvd_of_mem_primeFactors h)
      rw [hs1, hs2, hpf, Finset.prod_insert hp_notmem]

private lemma natPrime_dvd_finset_prod {p : ℕ} (hp : p.Prime) {S : Finset ℕ}
    (hdvd : p ∣ ∏ r ∈ S, r) : ∃ r ∈ S, p ∣ r := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact (hp.not_dvd_one hdvd).elim
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨r, hrs, hpr⟩ := ih hps
      exact ⟨r, Finset.mem_insert_of_mem hrs, hpr⟩

private lemma prod_rpow_eq_rpow_prod (S : Finset ℕ) (x : ℝ) :
    (∏ p ∈ S, (p : ℝ) ^ x) = (∏ p ∈ S, (p : ℝ)) ^ x := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
      Real.mul_rpow (Nat.cast_nonneg a) (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))]

lemma sum_divisors_G_gauss_sq_odd {d b : ℕ} (hd : 0 < d) (hodd : Odd d) (hcop : Nat.Coprime b d) :
    (∑ q₁ ∈ d.divisors.filter Squarefree, ∑ a₁ ∈ redRes q₁,
        ‖G_gauss q₁ (a₁ * b) / (Nat.totient q₁ : ℂ)‖ ^ 2) =
      (2 : ℝ) ^ d.primeFactors.card * (d : ℝ) / (Nat.totient d : ℝ) := by
  -- Bijection between d.divisors.filter Squarefree and powerset of d.primeFactors
  have hbij : (∑ q₁ ∈ d.divisors.filter Squarefree,
      ∏ p ∈ q₁.primeFactors, (((p : ℝ) + 1) / ((p : ℝ) - 1))) =
      ∏ p ∈ d.primeFactors, (1 + ((p : ℝ) + 1) / ((p : ℝ) - 1)) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_nbij' (fun q₁ => q₁.primeFactors) (fun S => ∏ p ∈ S, p)
      (fun q₁ hq₁ => ?_) (fun S hS => ?_) (fun q₁ hq₁ => ?_) (fun S hS => ?_) (fun q₁ _ => rfl)
    · rw [Finset.mem_powerset]
      exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hq₁).1) hd.ne'
    · have hS_sub : S ⊆ d.primeFactors := Finset.mem_powerset.mp hS
      have hprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hS_sub hp)
      have hsq : Squarefree (∏ p ∈ S, p) := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hp hp2
        have hmem : p ∈ S := by
          have hp_dvd : p ∣ ∏ r ∈ S, r := dvd_trans (dvd_mul_left p p) hp2
          obtain ⟨r, hrS, hpr⟩ := natPrime_dvd_finset_prod hp hp_dvd
          rwa [(Nat.prime_dvd_prime_iff_eq hp (hprime r hrS)).mp hpr]
        rw [← Finset.mul_prod_erase S _ hmem] at hp2
        have hp_dvd_rest : p ∣ ∏ r ∈ S.erase p, r :=
          (mul_dvd_mul_iff_left hp.ne_zero).mp hp2
        obtain ⟨r, hr_er, hpr⟩ := natPrime_dvd_finset_prod hp hp_dvd_rest
        have heq := (Nat.prime_dvd_prime_iff_eq hp (hprime r (Finset.mem_of_mem_erase hr_er))).mp hpr
        exact (Finset.ne_of_mem_erase hr_er) heq.symm
      have hdvd : (∏ p ∈ S, p) ∣ d := by
        have hprod_d : (∏ p ∈ d.primeFactors, p) ∣ d := Nat.prod_primeFactors_dvd d
        have hsub_dvd : (∏ p ∈ S, p) ∣ ∏ p ∈ d.primeFactors, p :=
          Finset.prod_dvd_prod_of_subset S d.primeFactors _ hS_sub
        exact hsub_dvd.trans hprod_d
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hd.ne'⟩, hsq⟩
    · exact Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hq₁).2
    · have hS_sub : S ⊆ d.primeFactors := Finset.mem_powerset.mp hS
      have hprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hS_sub hp)
      ext p
      rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hp_dvd, _⟩
        obtain ⟨r, hrS, hpr⟩ := natPrime_dvd_finset_prod hp hp_dvd
        rwa [(Nat.prime_dvd_prime_iff_eq hp (hprime r hrS)).mp hpr]
      · intro hpS
        refine ⟨hprime p hpS, Finset.dvd_prod_of_mem _ hpS, ?_⟩
        exact Finset.prod_ne_zero_iff.mpr (fun r hr => (hprime r hr).ne_zero)
  have hsum_eq : (∑ q₁ ∈ d.divisors.filter Squarefree, ∑ a₁ ∈ redRes q₁,
      ‖G_gauss q₁ (a₁ * b) / (Nat.totient q₁ : ℂ)‖ ^ 2) =
      ∑ q₁ ∈ d.divisors.filter Squarefree, ∏ p ∈ q₁.primeFactors, (((p : ℝ) + 1) / ((p : ℝ) - 1)) := by
    refine Finset.sum_congr rfl (fun q₁ hq₁ => ?_)
    have hq1_dvd : q₁ ∣ d := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hq₁).1
    have hq1_sq : Squarefree q₁ := (Finset.mem_filter.mp hq₁).2
    have hq1_pos : 0 < q₁ := Nat.pos_of_dvd_of_pos hq1_dvd hd
    have hq1_odd : Odd q₁ := by
      rw [Nat.odd_iff]; by_contra h
      have h2q : 2 ∣ q₁ := Nat.dvd_of_mod_eq_zero (by omega)
      have h2d : 2 ∣ d := h2q.trans hq1_dvd
      obtain ⟨k, hk⟩ := hodd; omega
    exact sum_redRes_norm_G_gauss_sq_odd_sqfree hq1_pos hq1_odd hq1_sq
      (hcop.coprime_dvd_right hq1_dvd)
  rw [hsum_eq, hbij]
  have hprod_simp : (∏ p ∈ d.primeFactors, (1 + ((p : ℝ) + 1) / ((p : ℝ) - 1))) =
      ∏ p ∈ d.primeFactors, (2 * ((p : ℝ) / ((p : ℝ) - 1))) := by
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]
    ring
  rw [hprod_simp, Finset.prod_mul_distrib, Finset.prod_const]
  have htot : (Nat.totient d : ℝ) = (d : ℝ) * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) := by
    have h := Nat.totient_eq_mul_prod_factors d
    have hQ : ((Nat.totient d : ℚ) : ℝ) = ((d : ℚ) * ∏ p ∈ d.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) := by
      exact_mod_cast h
    push_cast at hQ
    simpa [one_div] using hQ
  have htot_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hprod_inv : (∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) *
      (∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one (fun p hp => ?_)
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
  have hratio : (∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) = (d : ℝ) / (Nat.totient d : ℝ) := by
    rw [eq_div_iff htot_pos.ne', htot]
    calc (∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) *
          ((d : ℝ) * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)))
        = (d : ℝ) * ((∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) *
            (∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)))) := by ring
      _ = (d : ℝ) := by rw [hprod_inv, mul_one]
  rw [hratio]
  ring

private lemma two_pow_primeFactors_mul_div_totient_le {n : ℕ} (hn : 0 < n) :
    (2 : ℝ) ^ n.primeFactors.card * (n : ℝ) / (Nat.totient n : ℝ) ≤
      (4 : ℝ) ^ n.primeFactors.card := by
  have htot : (Nat.totient n : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
    have h := Nat.totient_eq_mul_prod_factors n
    have hQ : ((Nat.totient n : ℚ) : ℝ) =
        ((n : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) := by exact_mod_cast h
    push_cast at hQ
    simpa [one_div] using hQ
  have htot_pos : (0 : ℝ) < (Nat.totient n : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hn
  have hprod_ge : (1 / 2 : ℝ) ^ n.primeFactors.card ≤
      ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  rw [div_le_iff₀ htot_pos, htot]
  have h4 : (4 : ℝ) ^ n.primeFactors.card * (1 / 2 : ℝ) ^ n.primeFactors.card =
      (2 : ℝ) ^ n.primeFactors.card := by
    rw [← mul_pow]; norm_num
  have hmul := mul_le_mul_of_nonneg_left hprod_ge
    (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ n.primeFactors.card * (n : ℝ))
  nlinarith

private def K_g3 : ℝ := (4 : ℝ) ^ 257

private lemma four_pow_primeFactors_le {n g : ℕ} (hg : 0 < g) (hdvd_ng : n ∣ g) :
    (4 : ℝ) ^ n.primeFactors.card ≤ K_g3 * (g : ℝ) ^ ((1 : ℝ) / 4) := by
  let P1 := n.primeFactors.filter (fun p => p < 256)
  let P2 := n.primeFactors.filter (fun p => ¬ p < 256)
  have hsplit : n.primeFactors.card = P1.card + P2.card := by
    exact (Finset.card_filter_add_card_filter_not (s := n.primeFactors)
      (p := fun p => p < 256)).symm
  rw [hsplit, pow_add]
  have hP1 : (4 : ℝ) ^ P1.card ≤ K_g3 := by
    dsimp only [K_g3]
    refine pow_le_pow_right₀ (by norm_num) ?_
    have hsub : P1 ⊆ Finset.range 256 := fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    have hle : P1.card ≤ 256 := (Finset.card_le_card hsub).trans_eq (Finset.card_range 256)
    omega
  have h4eq : (4 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hP2 : (4 : ℝ) ^ P2.card ≤ (g : ℝ) ^ ((1 : ℝ) / 4) := by
    have hprod_le : (4 : ℝ) ^ P2.card ≤ (∏ p ∈ P2, (p : ℝ)) ^ ((1 : ℝ) / 4) := by
      rw [← Finset.prod_const, ← prod_rpow_eq_rpow_prod]
      refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun p hp => ?_)
      have hp256 : (256 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (not_lt.mp (Finset.mem_filter.mp hp).2)
      calc (4 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 4) := h4eq
        _ ≤ (p : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) hp256 (by norm_num)
    have hdvd : (∏ p ∈ P2, p) ∣ g := by
      have h1 : (∏ p ∈ P2, p) ∣ ∏ p ∈ n.primeFactors, p :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
      have h2 : (∏ p ∈ n.primeFactors, p) ∣ n := Nat.prod_primeFactors_dvd n
      exact h1.trans (h2.trans hdvd_ng)
    have hle_g : (∏ p ∈ P2, (p : ℝ)) ≤ (g : ℝ) := by
      have hnat : (∏ p ∈ P2, p) ≤ g := Nat.le_of_dvd hg hdvd
      rw [← Nat.cast_prod]
      exact_mod_cast hnat
    exact hprod_le.trans (Real.rpow_le_rpow (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))
      hle_g (by norm_num))
  exact mul_le_mul hP1 hP2 (by positivity) (by dsimp only [K_g3]; positivity)

lemma sum_G_gauss_sq_dvd_g3 :
    ∃ C_g3 : ℝ, 0 < C_g3 ∧ ∀ g : ℕ, 1 ≤ g →
      (∑ q ∈ (g ^ 3).divisors.filter (fun q => 2 ≤ q ∧ IsAdm q),
        ∑ a ∈ redRes q, ‖G_gauss q a / (Nat.totient q : ℂ)‖ ^ 2) ≤
        C_g3 * (g : ℝ) ^ ((1 : ℝ) / 4) := by
  let C_g3 : ℝ := 16 * K_g3
  refine ⟨C_g3, by dsimp only [C_g3, K_g3]; positivity, fun g hg => ?_⟩
  set e2 : ℕ := g.factorization 2
  set g_odd : ℕ := g / 2 ^ e2
  have hg_pos : 0 < g := by omega
  have h2_dvd : 2 ^ e2 ∣ g := Nat.ordProj_dvd g 2
  have hg_eq : g = 2 ^ e2 * g_odd := (Nat.mul_div_cancel' h2_dvd).symm
  have hgodd_pos : 0 < g_odd := by
    rcases Nat.eq_zero_or_pos g_odd with h0 | hpos
    · rw [h0] at hg_eq; simp at hg_eq; omega
    · exact hpos
  have hgodd_odd : Odd g_odd := by
    rw [Nat.odd_iff]; by_contra h
    have h2m : 2 ∣ g_odd := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨t, ht⟩ := h2m
    have h2e1 : 2 ^ (e2 + 1) ∣ g := ⟨t, by rw [hg_eq, ht, pow_succ]; ring⟩
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hg_pos.ne').mp h2e1
    omega
  -- Every admissible q ∣ g^3 writes as 2^e * m with e ≤ 3 and m ∣ g_odd squarefree
  let S_prod : Finset (ℕ × ℕ) := Finset.range 4 ×ˢ g_odd.divisors.filter Squarefree
  have hsub : (g ^ 3).divisors.filter (fun q => 2 ≤ q ∧ IsAdm q) ⊆
      S_prod.image (fun em => 2 ^ em.1 * em.2) := by
    intro q hq
    obtain ⟨hq_div, _, e, he3, m, hm_odd, hm_sq, rfl⟩ := Finset.mem_filter.mp hq
    have hqdvd : 2 ^ e * m ∣ g ^ 3 := Nat.dvd_of_mem_divisors hq_div
    have hmdvd_g3 : m ∣ g ^ 3 := dvd_trans (dvd_mul_left m (2 ^ e)) hqdvd
    have hmdvd_g : m ∣ g := by
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hq_div
        · exact hpos
      rw [← Nat.prod_primeFactors_of_squarefree hm_sq]
      have hsub_pf : m.primeFactors ⊆ g.primeFactors := by
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hpg3 : p ∣ g ^ 3 := (Nat.dvd_of_mem_primeFactors hp).trans hmdvd_g3
        exact Nat.mem_primeFactors.mpr ⟨hpr, hpr.dvd_of_dvd_pow hpg3, hg_pos.ne'⟩
      exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub_pf).trans (Nat.prod_primeFactors_dvd g)
    have hmdvd_odd : m ∣ g_odd := by
      have hcop : Nat.Coprime m (2 ^ (g.factorization 2)) := by
        have h2ndvd : ¬ 2 ∣ m := by intro h; obtain ⟨k, hk⟩ := hm_odd; omega
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2ndvd).symm.pow_right _
      rw [hg_eq] at hmdvd_g
      exact hcop.dvd_of_dvd_mul_left hmdvd_g
    exact Finset.mem_image.mpr ⟨(e, m),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hmdvd_odd, hgodd_pos.ne'⟩, hm_sq⟩⟩, rfl⟩
  have hsum_le1 : (∑ q ∈ (g ^ 3).divisors.filter (fun q => 2 ≤ q ∧ IsAdm q),
      ∑ a ∈ redRes q, ‖G_gauss q a / (Nat.totient q : ℂ)‖ ^ 2) ≤
      ∑ em ∈ S_prod, ∑ a ∈ redRes (2 ^ em.1 * em.2),
        ‖G_gauss (2 ^ em.1 * em.2) a / (Nat.totient (2 ^ em.1 * em.2) : ℂ)‖ ^ 2 := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun q => ∑ a ∈ redRes q, ‖G_gauss q a / (Nat.totient q : ℂ)‖ ^ 2) hsub
      (fun _ _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have h2 := Finset.sum_image_le_of_nonneg
      (f := fun q => ∑ a ∈ redRes q, ‖G_gauss q a / (Nat.totient q : ℂ)‖ ^ 2)
      (g := fun em : ℕ × ℕ => 2 ^ em.1 * em.2) (s := S_prod)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    exact h1.trans h2
  -- For each (e, m) ∈ S_prod, bound the sum over a ∈ redRes (2^e * m) by 4 * ∏_{p|m} (p+1)/(p-1)
  have hterm : ∀ em ∈ S_prod,
      (∑ a ∈ redRes (2 ^ em.1 * em.2),
        ‖G_gauss (2 ^ em.1 * em.2) a / (Nat.totient (2 ^ em.1 * em.2) : ℂ)‖ ^ 2) ≤
      4 * ∑ a₂ ∈ redRes em.2, ‖G_gauss em.2 (a₂ * (2 ^ em.1)) / (Nat.totient em.2 : ℂ)‖ ^ 2 := by
    intro em hem
    obtain ⟨he, hm⟩ := Finset.mem_product.mp hem
    have he4 : em.1 < 4 := Finset.mem_range.mp he
    have hmdvd : em.2 ∣ g_odd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1
    have hm_sq : Squarefree em.2 := (Finset.mem_filter.mp hm).2
    have hm_pos : 0 < em.2 := Nat.pos_of_dvd_of_pos hmdvd hgodd_pos
    have hm_odd : Odd em.2 := by
      rw [Nat.odd_iff]; by_contra h
      have h2m : 2 ∣ em.2 := Nat.dvd_of_mod_eq_zero (by omega)
      have h2g : 2 ∣ g_odd := h2m.trans hmdvd
      obtain ⟨k, hk⟩ := hgodd_odd; omega
    have h2e_pos : 0 < 2 ^ em.1 := pow_pos (by omega) em.1
    have hcop2m : Nat.Coprime (2 ^ em.1) em.2 := by
      have h2ndvd : ¬ 2 ∣ em.2 := by intro h; obtain ⟨k, hk⟩ := hm_odd; omega
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2ndvd).pow_left em.1
    -- Map a ∈ redRes (2^e * m) ↦ (a % 2^e, a % m) ∈ redRes (2^e) × redRes m
    let split : ℕ → ℕ × ℕ := fun a => (a % 2 ^ em.1, a % em.2)
    have hmaps : ∀ a ∈ redRes (2 ^ em.1 * em.2), split a ∈ redRes (2 ^ em.1) ×ˢ redRes em.2 := by
      intro a ha
      have ha_cop : Nat.Coprime a (2 ^ em.1 * em.2) := (Finset.mem_filter.mp ha).2
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ h2e_pos), ?_⟩
        have hmod : Nat.gcd (a % 2 ^ em.1) (2 ^ em.1) = Nat.gcd a (2 ^ em.1) := by
          rw [← Nat.gcd_rec, Nat.gcd_comm]
        exact hmod.trans (ha_cop.coprime_dvd_right (dvd_mul_right _ _))
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hm_pos), ?_⟩
        have hmod : Nat.gcd (a % em.2) em.2 = Nat.gcd a em.2 := by
          rw [← Nat.gcd_rec, Nat.gcd_comm]
        exact hmod.trans (ha_cop.coprime_dvd_right (dvd_mul_left _ _))
    have hinj : Set.InjOn split (redRes (2 ^ em.1 * em.2) : Set ℕ) := by
      intro x hx y hy hxy
      have hx_lt : x < 2 ^ em.1 * em.2 := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      have hy_lt : y < 2 ^ em.1 * em.2 := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
      have h1 : x ≡ y [MOD 2 ^ em.1] := congrArg Prod.fst hxy
      have h2 : x ≡ y [MOD em.2] := congrArg Prod.snd hxy
      have h12 := (Nat.modEq_and_modEq_iff_modEq_mul hcop2m).mp ⟨h1, h2⟩
      rw [Nat.ModEq, Nat.mod_eq_of_lt hx_lt, Nat.mod_eq_of_lt hy_lt] at h12
      exact h12
    have hterm_a : ∀ a ∈ redRes (2 ^ em.1 * em.2),
        ‖G_gauss (2 ^ em.1 * em.2) a / (Nat.totient (2 ^ em.1 * em.2) : ℂ)‖ ^ 2 ≤
          ‖G_gauss em.2 ((a % em.2) * 2 ^ em.1) / (Nat.totient em.2 : ℂ)‖ ^ 2 := by
      intro a _
      rw [G_gauss_mul (2 ^ em.1) em.2 a h2e_pos hm_pos hcop2m, Nat.totient_mul hcop2m]
      push_cast
      rw [mul_div_mul_comm, norm_mul, mul_pow]
      have h1 : ‖G_gauss (2 ^ em.1) (a * em.2) / (Nat.totient (2 ^ em.1) : ℂ)‖ ^ 2 ≤ 1 := by
        rw [norm_div, Complex.norm_natCast]
        have htriv : ‖G_gauss (2 ^ em.1) (a * em.2)‖ ≤ (Nat.totient (2 ^ em.1) : ℝ) := by
          rw [G_gauss_eq_sum_redRes]
          calc ‖∑ r ∈ redRes (2 ^ em.1), ePhase _‖
              ≤ ∑ r ∈ redRes (2 ^ em.1), ‖ePhase _‖ := norm_sum_le _ _
            _ = (Nat.totient (2 ^ em.1) : ℝ) := by simp [norm_ePhase, card_redRes]
        have hphi : (0 : ℝ) < (Nat.totient (2 ^ em.1) : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr h2e_pos
        have hdiv : ‖G_gauss (2 ^ em.1) (a * em.2)‖ / (Nat.totient (2 ^ em.1) : ℝ) ≤ 1 :=
          (div_le_one hphi).mpr htriv
        nlinarith [div_nonneg (norm_nonneg (G_gauss (2 ^ em.1) (a * em.2))) hphi.le]
      have hm_eq : (a * 2 ^ em.1) % em.2 = ((a % em.2) * 2 ^ em.1) % em.2 := by
        simp [Nat.mul_mod]
      rw [G_gauss_mod em.2 _ _ hm_pos hm_eq]
      nlinarith [sq_nonneg ‖G_gauss em.2 ((a % em.2) * 2 ^ em.1) / (Nat.totient em.2 : ℂ)‖]
    calc (∑ a ∈ redRes (2 ^ em.1 * em.2),
            ‖G_gauss (2 ^ em.1 * em.2) a / (Nat.totient (2 ^ em.1 * em.2) : ℂ)‖ ^ 2)
        ≤ ∑ a ∈ redRes (2 ^ em.1 * em.2),
            ‖G_gauss em.2 ((split a).2 * 2 ^ em.1) / (Nat.totient em.2 : ℂ)‖ ^ 2 :=
          Finset.sum_le_sum hterm_a
      _ = ∑ p ∈ (redRes (2 ^ em.1 * em.2)).image split,
            ‖G_gauss em.2 (p.2 * 2 ^ em.1) / (Nat.totient em.2 : ℂ)‖ ^ 2 :=
          (Finset.sum_image (f := fun p : ℕ × ℕ =>
            ‖G_gauss em.2 (p.2 * 2 ^ em.1) / (Nat.totient em.2 : ℂ)‖ ^ 2)
            (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ ∑ p ∈ redRes (2 ^ em.1) ×ˢ redRes em.2,
            ‖G_gauss em.2 (p.2 * 2 ^ em.1) / (Nat.totient em.2 : ℂ)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun p hp => by obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp; exact hmaps a ha)
            (fun _ _ _ => sq_nonneg _)
      _ = (Nat.totient (2 ^ em.1) : ℝ) *
            ∑ a₂ ∈ redRes em.2, ‖G_gauss em.2 (a₂ * 2 ^ em.1) / (Nat.totient em.2 : ℂ)‖ ^ 2 := by
          rw [Finset.sum_product]
          simp only [Finset.sum_const, card_redRes, nsmul_eq_mul]
      _ ≤ 4 * ∑ a₂ ∈ redRes em.2, ‖G_gauss em.2 (a₂ * 2 ^ em.1) / (Nat.totient em.2 : ℂ)‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
          have hphi4 : Nat.totient (2 ^ em.1) ≤ 4 := by
            interval_cases em.1 <;> decide
          exact_mod_cast hphi4
  -- Sum over e ∈ range 4 and m ∈ g_odd.divisors.filter Squarefree
  have hsum_le2 : (∑ em ∈ S_prod,
      ∑ a ∈ redRes (2 ^ em.1 * em.2),
        ‖G_gauss (2 ^ em.1 * em.2) a / (Nat.totient (2 ^ em.1 * em.2) : ℂ)‖ ^ 2) ≤
      16 * ((2 : ℝ) ^ g_odd.primeFactors.card * (g_odd : ℝ) / (Nat.totient g_odd : ℝ)) := by
    have hinner : ∀ e ∈ Finset.range 4,
        (∑ m ∈ g_odd.divisors.filter Squarefree,
          4 * ∑ a₂ ∈ redRes m, ‖G_gauss m (a₂ * 2 ^ e) / (Nat.totient m : ℂ)‖ ^ 2) =
        4 * ((2 : ℝ) ^ g_odd.primeFactors.card * (g_odd : ℝ) / (Nat.totient g_odd : ℝ)) := by
      intro e _
      rw [← Finset.mul_sum]
      congr 1
      have hcop2 : Nat.Coprime (2 ^ e) g_odd := by
        have h2ndvd : ¬ 2 ∣ g_odd := by intro h; obtain ⟨k, hk⟩ := hgodd_odd; omega
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2ndvd).pow_left e
      exact sum_divisors_G_gauss_sq_odd hgodd_pos hgodd_odd hcop2
    calc (∑ em ∈ S_prod,
            ∑ a ∈ redRes (2 ^ em.1 * em.2),
              ‖G_gauss (2 ^ em.1 * em.2) a / (Nat.totient (2 ^ em.1 * em.2) : ℂ)‖ ^ 2)
        ≤ ∑ em ∈ S_prod,
            4 * ∑ a₂ ∈ redRes em.2, ‖G_gauss em.2 (a₂ * 2 ^ em.1) / (Nat.totient em.2 : ℂ)‖ ^ 2 :=
          Finset.sum_le_sum hterm
      _ = ∑ e ∈ Finset.range 4, ∑ m ∈ g_odd.divisors.filter Squarefree,
            4 * ∑ a₂ ∈ redRes m, ‖G_gauss m (a₂ * 2 ^ e) / (Nat.totient m : ℂ)‖ ^ 2 := by
          dsimp only [S_prod]
          rw [Finset.sum_product]
      _ = ∑ _e ∈ Finset.range 4,
            4 * ((2 : ℝ) ^ g_odd.primeFactors.card * (g_odd : ℝ) / (Nat.totient g_odd : ℝ)) :=
          Finset.sum_congr rfl hinner
      _ = 16 * ((2 : ℝ) ^ g_odd.primeFactors.card * (g_odd : ℝ) / (Nat.totient g_odd : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  -- Bound 2^ω(g_odd) * g_odd / φ(g_odd) ≤ 4^ω(g_odd) ≤ K_g3 * g^(1/4)
  have htot_ratio := two_pow_primeFactors_mul_div_totient_le hgodd_pos
  have hdvd_odd_g : g_odd ∣ g := by rw [hg_eq]; exact dvd_mul_left g_odd _
  have h4pow_le := four_pow_primeFactors_le (n := g_odd) hg_pos hdvd_odd_g
  calc (∑ q ∈ (g ^ 3).divisors.filter (fun q => 2 ≤ q ∧ IsAdm q),
          ∑ a ∈ redRes q, ‖G_gauss q a / (Nat.totient q : ℂ)‖ ^ 2)
      ≤ 16 * ((2 : ℝ) ^ g_odd.primeFactors.card * (g_odd : ℝ) / (Nat.totient g_odd : ℝ)) :=
        hsum_le1.trans hsum_le2
    _ ≤ 16 * (4 : ℝ) ^ g_odd.primeFactors.card := mul_le_mul_of_nonneg_left htot_ratio (by norm_num)
    _ ≤ 16 * (K_g3 * (g : ℝ) ^ ((1 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left h4pow_le (by norm_num)
    _ = C_g3 * (g : ℝ) ^ ((1 : ℝ) / 4) := by dsimp only [C_g3]; ring

end

end Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares
