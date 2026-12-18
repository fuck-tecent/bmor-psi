import Mathlib

/- Adapted from dsquirrel's Apache-2.0 formalization of the Colton bound.
https://lefttosolve.com/p/OeisA111291.colton_conjecture
Refactorability definitions by The Formal Conjectures Authors, Apache-2.0. -/

namespace Nat
def IsRefactorable (n : ℕ) : Prop :=
  1 ≤ n ∧ n.divisors.card ∣ n

instance instDecidablePredIsRefactorable : DecidablePred IsRefactorable :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))
end Nat

namespace OeisA111291
def countRefactorableNat (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m).filter Nat.IsRefactorable).card
end OeisA111291

/- ===================== Mod1_Chebyshev.lean ===================== -/

/-
Module 1: Elementary periodic Chebyshev-Sylvester bounds (`D = 2520`) for `ψ` and `θ`.
-/

namespace ColtonChebyshev

open Finset Real Chebyshev ArithmeticFunction

/- ### Part 1: Elementary logarithm bounds (`log 2, log 3, log 5, log 7, log 50`) -/

private lemma log_seven_bounds :
    (1.945910148 : ℝ) < Real.log 7 ∧ Real.log 7 < 1.945910150 := by
  have h1 := Real.abs_log_sub_add_sum_range_le (x := (1 / 8 : ℝ)) (by norm_num) 10
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1
  norm_num at h1
  have hlog7 : Real.log 7 = 3 * Real.log 2 + Real.log (7 / 8) := by
    have hmul : (7 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * (7 / 8) := by norm_num
    rw [hmul, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    norm_num
  rw [abs_le] at h1
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  constructor <;> linarith

private lemma log_le_quarter_rpow {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ (4 / 50 : ℝ) * x ^ ((1 : ℝ) / 4) + 11.65 := by
  have h50 : Real.log 50 < 3.9125 := by
    have hmul : (50 : ℝ) = 2 * 5 ^ (2 : ℕ) := by norm_num
    rw [hmul, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have := Real.log_two_lt_d9
    have := Real.log_five_lt_d9
    norm_num at *
    linarith
  have hy : 0 < x ^ ((1 : ℝ) / 4) / 50 := by positivity
  have hsub := Real.log_le_sub_one_of_pos hy
  rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hx] at hsub
  linarith

/- ### Part 2: Stirling's elementary bound for `T(x) = ∑_{1 ≤ m ≤ ⌊x⌋} log m` -/

noncomputable def T (x : ℝ) : ℝ := ∑ m ∈ Icc 1 ⌊x⌋₊, Real.log m

private lemma T_nat_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n + 1 ≤ T n ∧
    T n ≤ (n : ℝ) * Real.log n - n + 1 + Real.log n := by
  have hT (k : ℕ) : T k = ∑ m ∈ Icc 1 k, Real.log m := by
    simp [T]
  rw [hT]
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    push_cast
    constructor
    · have h1 : Real.log (((k : ℝ) + 1) / k) ≤ ((k : ℝ) + 1) / k - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at h1
      have h2 : (k : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log k) ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_left h1 hk_pos.le
        have : (k : ℝ) * (((k : ℝ) + 1) / k - 1) = 1 := by field_simp; ring
        linarith
      linarith [ih.1]
    · have h1 : Real.log ((k : ℝ) / ((k : ℝ) + 1)) ≤ (k : ℝ) / ((k : ℝ) + 1) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
      have h2 : ((k : ℝ) + 1) * (Real.log k - Real.log ((k : ℝ) + 1)) ≤ -1 := by
        have hmul := mul_le_mul_of_nonneg_left h1 hk1_pos.le
        have : ((k : ℝ) + 1) * ((k : ℝ) / ((k : ℝ) + 1) - 1) = -1 := by field_simp; ring
        linarith
      linarith [ih.2]

private lemma T_stirling {x : ℝ} (hx : 1 ≤ x) :
    |T x - (x * Real.log x - x + 1)| ≤ Real.log x := by
  set n : ℕ := ⌊x⌋₊
  have hn1 : 1 ≤ n := (Nat.one_le_floor_iff x).mpr hx
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx_pos : (0 : ℝ) < x := by linarith
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxn1 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hTn : T x = T n := by simp [T, n]
  obtain ⟨hlo, hhi⟩ := T_nat_bounds hn1
  rw [hTn]
  have hlogN_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlogN_le : Real.log n ≤ Real.log x := Real.log_le_log hn_pos hnx
  -- f(n) ≤ f(x) via log(n/x) ≤ n/x - 1
  have hf_le : (n : ℝ) * Real.log n - n + 1 ≤ x * Real.log x - x + 1 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) / x by positivity)
    rw [Real.log_div hn_pos.ne' hx_pos.ne'] at h1
    have h2 : x * (Real.log n - Real.log x) ≤ (n : ℝ) - x := by
      have hmul := mul_le_mul_of_nonneg_left h1 hx_pos.le
      have : x * ((n : ℝ) / x - 1) = (n : ℝ) - x := by field_simp
      linarith
    have h3 : (x - n) * Real.log n ≥ 0 := mul_nonneg (by linarith) hlogN_nonneg
    nlinarith
  -- f(x) - f(n) ≤ log x via log(x/n) ≤ x/n - 1
  have hf_diff : (x * Real.log x - x + 1) - ((n : ℝ) * Real.log n - n + 1) ≤ Real.log x := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < x / n by positivity)
    rw [Real.log_div hx_pos.ne' hn_pos.ne'] at h1
    have h2 : (n : ℝ) * (Real.log x - Real.log n) ≤ x - n := by
      have hmul := mul_le_mul_of_nonneg_left h1 hn_pos.le
      have : (n : ℝ) * (x / n - 1) = x - n := by field_simp
      linarith
    have h3 : (x - n) * Real.log x ≤ 1 * Real.log x :=
      mul_le_mul_of_nonneg_right (by linarith) hlogx_nonneg
    nlinarith
  rw [abs_le]
  constructor <;> linarith

/- ### Part 3: The Chebyshev identity `T(x) = ∑_{k=1}^{⌊x⌋} ψ(x/k)` and Abel summation -/

private lemma floor_div_natCast_eq {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    ⌊x / (k : ℝ)⌋₊ = ⌊x⌋₊ / k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
  have hk_posR : (0 : ℝ) < k := by exact_mod_cast hk_pos
  apply le_antisymm
  · rw [Nat.le_div_iff_mul_le hk_pos]
    have h1 : (⌊x / (k : ℝ)⌋₊ : ℝ) ≤ x / k := Nat.floor_le (by positivity)
    have h2 : ((⌊x / (k : ℝ)⌋₊ * k : ℕ) : ℝ) ≤ x := by
      push_cast
      exact (le_div_iff₀ hk_posR).mp h1
    exact Nat.le_floor h2
  · apply Nat.le_floor
    rw [le_div_iff₀ hk_posR]
    calc ((⌊x⌋₊ / k : ℕ) : ℝ) * k = ((⌊x⌋₊ / k * k : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ k
      _ ≤ x := Nat.floor_le hx

private lemma T_eq_sum_psi {x : ℝ} (hx : 0 ≤ x) :
    T x = ∑ k ∈ Icc 1 ⌊x⌋₊, ψ (x / k) := by
  set N := ⌊x⌋₊
  have h1 : T x = ∑ m ∈ Icc 1 N, ∑ d ∈ m.divisors, Λ d := by
    unfold T
    refine sum_congr rfl fun m _ => ?_
    exact vonMangoldt_sum.symm
  have h2 : ∑ m ∈ Icc 1 N, ∑ d ∈ m.divisors, Λ d =
      ∑ k ∈ Icc 1 N, ∑ d ∈ Icc 1 (N / k), Λ d := by
    rw [Finset.sum_sigma' (Icc 1 N) (fun m => m.divisors) (fun _ d => Λ d),
        Finset.sum_sigma' (Icc 1 N) (fun k => Icc 1 (N / k)) (fun _ d => Λ d)]
    refine sum_bij (fun p _ => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨m, d⟩ hp
      simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hm1, hmN⟩, hdvd, hm0⟩ := hp
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hq_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd_pos
      have hqN : m / d ≤ N := (Nat.div_le_self m d).trans hmN
      have hdq : d ≤ N / (m / d) := by
        rw [Nat.le_div_iff_mul_le hq_pos]
        have : d * (m / d) = m := Nat.mul_div_cancel' hdvd
        omega
      exact ⟨⟨hq_pos, hqN⟩, ⟨hd_pos, hdq⟩⟩
    · rintro ⟨m₁, d₁⟩ hp₁ ⟨m₂, d₂⟩ hp₂ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨hq, rfl⟩ := heq
      simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp₁ hp₂
      have hm1 : m₁ = d₁ * (m₁ / d₁) := (Nat.mul_div_cancel' hp₁.2.1).symm
      have hm2 : m₂ = d₁ * (m₂ / d₁) := (Nat.mul_div_cancel' hp₂.2.1).symm
      have hm : m₁ = m₂ := by rw [hm1, hm2, hq]
      subst hm; rfl
    · rintro ⟨k, d⟩ hp
      simp only [mem_sigma, mem_Icc] at hp
      obtain ⟨⟨hk1, hkN⟩, ⟨hd1, hdk⟩⟩ := hp
      have hkdN : k * d ≤ N := by
        have := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp hdk
        linarith
      have hkd1 : 1 ≤ k * d := Nat.one_le_iff_ne_zero.mpr (by positivity)
      refine ⟨⟨k * d, d⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_Icc, Nat.mem_divisors]
        exact ⟨⟨hkd1, hkdN⟩, dvd_mul_left d k, by omega⟩
      · simp [Nat.mul_div_cancel _ (by omega : 0 < d)]
    · rintro ⟨m, d⟩ _
      rfl
  rw [h1, h2]
  refine sum_congr rfl fun k _ => ?_
  rw [psi_eq_sum_Icc, floor_div_natCast_eq hx k]
  have hIcc : Icc 0 (N / k) = insert 0 (Icc 1 (N / k)) := by
    ext n; simp only [mem_Icc, mem_insert]
    have : 0 ≤ N / k := Nat.zero_le _
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  simp

private lemma T_div_eq_sum_dvd {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 0 < d) :
    T (x / d) = ∑ k ∈ (Icc 1 ⌊x⌋₊).filter (fun k => d ∣ k), ψ (x / k) := by
  rw [T_eq_sum_psi (by positivity), floor_div_natCast_eq hx d]
  refine sum_bij (fun m _ => d * m) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [mem_Icc, mem_filter] at hm ⊢
    have hdm : d * m ≤ ⌊x⌋₊ := by
      have := (Nat.le_div_iff_mul_le hd).mp hm.2
      linarith
    exact ⟨⟨by nlinarith, hdm⟩, dvd_mul_right d m⟩
  · intro m₁ _ m₂ _ h
    exact Nat.eq_of_mul_eq_mul_left hd h
  · intro k hk
    simp only [mem_filter, mem_Icc] at hk
    obtain ⟨⟨hk1, hkN⟩, m, rfl⟩ := hk
    have hm1 : 1 ≤ m := by
      by_contra h
      have : m = 0 := by omega
      subst this; omega
    have hmN : m ≤ ⌊x⌋₊ / d := (Nat.le_div_iff_mul_le hd).mpr (by linarith)
    exact ⟨m, mem_Icc.mpr ⟨hm1, hmN⟩, rfl⟩
  · intro m _
    push_cast
    rw [div_div]

private lemma abel_sum_Icc (h a : ℕ → ℝ) (N : ℕ) (h0 : h 0 = 0) (ha : a (N + 1) = 0) :
    ∑ k ∈ Icc 1 N, (h k - h (k - 1)) * a k =
      ∑ k ∈ Icc 1 N, h k * (a k - a (k + 1)) := by
  have aux : ∀ M, ∑ k ∈ Icc 1 M, (h k - h (k - 1)) * a k =
      h M * a (M + 1) + ∑ k ∈ Icc 1 M, h k * (a k - a (k + 1)) := by
    intro M
    induction M with
    | zero => simp [h0]
    | succ M ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ M + 1),
          sum_Icc_succ_top (by omega : 1 ≤ M + 1), ih]
      simp only [Nat.add_sub_cancel]
      ring
  rw [aux N, ha]
  ring

/- ### Part 4: Periodic `D = 2520` linear combinations -/

private def evalH (L : List (ℕ × ℤ)) (k : ℕ) : ℤ :=
  L.foldl (fun acc p => acc + p.2 * ((k / p.1 : ℕ) : ℤ)) 0

private lemma evalH_cons_aux (L : List (ℕ × ℤ)) (k : ℕ) (init : ℤ) :
    L.foldl (fun acc p => acc + p.2 * ((k / p.1 : ℕ) : ℤ)) init =
      init + L.foldl (fun acc p => acc + p.2 * ((k / p.1 : ℕ) : ℤ)) 0 := by
  induction L generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + x.2 * ((k / x.1 : ℕ) : ℤ)), ih (x.2 * ((k / x.1 : ℕ) : ℤ))]
    ring

private lemma evalH_eq_sum (L : List (ℕ × ℤ)) (k : ℕ) :
    evalH L k = (L.map (fun p => p.2 * ((k / p.1 : ℕ) : ℤ))).sum := by
  unfold evalH
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, zero_add]
    rw [evalH_cons_aux, ih]

private lemma evalH_zero (L : List (ℕ × ℤ)) : evalH L 0 = 0 := by
  rw [evalH_eq_sum]
  induction L with
  | nil => simp
  | cons x xs ih => simp

private lemma evalH_sub_pred (L : List (ℕ × ℤ)) (hpos : ∀ p ∈ L, 0 < p.1)
    {k : ℕ} (hk : 1 ≤ k) :
    evalH L k - evalH L (k - 1) =
      (L.map (fun p => if p.1 ∣ k then p.2 else 0)).sum := by
  rw [evalH_eq_sum, evalH_eq_sum]
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hxpos : 0 < x.1 := hpos x (List.mem_cons_self ..)
    have hxs := ih (fun p hp => hpos p (List.mem_cons_of_mem _ hp))
    have hdiv : ((k / x.1 : ℕ) : ℤ) - (((k - 1) / x.1 : ℕ) : ℤ) =
        if x.1 ∣ k then 1 else 0 := by
      split_ifs with hd
      · have hstep : k / x.1 = (k - 1) / x.1 + 1 := by
          obtain ⟨q, rfl⟩ := hd
          cases q with
          | zero => simp at hk
          | succ q' =>
            have h1 : (x.1 * (q' + 1)) / x.1 = q' + 1 := Nat.mul_div_cancel_left (q' + 1) hxpos
            have heq : x.1 * (q' + 1) - 1 = x.1 * q' + (x.1 - 1) := by
              rw [Nat.mul_succ]; omega
            have h2 : (x.1 * (q' + 1) - 1) / x.1 = q' := by
              rw [heq, Nat.mul_add_div hxpos, Nat.div_eq_of_lt (by omega : x.1 - 1 < x.1)]
              omega
            rw [h1, h2]
        omega
      · have hstep : k / x.1 = (k - 1) / x.1 := by
          have hmod : k % x.1 ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
          have hlt : k % x.1 < x.1 := Nat.mod_lt k hxpos
          have h1 : k = x.1 * (k / x.1) + k % x.1 := (Nat.div_add_mod k x.1).symm
          have h2 : k - 1 = x.1 * (k / x.1) + (k % x.1 - 1) := by omega
          rw [h2, Nat.mul_add_div hxpos, Nat.div_eq_of_lt (by omega : k % x.1 - 1 < x.1)]
          omega
        omega
    have hmul : x.2 * ((k / x.1 : ℕ) : ℤ) - x.2 * (((k - 1) / x.1 : ℕ) : ℤ) =
        if x.1 ∣ k then x.2 else 0 := by
      calc x.2 * ((k / x.1 : ℕ) : ℤ) - x.2 * (((k - 1) / x.1 : ℕ) : ℤ)
          = x.2 * (((k / x.1 : ℕ) : ℤ) - (((k - 1) / x.1 : ℕ) : ℤ)) := by ring
        _ = x.2 * (if x.1 ∣ k then 1 else 0) := by rw [hdiv]
        _ = if x.1 ∣ k then x.2 else 0 := by split_ifs <;> ring
    linarith

private lemma evalH_add (L : List (ℕ × ℤ)) (D : ℕ)
    (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ D) (k : ℕ) :
    evalH L (k + D) = evalH L k + evalH L D := by
  rw [evalH_eq_sum, evalH_eq_sum, evalH_eq_sum]
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    obtain ⟨hxpos, hxd⟩ := hdvd x (List.mem_cons_self ..)
    have hdiv : (k + D) / x.1 = k / x.1 + D / x.1 := by
      obtain ⟨q, rfl⟩ := hxd
      rw [Nat.add_mul_div_left k q hxpos, Nat.mul_div_cancel_left q hxpos]
    have hxs := ih (fun p hp => hdvd p (List.mem_cons_of_mem _ hp))
    rw [hdiv, hxs]
    push_cast
    ring

private lemma evalH_periodic (L : List (ℕ × ℤ)) (D : ℕ)
    (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ D) (hbal : evalH L D = 0) (k : ℕ) :
    evalH L (k + D) = evalH L k := by
  rw [evalH_add L D hdvd k, hbal, add_zero]

private lemma evalH_mod (L : List (ℕ × ℤ)) (D : ℕ) (_hD : 0 < D)
    (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ D) (hbal : evalH L D = 0) (k : ℕ) :
    evalH L k = evalH L (k % D) := by
  have h1 : ∀ q, evalH L (k % D + D * q) = evalH L (k % D) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, evalH_periodic L D hdvd hbal, ih]
  have hdiv : k = k % D + D * (k / D) := by
    have := Nat.div_add_mod k D
    omega
  conv_lhs => rw [hdiv]
  exact h1 (k / D)

private lemma list_sum_T_eq_abel (L : List (ℕ × ℤ)) (hpos : ∀ p ∈ L, 0 < p.1)
    {x : ℝ} (hx : 0 ≤ x) :
    (L.map (fun p => (p.2 : ℝ) * T (x / p.1))).sum =
      ∑ k ∈ Icc 1 ⌊x⌋₊, ((evalH L k : ℝ) * (ψ (x / k) - ψ (x / (k + 1 : ℕ)))) := by
  have hstep : (L.map (fun p => (p.2 : ℝ) * T (x / p.1))).sum =
      ∑ k ∈ Icc 1 ⌊x⌋₊,
        ((L.map (fun p => if p.1 ∣ k then (p.2 : ℝ) else 0)).sum * ψ (x / k)) := by
    induction L with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons]
      have hypos : 0 < y.1 := hpos y (List.mem_cons_self ..)
      have hys := ih (fun p hp => hpos p (List.mem_cons_of_mem _ hp))
      rw [hys, T_div_eq_sum_dvd hx hypos, mul_sum, sum_filter]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
  rw [hstep]
  have hcast_map : ∀ (L' : List (ℕ × ℤ)) (k : ℕ),
      (((L'.map (fun p => if p.1 ∣ k then p.2 else 0)).sum : ℤ) : ℝ) =
      (L'.map (fun p => if p.1 ∣ k then (p.2 : ℝ) else 0)).sum := by
    intro L' k
    induction L' with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]
      split_ifs <;> simp
  have hcongr : ∀ k ∈ Icc 1 ⌊x⌋₊,
      (L.map (fun p => if p.1 ∣ k then (p.2 : ℝ) else 0)).sum * ψ (x / k) =
      ((evalH L k : ℝ) - (evalH L (k - 1) : ℝ)) * ψ (x / k) := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hdiff := evalH_sub_pred L hpos hk1
    have hcast : ((evalH L k : ℝ) - (evalH L (k - 1) : ℝ)) =
        (L.map (fun p => if p.1 ∣ k then (p.2 : ℝ) else 0)).sum := by
      rw [← Int.cast_sub, hdiff, hcast_map]
    rw [hcast]
  rw [sum_congr rfl hcongr]
  have h0 : ((evalH L 0 : ℤ) : ℝ) = 0 := by simp [evalH_zero]
  have ha : ψ (x / ((⌊x⌋₊ + 1 : ℕ) : ℝ)) = 0 := by
    apply psi_eq_zero_of_lt_two
    have hlt : x < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one x
    have hpos1 : (0 : ℝ) < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by positivity
    have : x / ((⌊x⌋₊ + 1 : ℕ) : ℝ) < 1 := (div_lt_one hpos1).mpr hlt
    linarith
  exact abel_sum_Icc (fun k => (evalH L k : ℝ)) (fun k => ψ (x / k)) ⌊x⌋₊ h0 ha

/- ### Part 5: Stirling linear-combination estimate -/

private def sumC (L : List (ℕ × ℤ)) : ℤ := (L.map (fun p => p.2)).sum

private def l1C (L : List (ℕ × ℤ)) : ℤ := (L.map (fun p => |p.2|)).sum

private lemma list_mul_bal_aux (L : List (ℕ × ℤ)) (D : ℕ)
    (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ D) :
    (D : ℝ) * (L.map (fun p => (p.2 : ℝ) / p.1)).sum =
      ((L.map (fun p => p.2 * ((D / p.1 : ℕ) : ℤ))).sum : ℝ) := by
  induction L with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    obtain ⟨hypos, hyd⟩ := hdvd y (List.mem_cons_self ..)
    have hys := ih (fun p hp => hdvd p (List.mem_cons_of_mem _ hp))
    rw [mul_add, hys]
    congr 1
    have hyposR : (0 : ℝ) < y.1 := by exact_mod_cast hypos
    have hdiv : ((D / y.1 : ℕ) : ℝ) * (y.1 : ℝ) = (D : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hyd
    field_simp
    rw [← hdiv]
    ring

private lemma list_sum_T_stirling (L : List (ℕ × ℤ)) (D : ℕ) (hD : 0 < D)
    (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ D) (hbal : evalH L D = 0)
    {x : ℝ} (hx : (D : ℝ) ≤ x) :
    |(L.map (fun p => (p.2 : ℝ) * T (x / p.1))).sum -
      ((-(L.map (fun p => ((p.2 : ℝ) / p.1) * Real.log p.1)).sum) * x + (sumC L : ℝ))| ≤
      (l1C L : ℝ) * Real.log x := by
  have hx1 : 1 ≤ x := le_trans (by exact_mod_cast hD) hx
  have hx_pos : 0 < x := by linarith
  have hbal_real : (L.map (fun p => (p.2 : ℝ) / p.1)).sum = 0 := by
    have hbal_eq := evalH_eq_sum L D
    rw [hbal] at hbal_eq
    have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
    have hmul := list_mul_bal_aux L D hdvd
    rw [← hbal_eq] at hmul
    simp only [Int.cast_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hD_pos.ne'
  have hmain : (L.map (fun p => (p.2 : ℝ) * ((x / p.1) * Real.log (x / p.1) - x / p.1 + 1))).sum =
      (-(L.map (fun p => ((p.2 : ℝ) / p.1) * Real.log p.1)).sum) * x + (sumC L : ℝ) := by
    have hexpand : ∀ L' : List (ℕ × ℤ), (∀ p ∈ L', 0 < p.1) →
        (L'.map (fun p => (p.2 : ℝ) * ((x / p.1) * Real.log (x / p.1) - x / p.1 + 1))).sum =
        (L'.map (fun p => (p.2 : ℝ) / p.1)).sum * (x * Real.log x - x) -
        (L'.map (fun p => ((p.2 : ℝ) / p.1) * Real.log p.1)).sum * x +
        (sumC L' : ℝ) := by
      intro L' hpos'
      induction L' with
      | nil => simp [sumC]
      | cons y ys ih =>
        have hypos : 0 < y.1 := hpos' y (List.mem_cons_self ..)
        have hyposR : (0 : ℝ) < y.1 := by exact_mod_cast hypos
        have hys := ih (fun p hp => hpos' p (List.mem_cons_of_mem _ hp))
        simp only [List.map_cons, List.sum_cons, sumC, Int.cast_add] at hys ⊢
        rw [hys, Real.log_div hx_pos.ne' hyposR.ne']
        ring
    rw [hexpand L (fun p hp => (hdvd p hp).1), hbal_real]
    ring
  rw [← hmain]
  -- Bound difference term-by-term
  have hdiff : ∀ L' : List (ℕ × ℤ), (∀ p ∈ L', 0 < p.1 ∧ p.1 ≤ D) →
      |(L'.map (fun p => (p.2 : ℝ) * T (x / p.1))).sum -
        (L'.map (fun p => (p.2 : ℝ) * ((x / p.1) * Real.log (x / p.1) - x / p.1 + 1))).sum| ≤
        (l1C L' : ℝ) * Real.log x := by
    intro L' hbd
    induction L' with
    | nil => simp [l1C]
    | cons y ys ih =>
      obtain ⟨hypos, hyD⟩ := hbd y (List.mem_cons_self ..)
      have hys := ih (fun p hp => hbd p (List.mem_cons_of_mem _ hp))
      have hyposR : (0 : ℝ) < y.1 := by exact_mod_cast hypos
      have hy1 : (1 : ℝ) ≤ y.1 := by exact_mod_cast hypos
      have hxy1 : 1 ≤ x / y.1 := by
        rw [one_le_div hyposR]
        exact le_trans (by exact_mod_cast hyD) hx
      have hst := T_stirling hxy1
      have hlog_le : Real.log (x / y.1) ≤ Real.log x := by
        apply Real.log_le_log (by positivity)
        exact div_le_self hx_pos.le hy1
      simp only [List.map_cons, List.sum_cons, l1C, Int.cast_add, Int.cast_abs]
      have hrew : ((y.2 : ℝ) * T (x / y.1) +
            (ys.map (fun p => (p.2 : ℝ) * T (x / p.1))).sum) -
          ((y.2 : ℝ) * ((x / y.1) * Real.log (x / y.1) - x / y.1 + 1) +
            (ys.map (fun p => (p.2 : ℝ) * ((x / p.1) * Real.log (x / p.1) - x / p.1 + 1))).sum) =
          (y.2 : ℝ) * (T (x / y.1) - ((x / y.1) * Real.log (x / y.1) - x / y.1 + 1)) +
          ((ys.map (fun p => (p.2 : ℝ) * T (x / p.1))).sum -
            (ys.map (fun p => (p.2 : ℝ) * ((x / p.1) * Real.log (x / p.1) - x / p.1 + 1))).sum) := by
        ring
      rw [hrew]
      have hterm : |(y.2 : ℝ) * (T (x / y.1) - ((x / y.1) * Real.log (x / y.1) - x / y.1 + 1))| ≤
          |(y.2 : ℝ)| * Real.log x := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hst.trans hlog_le) (abs_nonneg _)
      calc _ ≤ |(y.2 : ℝ) * (T (x / y.1) - ((x / y.1) * Real.log (x / y.1) - x / y.1 + 1))| +
               |(ys.map (fun p => (p.2 : ℝ) * T (x / p.1))).sum -
                 (ys.map (fun p => (p.2 : ℝ) * ((x / p.1) * Real.log (x / p.1) - x / p.1 + 1))).sum| :=
            abs_add_le _ _
        _ ≤ |(y.2 : ℝ)| * Real.log x + (l1C ys : ℝ) * Real.log x := add_le_add hterm hys
        _ = (|(y.2 : ℝ)| + (l1C ys : ℝ)) * Real.log x := by ring
  exact hdiff L (fun p hp => ⟨(hdvd p hp).1, Nat.le_of_dvd hD (hdvd p hp).2⟩)

/- ### Part 6: Concrete `D = 2520` identities for lower and upper `ψ` bounds -/

private def loList : List (ℕ × ℤ) := [
  (1, 2), (2, -2), (3, -2), (5, -2), (6, 2), (7, -2), (12, -2), (14, 2),
  (18, -2), (20, 2), (24, 2), (28, -2), (35, 2), (36, 2), (40, -2), (42, -2),
  (56, 2), (70, -3), (72, -1), (84, 2), (126, 2), (140, 1), (168, -1), (180, -2),
  (210, 4), (252, -4), (280, 2), (360, 2), (420, -3), (504, 2), (630, 1),
  (840, 1), (1260, 3), (2520, 1)
]

private def upList : List (ℕ × ℤ) := [
  (1, 7), (2, -7), (3, -7), (5, -7), (6, 7), (7, -7), (10, 7), (12, -7),
  (14, 2), (15, 5), (18, -7), (20, -2), (21, 2), (28, 5), (30, -12), (36, 7),
  (40, -5), (42, -4), (45, -5), (60, 9), (63, -2), (70, -2), (84, 1), (90, 15),
  (105, -7), (120, 1), (126, 6), (140, 7), (168, -4), (180, -11), (210, 12),
  (252, -10), (280, -4), (315, 8), (420, -6), (504, 7), (630, -8), (840, -3),
  (1260, -7), (2520, -8)
]

private lemma loList_dvd : ∀ p ∈ loList, 0 < p.1 ∧ p.1 ∣ 2520 := by decide +kernel
private lemma loList_bal : evalH loList 2520 = 0 := by decide +kernel
private lemma loList_sumC : sumC loList = 5 := by decide +kernel
private lemma loList_l1C : l1C loList = 69 := by decide +kernel

set_option maxHeartbeats 0 in
private lemma loList_h_le : ∀ k : Fin 2520, evalH loList k.val ≤ 2 := by decide +kernel

private lemma upList_dvd : ∀ p ∈ upList, 0 < p.1 ∧ p.1 ∣ 2520 := by decide +kernel
private lemma upList_bal : evalH upList 2520 = 0 := by decide +kernel
private lemma upList_sumC : sumC upList = -34 := by decide +kernel
private lemma upList_l1C : l1C upList = 250 := by decide +kernel

set_option maxHeartbeats 0 in
private lemma upList_h_nonneg : ∀ k : Fin 2520, 0 ≤ evalH upList k.val := by decide +kernel

set_option maxHeartbeats 0 in
private lemma upList_h_ge_7 : ∀ k : Fin 36, 1 ≤ k.val → 7 ≤ evalH upList k.val := by decide +kernel

-- Helper: computable 2,3,5,7-adic valuations for divisors of 2520
private def vp (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n % p = 0 then 1 + vp p fuel (n / p) else 0

private def v2 (n : ℕ) : ℕ := vp 2 10 n
private def v3 (n : ℕ) : ℕ := vp 3 10 n
private def v5 (n : ℕ) : ℕ := vp 5 10 n
private def v7 (n : ℕ) : ℕ := vp 7 10 n

private lemma log_eq_2357 {d : ℕ} (h : d = 2 ^ v2 d * 3 ^ v3 d * 5 ^ v5 d * 7 ^ v7 d) :
    Real.log (d : ℝ) = (v2 d : ℝ) * Real.log 2 + (v3 d : ℝ) * Real.log 3 +
      (v5 d : ℝ) * Real.log 5 + (v7 d : ℝ) * Real.log 7 := by
  have hd : (d : ℝ) = (2 : ℝ) ^ v2 d * (3 : ℝ) ^ v3 d * (5 : ℝ) ^ v5 d * (7 : ℝ) ^ v7 d := by
    exact_mod_cast h
  rw [hd, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]

private lemma coeff_decomp (L : List (ℕ × ℤ))
    (hfac : ∀ p ∈ L, p.1 = 2 ^ v2 p.1 * 3 ^ v3 p.1 * 5 ^ v5 p.1 * 7 ^ v7 p.1) :
    (-(L.map (fun p => ((p.2 : ℝ) / p.1) * Real.log p.1)).sum) =
      (-(L.map (fun p => (p.2 : ℝ) * (v2 p.1 : ℝ) / p.1)).sum) * Real.log 2 +
      (-(L.map (fun p => (p.2 : ℝ) * (v3 p.1 : ℝ) / p.1)).sum) * Real.log 3 +
      (-(L.map (fun p => (p.2 : ℝ) * (v5 p.1 : ℝ) / p.1)).sum) * Real.log 5 +
      (-(L.map (fun p => (p.2 : ℝ) * (v7 p.1 : ℝ) / p.1)).sum) * Real.log 7 := by
  induction L with
  | nil => simp
  | cons y ys ih =>
    have hy := log_eq_2357 (hfac y (List.mem_cons_self ..))
    have hys := ih (fun p hp => hfac p (List.mem_cons_of_mem _ hp))
    simp only [List.map_cons, List.sum_cons] at hys ⊢
    rw [hy]
    have hrew : -((y.2 : ℝ) / y.1 * ((v2 y.1 : ℝ) * Real.log 2 + (v3 y.1 : ℝ) * Real.log 3 +
        (v5 y.1 : ℝ) * Real.log 5 + (v7 y.1 : ℝ) * Real.log 7) +
        (ys.map (fun p => ((p.2 : ℝ) / p.1) * Real.log p.1)).sum) =
      -((y.2 : ℝ) * (v2 y.1 : ℝ) / y.1) * Real.log 2 -
      ((y.2 : ℝ) * (v3 y.1 : ℝ) / y.1) * Real.log 3 -
      ((y.2 : ℝ) * (v5 y.1 : ℝ) / y.1) * Real.log 5 -
      ((y.2 : ℝ) * (v7 y.1 : ℝ) / y.1) * Real.log 7 +
      (-(ys.map (fun p => ((p.2 : ℝ) / p.1) * Real.log p.1)).sum) := by ring
    rw [hrew, hys]
    ring

private lemma loList_fac :
    ∀ p ∈ loList, p.1 = 2 ^ v2 p.1 * 3 ^ v3 p.1 * 5 ^ v5 p.1 * 7 ^ v7 p.1 := by
  decide +kernel

private lemma upList_fac :
    ∀ p ∈ upList, p.1 = 2 ^ v2 p.1 * 3 ^ v3 p.1 * 5 ^ v5 p.1 * 7 ^ v7 p.1 := by
  decide +kernel

private lemma sum_rat_mul_aux (L : List (ℕ × ℤ)) (f : ℕ → ℕ)
    (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ 2520) :
    (2520 : ℝ) * (L.map (fun p => (p.2 : ℝ) * (f p.1 : ℝ) / p.1)).sum =
      ((L.map (fun p => p.2 * (f p.1 : ℤ) * ((2520 / p.1 : ℕ) : ℤ))).sum : ℝ) := by
  induction L with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨hypos, hyd⟩ := hdvd y (List.mem_cons_self ..)
    have hys := ih (fun p hp => hdvd p (List.mem_cons_of_mem _ hp))
    simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [mul_add, hys]
    congr 1
    have hyposR : (0 : ℝ) < y.1 := by exact_mod_cast hypos
    have hdiv : ((2520 / y.1 : ℕ) : ℝ) * (y.1 : ℝ) = 2520 := by
      exact_mod_cast Nat.div_mul_cancel hyd
    field_simp
    rw [← hdiv]
    ring

private lemma sum_rat_eq (L : List (ℕ × ℤ)) (f : ℕ → ℕ)
    (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ 2520) (val : ℤ)
    (hcheck : (L.map (fun p => p.2 * (f p.1 : ℤ) * ((2520 / p.1 : ℕ) : ℤ))).sum = val) :
    (-(L.map (fun p => (p.2 : ℝ) * (f p.1 : ℝ) / p.1)).sum) = -(val : ℝ) / 2520 := by
  have hmul := sum_rat_mul_aux L f hdvd
  rw [hcheck] at hmul
  linarith

private lemma loList_A_ge :
    (1.88154 : ℝ) ≤ -(loList.map (fun p => ((p.2 : ℝ) / p.1) * Real.log p.1)).sum := by
  rw [coeff_decomp loList loList_fac]
  rw [sum_rat_eq loList v2 loList_dvd (-1646) (by decide +kernel)]
  rw [sum_rat_eq loList v3 loList_dvd (-1428) (by decide +kernel)]
  rw [sum_rat_eq loList v5 loList_dvd (-780) (by decide +kernel)]
  rw [sum_rat_eq loList v7 loList_dvd (-399) (by decide +kernel)]
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_three_gt_d9
  have h5 := Real.log_five_gt_d9
  have h7 := log_seven_bounds.1
  linarith

private lemma upList_A_le :
    -(upList.map (fun p => ((p.2 : ℝ) / p.1) * Real.log p.1)).sum ≤ (7.18550 : ℝ) := by
  rw [coeff_decomp upList upList_fac]
  rw [sum_rat_eq upList v2 upList_dvd (-7624) (by decide +kernel)]
  rw [sum_rat_eq upList v3 upList_dvd (-5316) (by decide +kernel)]
  rw [sum_rat_eq upList v5 upList_dvd (-2155) (by decide +kernel)]
  rw [sum_rat_eq upList v7 upList_dvd (-1806) (by decide +kernel)]
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_three_lt_d9
  have h5 := Real.log_five_lt_d9
  have h7 := log_seven_bounds.2
  linarith

/- ### Part 7: Main `ψ` and `θ` bounds -/

private lemma psi_div_diff_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ ψ (x / k) - ψ (x / (k + 1 : ℕ)) := by
  apply sub_nonneg.mpr
  apply psi_mono
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  exact div_le_div_of_nonneg_left hx hk_pos (by exact_mod_cast (show k ≤ k + 1 by omega))

private lemma sum_psi_diff_telescope (x : ℝ) (M : ℕ) :
    ∑ k ∈ Icc 1 M, (ψ (x / k) - ψ (x / (k + 1 : ℕ))) = ψ x - ψ (x / (M + 1 : ℕ)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ M + 1), ih]
    ring

theorem psi_lower {x : ℝ} (hx : 2520 ≤ x) :
    0.94077 * x - 35 * Real.log x ≤ ψ x := by
  have hx0 : 0 ≤ x := by linarith
  have hst := list_sum_T_stirling loList 2520 (by decide) loList_dvd loList_bal hx
  rw [abs_le, loList_sumC, loList_l1C] at hst
  have hlo_A := loList_A_ge
  have hsum_ge : 1.88154 * x - 69 * Real.log x ≤
      (loList.map (fun p => (p.2 : ℝ) * T (x / p.1))).sum := by
    have h1 : 1.88154 * x ≤ (-(loList.map (fun p => ((p.2 : ℝ) / p.1) * Real.log p.1)).sum) * x :=
      mul_le_mul_of_nonneg_right hlo_A hx0
    push_cast at hst
    linarith [hst.1]
  rw [list_sum_T_eq_abel loList (fun p hp => (loList_dvd p hp).1) hx0] at hsum_ge
  have hsum_le : ∑ k ∈ Icc 1 ⌊x⌋₊, ((evalH loList k : ℝ) * (ψ (x / k) - ψ (x / (k + 1 : ℕ)))) ≤
      2 * ψ x := by
    have h1 : ∑ k ∈ Icc 1 ⌊x⌋₊, ((evalH loList k : ℝ) * (ψ (x / k) - ψ (x / (k + 1 : ℕ)))) ≤
        ∑ k ∈ Icc 1 ⌊x⌋₊, (2 : ℝ) * (ψ (x / k) - ψ (x / (k + 1 : ℕ))) := by
      refine sum_le_sum fun k hk => ?_
      have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      have hdiff := psi_div_diff_nonneg hx0 k hk1
      have hhk : evalH loList k ≤ 2 := by
        rw [evalH_mod loList 2520 (by decide) loList_dvd loList_bal k]
        exact loList_h_le ⟨k % 2520, Nat.mod_lt k (by decide)⟩
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhk) hdiff
    rw [← mul_sum, sum_psi_diff_telescope] at h1
    have hzero : ψ (x / ((⌊x⌋₊ + 1 : ℕ) : ℝ)) = 0 := by
      apply psi_eq_zero_of_lt_two
      have hlt : x < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one x
      have : x / ((⌊x⌋₊ + 1 : ℕ) : ℝ) < 1 := (div_lt_one (by positivity)).mpr hlt
      linarith
    rw [hzero, sub_zero] at h1
    exact h1
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  linarith

private lemma psi_step_upper {x : ℝ} (hx : 2520 ≤ x) :
    ψ x - ψ (x / 36) ≤ 1.02650 * x + 36 * Real.log x := by
  have hx0 : 0 ≤ x := by linarith
  have hst := list_sum_T_stirling upList 2520 (by decide) upList_dvd upList_bal hx
  rw [abs_le, upList_sumC, upList_l1C] at hst
  have hup_A := upList_A_le
  have hsum_le : (upList.map (fun p => (p.2 : ℝ) * T (x / p.1))).sum ≤
      7.18550 * x + 250 * Real.log x := by
    have h1 : (-(upList.map (fun p => ((p.2 : ℝ) / p.1) * Real.log p.1)).sum) * x ≤ 7.18550 * x :=
      mul_le_mul_of_nonneg_right hup_A hx0
    push_cast at hst
    linarith [hst.2]
  rw [list_sum_T_eq_abel upList (fun p hp => (upList_dvd p hp).1) hx0] at hsum_le
  have hN35 : 35 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hsum_ge : 7 * (ψ x - ψ (x / 36)) ≤
      ∑ k ∈ Icc 1 ⌊x⌋₊, ((evalH upList k : ℝ) * (ψ (x / k) - ψ (x / (k + 1 : ℕ)))) := by
    have hsub : Icc 1 35 ⊆ Icc 1 ⌊x⌋₊ := Icc_subset_Icc_right hN35
    have hnonneg : ∀ k ∈ Icc 1 ⌊x⌋₊,
        0 ≤ (evalH upList k : ℝ) * (ψ (x / k) - ψ (x / (k + 1 : ℕ))) := by
      intro k hk
      have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      have hhk : 0 ≤ evalH upList k := by
        rw [evalH_mod upList 2520 (by decide) upList_dvd upList_bal k]
        exact upList_h_nonneg ⟨k % 2520, Nat.mod_lt k (by decide)⟩
      exact mul_nonneg (by exact_mod_cast hhk) (psi_div_diff_nonneg hx0 k hk1)
    calc 7 * (ψ x - ψ (x / 36))
        = 7 * ∑ k ∈ (Icc 1 35 : Finset ℕ), (ψ (x / k) - ψ (x / (k + 1 : ℕ))) := by
          rw [sum_psi_diff_telescope]; norm_num
      _ = ∑ k ∈ (Icc 1 35 : Finset ℕ), (7 : ℝ) * (ψ (x / k) - ψ (x / (k + 1 : ℕ))) := by
          rw [mul_sum]
      _ ≤ ∑ k ∈ (Icc 1 35 : Finset ℕ), ((evalH upList k : ℝ) * (ψ (x / k) - ψ (x / (k + 1 : ℕ)))) := by
          refine sum_le_sum fun k hk => ?_
          obtain ⟨hk1, hk35⟩ := mem_Icc.mp hk
          have hhk : 7 ≤ evalH upList k := upList_h_ge_7 ⟨k, by omega⟩ hk1
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhk) (psi_div_diff_nonneg hx0 k hk1)
      _ ≤ ∑ k ∈ Icc 1 ⌊x⌋₊, ((evalH upList k : ℝ) * (ψ (x / k) - ψ (x / (k + 1 : ℕ)))) :=
          sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => hnonneg k hk
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  linarith

theorem psi_upper {x : ℝ} (hx : 1 ≤ x) :
    ψ x ≤ 1.05583 * x + 7 * (Real.log x) ^ 2 + 1700 := by
  -- Strong induction on ⌊x⌋₊
  suffices h : ∀ N : ℕ, ∀ y : ℝ, 1 ≤ y → ⌊y⌋₊ ≤ N →
      ψ y ≤ 1.05583 * y + 7 * (Real.log y) ^ 2 + 1700 from
    h ⌊x⌋₊ x hx le_rfl
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro y hy1 hyN
    by_cases hy2520 : y < 2520
    · -- Base case: 1 ≤ y < 2520 via Chebyshev.psi_le
      have hpsi := Chebyshev.psi_le hy1
      have hlog4 : Real.log 4 < 1.3863 := by
        rw [Real.log_four_eq]
        linarith [Real.log_two_lt_d9]
      have hsqrt : Real.sqrt y ≤ 51 := by
        have : y ≤ 51 ^ 2 := by linarith
        exact (Real.sqrt_le_sqrt this).trans (by norm_num)
      have hlog2520 : Real.log y ≤ 7.84 := by
        have h1 : Real.log y ≤ Real.log 2520 := Real.log_le_log (by linarith) hy2520.le
        have h2 : (2520 : ℝ) = 2 ^ 3 * 3 ^ 2 * 5 * 7 := by norm_num
        have h3 : Real.log 2520 = 3 * Real.log 2 + 2 * Real.log 3 + Real.log 5 + Real.log 7 := by
          rw [h2, Real.log_mul (by positivity) (by norm_num),
              Real.log_mul (by positivity) (by norm_num),
              Real.log_mul (by positivity) (by positivity),
              Real.log_pow, Real.log_pow]
          push_cast; ring
        have := Real.log_two_lt_d9
        have := Real.log_three_lt_d9
        have := Real.log_five_lt_d9
        have := log_seven_bounds.2
        linarith
      have hsqrt_nonneg : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
      have hlog_nonneg : 0 ≤ Real.log y := Real.log_nonneg hy1
      have hterm1 : (Real.log 4 - 1.05583) * y ≤ (1.3863 - 1.05583) * 2520 := by
        nlinarith
      have hterm2 : 2 * Real.sqrt y * Real.log y ≤ 2 * 51 * 7.84 := by
        nlinarith
      have hsq_nonneg : 0 ≤ 7 * (Real.log y) ^ 2 := by positivity
      linarith
    · -- Inductive step: y ≥ 2520
      push Not at hy2520
      have hstep := psi_step_upper hy2520
      have hy36_ge : 1 ≤ y / 36 := by linarith
      have hfloor_lt : ⌊y / 36⌋₊ < N := by
        have h1 : (⌊y / 36⌋₊ : ℝ) ≤ y / 36 := Nat.floor_le (by linarith)
        have h2 : (⌊y⌋₊ : ℝ) > y - 1 := Nat.sub_one_lt_floor y
        have h3 : (⌊y / 36⌋₊ : ℝ) < (⌊y⌋₊ : ℝ) := by linarith
        have h4 : ⌊y / 36⌋₊ < ⌊y⌋₊ := by exact_mod_cast h3
        omega
      have hih := ih ⌊y / 36⌋₊ hfloor_lt (y / 36) hy36_ge le_rfl
      rw [Real.log_div (by linarith) (by norm_num)] at hih
      have hlog36_lo : (3.5835 : ℝ) < Real.log 36 := by
        have h36 : (36 : ℝ) = 2 ^ 2 * 3 ^ 2 := by norm_num
        rw [h36, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        push_cast
        linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
      have hlog36_hi : Real.log 36 < (3.5836 : ℝ) := by
        have h36 : (36 : ℝ) = 2 ^ 2 * 3 ^ 2 := by norm_num
        rw [h36, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        push_cast
        linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
      have hlogy_ge : (7.83 : ℝ) < Real.log y := by
        have h1 : Real.log 2520 ≤ Real.log y := Real.log_le_log (by norm_num) hy2520
        have h2 : (2520 : ℝ) = 2 ^ 3 * 3 ^ 2 * 5 * 7 := by norm_num
        have h3 : Real.log 2520 = 3 * Real.log 2 + 2 * Real.log 3 + Real.log 5 + Real.log 7 := by
          rw [h2, Real.log_mul (by positivity) (by norm_num),
              Real.log_mul (by positivity) (by norm_num),
              Real.log_mul (by positivity) (by positivity),
              Real.log_pow, Real.log_pow]
          push_cast; ring
        have := Real.log_two_gt_d9
        have := Real.log_three_gt_d9
        have := Real.log_five_gt_d9
        have := log_seven_bounds.1
        linarith
      -- 7 * (log y - log 36)^2 + 36 * log y ≤ 7 * (log y)^2
      have hlog_ineq : 7 * (Real.log y - Real.log 36) ^ 2 + 36 * Real.log y ≤
          7 * (Real.log y) ^ 2 := by
        nlinarith
      linarith

private lemma rpow_le_div_const {x c : ℝ} {a : ℝ} (hx : 0 < x) (hc : 0 < c)
    (h : c ≤ x ^ (1 - a)) : x ^ a ≤ x / c := by
  rw [le_div_iff₀ hc]
  calc x ^ a * c ≤ x ^ a * x ^ (1 - a) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = x ^ (a + (1 - a)) := (Real.rpow_add hx a (1 - a)).symm
    _ = x := by norm_num

private lemma rpow_bounds_10M {x : ℝ} (hx : (10 ^ 7 : ℝ) ≤ x) :
    x ^ ((1 : ℝ) / 2) ≤ x / 3162 ∧
    x ^ ((1 : ℝ) / 3) ≤ x / 46415 ∧
    x ^ ((1 : ℝ) / 4) ≤ x / 177827 ∧
    x ^ ((1 : ℝ) / 5) ≤ x / 398107 := by
  have hx0 : 0 < x := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply rpow_le_div_const hx0 (by norm_num)
    have h1 : (3162 : ℝ) ^ (2 : ℝ) ≤ x := by norm_num; linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2 ⊢; linarith
  · apply rpow_le_div_const hx0 (by norm_num)
    have h1 : (46415 : ℝ) ^ (3 : ℝ) ≤ x ^ (2 : ℝ) := by
      have hsq : ((10 ^ 7 : ℝ)) ^ (2 : ℝ) ≤ x ^ (2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hx (by norm_num)
      have hnum : (46415 : ℝ) ^ (3 : ℝ) ≤ ((10 ^ 7 : ℝ)) ^ (2 : ℝ) := by norm_num
      linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul hx0.le] at h2
    norm_num at h2 ⊢; linarith
  · apply rpow_le_div_const hx0 (by norm_num)
    have h1 : (177827 : ℝ) ^ (4 : ℝ) ≤ x ^ (3 : ℝ) := by
      have hcb : ((10 ^ 7 : ℝ)) ^ (3 : ℝ) ≤ x ^ (3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hx (by norm_num)
      have hnum : (177827 : ℝ) ^ (4 : ℝ) ≤ ((10 ^ 7 : ℝ)) ^ (3 : ℝ) := by norm_num
      linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul hx0.le] at h2
    norm_num at h2 ⊢; linarith
  · apply rpow_le_div_const hx0 (by norm_num)
    have h1 : (398107 : ℝ) ^ (5 : ℝ) ≤ x ^ (4 : ℝ) := by
      have h4 : ((10 ^ 7 : ℝ)) ^ (4 : ℝ) ≤ x ^ (4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hx (by norm_num)
      have hnum : (398107 : ℝ) ^ (5 : ℝ) ≤ ((10 ^ 7 : ℝ)) ^ (4 : ℝ) := by norm_num
      linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul hx0.le] at h2
    norm_num at h2 ⊢; linarith

theorem theta_upper_10M {x : ℝ} (hx : (10 ^ 7 : ℝ) ≤ x) :
    θ x ≤ 1.0562 * x := by
  have hx0 : 0 < x := by linarith
  have h1 := (theta_le_psi x).trans (psi_upper (by linarith))
  have hlog := log_le_quarter_rpow hx0
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hsq : (Real.log x) ^ 2 ≤ ((4 / 50 : ℝ) * x ^ ((1 : ℝ) / 4) + 11.65) ^ 2 :=
    pow_le_pow_left₀ hlog_nn hlog 2
  have hqsq : (x ^ ((1 : ℝ) / 4)) ^ 2 = x ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  obtain ⟨hr2, _, hr4, _⟩ := rpow_bounds_10M hx
  have hsq_exp : ((4 / 50 : ℝ) * x ^ ((1 : ℝ) / 4) + 11.65) ^ 2 =
      (16 / 2500 : ℝ) * x ^ ((1 : ℝ) / 2) + (93.2 / 50 : ℝ) * x ^ ((1 : ℝ) / 4) + 135.7225 := by
    calc _ = (16 / 2500 : ℝ) * (x ^ ((1 : ℝ) / 4)) ^ 2 +
              (93.2 / 50 : ℝ) * x ^ ((1 : ℝ) / 4) + 135.7225 := by ring
      _ = _ := by rw [hqsq]
  linarith

theorem theta_lower_10M {x : ℝ} (hx : (10 ^ 7 : ℝ) ≤ x) :
    0.9400 * x ≤ θ x := by
  have hx0 : 0 < x := by linarith
  have hpsi := psi_lower (by linarith : 2520 ≤ x)
  have hdiff := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have hlog4 : Real.log 4 < 1.387 := by
    rw [Real.log_four_eq]; linarith [Real.log_two_lt_d9]
  -- Bound ψ(x^(1/2)) via Chebyshev.psi_le
  have hx2_ge1 : 1 ≤ x ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by linarith) (by norm_num)
  have hpsi2 := Chebyshev.psi_le hx2_ge1
  have hsqrt2 : Real.sqrt (x ^ ((1 : ℝ) / 2)) = x ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]; norm_num
  have hlog2 : Real.log (x ^ ((1 : ℝ) / 2)) = (1 / 2 : ℝ) * Real.log x := by
    rw [Real.log_rpow hx0]
  rw [hsqrt2, hlog2] at hpsi2
  have hlog_bound := log_le_quarter_rpow hx0
  have hq_nn : 0 ≤ x ^ ((1 : ℝ) / 4) := by positivity
  have hq_mul_log : x ^ ((1 : ℝ) / 4) * Real.log x ≤
      (4 / 50 : ℝ) * x ^ ((1 : ℝ) / 2) + 11.65 * x ^ ((1 : ℝ) / 4) := by
    have hqsq : x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) = x ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hx0]; norm_num
    have hmul := mul_le_mul_of_nonneg_left hlog_bound hq_nn
    linarith
  have hpsi2' : ψ (x ^ ((1 : ℝ) / 2)) ≤
      (1.387 + 4 / 50) * x ^ ((1 : ℝ) / 2) + 11.65 * x ^ ((1 : ℝ) / 4) := by
    have h1 : Real.log 4 * x ^ ((1 : ℝ) / 2) ≤ 1.387 * x ^ ((1 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hlog4.le (by positivity)
    linarith
  -- Bound ψ(x^(1/3)) and ψ(x^(1/5)) via Chebyshev.psi_le_const_mul_self
  have hpsi3 : ψ (x ^ ((1 : ℝ) / 3)) ≤ 5.39 * x ^ ((1 : ℝ) / 3) := by
    have h := Chebyshev.psi_le_const_mul_self (x := x ^ ((1 : ℝ) / 3)) (by positivity)
    have : (Real.log 4 + 4) * x ^ ((1 : ℝ) / 3) ≤ 5.39 * x ^ ((1 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hpsi5 : ψ (x ^ ((1 : ℝ) / 5)) ≤ 5.39 * x ^ ((1 : ℝ) / 5) := by
    have h := Chebyshev.psi_le_const_mul_self (x := x ^ ((1 : ℝ) / 5)) (by positivity)
    have : (Real.log 4 + 4) * x ^ ((1 : ℝ) / 5) ≤ 5.39 * x ^ ((1 : ℝ) / 5) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  obtain ⟨hr2, hr3, hr4, hr5⟩ := rpow_bounds_10M hx
  have hdiff' : ψ x - θ x ≤
      (1.387 + 4 / 50) * x ^ ((1 : ℝ) / 2) + 11.65 * x ^ ((1 : ℝ) / 4) +
      5.39 * x ^ ((1 : ℝ) / 3) + 5.39 * x ^ ((1 : ℝ) / 5) := by
    have h2 : x ^ ((2 : ℝ)⁻¹) = x ^ ((1 : ℝ) / 2) := by norm_num
    have h3 : x ^ ((3 : ℝ)⁻¹) = x ^ ((1 : ℝ) / 3) := by norm_num
    have h5 : x ^ ((5 : ℝ)⁻¹) = x ^ ((1 : ℝ) / 5) := by norm_num
    rw [h2, h3, h5] at hdiff
    linarith
  linarith

end ColtonChebyshev
