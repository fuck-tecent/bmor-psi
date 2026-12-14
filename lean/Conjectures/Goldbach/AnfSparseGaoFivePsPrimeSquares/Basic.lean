import Mathlib
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.Basic

open Finset Filter
open scoped BigOperators ComplexConjugate

namespace Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares

open Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

noncomputable section

/-! ## Core Piatetski-Shapiro Definitions -/

/-- Piatetski-Shapiro integer witness `n = ⌊m^(1/γ)⌋₊` with `m ≥ 1`. -/
def isPS (γ : ℝ) (n : ℕ) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ ⌊(m : ℝ) ^ (1 / γ)⌋₊ = n

/-- Sawtooth function `ψ(x) = x - ⌊x⌋ - 1/2`. -/
def saw (x : ℝ) : ℝ :=
  x - (⌊x⌋ : ℝ) - 1 / 2

/-- Normalized Piatetski-Shapiro prime weight on primes `≥ 5`. -/
def wPS (γ : ℝ) (n : ℕ) : ℝ :=
  by
    classical
    exact if 5 ≤ n ∧ n.Prime ∧ isPS γ n then (n : ℝ) ^ (1 - γ) * Real.log (n : ℝ) / γ else 0

/-- Standard prime weight on primes `≥ 5`. -/
def wPrime (n : ℕ) : ℝ :=
  if 5 ≤ n ∧ n.Prime then Real.log (n : ℝ) else 0

/-- Quadratic exponential sum for a general real weight `w` over `1 .. P`. -/
def quadSum (w : ℕ → ℝ) (P : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 P, (w n : ℂ) * ePhase (α * (n : ℝ) ^ 2)

/-- Compensated Piatetski-Shapiro quadratic prime exponential sum. -/
def F_ps (γ : ℝ) (P : ℕ) (α : ℝ) : ℂ :=
  quadSum (wPS γ) P α

/-- Hua's prime quadratic exponential sum written as `quadSum wPrime`. -/
def S_hua (P : ℕ) (α : ℝ) : ℂ :=
  quadSum wPrime P α

/-- Discrepancy between compensated PS and ordinary quadratic prime sums. -/
def D_ps (γ : ℝ) (P : ℕ) (α : ℝ) : ℂ :=
  F_ps γ P α - S_hua P α

lemma S_hua_eq_S_prime (P : ℕ) (α : ℝ) : S_hua P α = S_prime P α := by
  unfold S_hua quadSum wPrime S_prime
  have hterm : ∀ n ∈ Icc 1 P,
      ((if 5 ≤ n ∧ n.Prime then Real.log (n : ℝ) else 0 : ℝ) : ℂ) * ePhase (α * (n : ℝ) ^ 2) =
      if 5 ≤ n ∧ n.Prime then (Real.log (n : ℝ) : ℂ) * ePhase (α * (n : ℝ) ^ 2) else 0 := by
    intro n _; split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hfilt : (Icc 1 P).filter (fun n => 5 ≤ n ∧ n.Prime) = (Icc 5 P).filter Nat.Prime := by
    ext n
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨_, hnP⟩, h5, hp⟩; exact ⟨⟨h5, hnP⟩, hp⟩
    · rintro ⟨⟨h5, hnP⟩, hp⟩; exact ⟨⟨by omega, hnP⟩, h5, hp⟩
  rw [hfilt]

lemma wPS_nonneg {γ : ℝ} (hγ : 0 < γ) (n : ℕ) : 0 ≤ wPS γ n := by
  classical
  unfold wPS
  split_ifs with h
  · have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    positivity
  · exact le_rfl

lemma wPrime_nonneg (n : ℕ) : 0 ≤ wPrime n := by
  unfold wPrime
  split_ifs
  · exact Real.log_natCast_nonneg n
  · exact le_rfl

/-! ## Exact PS Indicator and Increment Estimates -/

lemma isPS_iff_interval {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) :
    isPS γ n ↔ ∃ m : ℕ, (n : ℝ) ^ γ ≤ (m : ℝ) ∧ (m : ℝ) < ((n : ℝ) + 1) ^ γ := by
  have hinv : 0 < 1 / γ := by positivity
  have hcancel (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / γ)) ^ γ = x := by
    rw [← Real.rpow_mul hx, div_mul_cancel₀ _ hγ.ne', Real.rpow_one]
  have hcancel' (x : ℝ) (hx : 0 ≤ x) : (x ^ γ) ^ (1 / γ) = x := by
    simpa only [one_div] using Real.rpow_rpow_inv hx hγ.ne'
  constructor
  · rintro ⟨m, _, hm⟩
    have hm0 : 0 ≤ (m : ℝ) ^ (1 / γ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    obtain ⟨hlo, hhi⟩ := (Nat.floor_eq_iff hm0).mp hm
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg n) hlo hγ.le
    have h2 := Real.rpow_lt_rpow hm0 hhi hγ
    rw [hcancel _ (Nat.cast_nonneg m)] at h1 h2
    exact ⟨m, h1, h2⟩
  · rintro ⟨m, hlo, hhi⟩
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hmR : (1 : ℝ) ≤ m := (Real.one_le_rpow hnR hγ.le).trans hlo
    have hm1 : 1 ≤ m := by exact_mod_cast hmR
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _) hlo hinv.le
    have h2 := Real.rpow_lt_rpow (Nat.cast_nonneg m) hhi hinv
    rw [hcancel' _ (Nat.cast_nonneg n)] at h1
    rw [hcancel' _ (by positivity : 0 ≤ (n : ℝ) + 1)] at h2
    exact ⟨m, hm1, (Nat.floor_eq_iff (Real.rpow_nonneg (Nat.cast_nonneg m) _)).mpr ⟨h1, h2⟩⟩

lemma rpow_increment_bounds {γ x : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hx : 0 < x) :
    γ * (x + 1) ^ (γ - 1) ≤ (x + 1) ^ γ - x ^ γ ∧
      (x + 1) ^ γ - x ^ γ ≤ γ * x ^ (γ - 1) := by
  have hx1 : 0 < x + 1 := by linarith
  have hlt : x < x + 1 := by linarith
  have hc := Real.concaveOn_rpow hγ.le hγ1
  have hupper := hc.slope_le_of_hasDerivAt (by simpa using hx.le) (by simpa using hx1.le)
    hlt (Real.hasDerivAt_rpow_const (Or.inl hx.ne'))
  have hlower := hc.le_slope_of_hasDerivAt (by simpa using hx.le) (by simpa using hx1.le)
    hlt (Real.hasDerivAt_rpow_const (Or.inl hx1.ne'))
  simp only [slope_def_field, add_sub_cancel_left, div_one] at hupper hlower
  exact ⟨hlower, hupper⟩

lemma isPS_floor_count {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    (by classical exact if isPS γ n then (1 : ℤ) else 0) =
      ⌊-((n : ℝ) ^ γ)⌋ - ⌊-(((n : ℝ) + 1) ^ γ)⌋ := by
  classical
  let A := (n : ℝ) ^ γ
  let B := ((n : ℝ) + 1) ^ γ
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have hA1 : 1 ≤ A := Real.one_le_rpow hnR hγ.le
  have hAB : A ≤ B := Real.rpow_le_rpow hnp.le (by linarith) hγ.le
  have hpow_le : (n : ℝ) ^ (γ - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hnR (sub_nonpos.mpr hγ1)
  have hBA : B ≤ A + 1 := by
    have hinc := (rpow_increment_bounds hγ hγ1 hnp).2
    have hprod : γ * (n : ℝ) ^ (γ - 1) ≤ 1 := by
      simpa only [one_mul] using mul_le_mul hγ1 hpow_le
        (Real.rpow_nonneg hnp.le _) (zero_le_one : (0 : ℝ) ≤ 1)
    change B - A ≤ γ * (n : ℝ) ^ (γ - 1) at hinc
    linarith
  have hlo : ⌈A⌉ ≤ ⌈B⌉ := Int.ceil_mono hAB
  have hhi : ⌈B⌉ ≤ ⌈A⌉ + 1 := by
    simpa only [Int.ceil_add_one] using Int.ceil_mono hBA
  have hceilApos : (0 : ℤ) < ⌈A⌉ := Int.ceil_pos.mpr (by linarith)
  change (if isPS γ n then (1 : ℤ) else 0) = ⌊-A⌋ - ⌊-B⌋
  rw [Int.floor_neg, Int.floor_neg]
  by_cases h : isPS γ n
  · obtain ⟨m, hmlo, hmhi⟩ := (isPS_iff_interval hγ hn).mp h
    have hmlo' : ⌈A⌉ ≤ (m : ℤ) := Int.ceil_le.mpr (by simpa only [Int.cast_natCast] using hmlo)
    have hmhi' : (m : ℤ) < ⌈B⌉ := Int.lt_ceil.mpr (by simpa only [Int.cast_natCast] using hmhi)
    simp only [if_pos h]
    omega
  · have hs : ¬ ⌈A⌉ < ⌈B⌉ := by
      intro hh
      let m : ℕ := (⌈A⌉ : ℤ).toNat
      have hmz : (m : ℤ) = ⌈A⌉ := Int.toNat_of_nonneg hceilApos.le
      have hmR : (m : ℝ) = ((⌈A⌉ : ℤ) : ℝ) := by exact_mod_cast hmz
      apply h ((isPS_iff_interval hγ hn).mpr ⟨m, ?_, ?_⟩)
      · change A ≤ (m : ℝ); rw [hmR]; exact Int.le_ceil A
      · change (m : ℝ) < B; rw [hmR]; exact Int.lt_ceil.mp hh
    simp only [if_neg h]
    omega

lemma isPS_indicator_eq {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    (by classical exact if isPS γ n then (1 : ℝ) else 0) =
      (((n : ℝ) + 1) ^ γ - (n : ℝ) ^ γ) +
        (saw (-(((n : ℝ) + 1) ^ γ)) - saw (-((n : ℝ) ^ γ))) := by
  classical
  have hfloor := isPS_floor_count hγ hγ1 hn
  have hcast : (if isPS γ n then (1 : ℝ) else 0) =
      ((⌊-((n : ℝ) ^ γ)⌋ : ℤ) : ℝ) - ((⌊-(((n : ℝ) + 1) ^ γ)⌋ : ℤ) : ℝ) := by
    by_cases h : isPS γ n
    · simp only [if_pos h] at hfloor ⊢; exact_mod_cast hfloor
    · simp only [if_neg h] at hfloor ⊢; exact_mod_cast hfloor
  rw [hcast]
  unfold saw
  ring

lemma normalized_increment_error {γ x : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hx : 1 ≤ x) :
    |x ^ (1 - γ) / γ * ((x + 1) ^ γ - x ^ γ) - 1| ≤ 1 / x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  obtain ⟨hlo, hhi⟩ := rpow_increment_bounds hγ hγ1 hx0
  have hW : 0 ≤ x ^ (1 - γ) / γ := by positivity
  have hcancel : x ^ (1 - γ) / γ * (γ * x ^ (γ - 1)) = 1 := by
    have h1 : x ^ (1 - γ) * x ^ (γ - 1) = 1 := by
      rw [← Real.rpow_add hx0]; ring_nf; exact Real.rpow_zero x
    calc x ^ (1 - γ) / γ * (γ * x ^ (γ - 1)) = x ^ (1 - γ) * x ^ (γ - 1) := by field_simp [hγ.ne']
      _ = 1 := h1
  have hub : x ^ (1 - γ) / γ * ((x + 1) ^ γ - x ^ γ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hhi hW).trans_eq hcancel
  have hlb : x / (x + 1) ≤ x ^ (1 - γ) / γ * ((x + 1) ^ γ - x ^ γ) := by
    have hpow : x / (x + 1) ≤ x ^ (1 - γ) * (x + 1) ^ (γ - 1) := by
      have hrat : (x / (x + 1)) ≤ 1 := (div_le_one hx1).mpr (by linarith)
      have hrat0 : 0 < x / (x + 1) := div_pos hx0 hx1
      have h1 : x ^ (1 - γ) * (x + 1) ^ (γ - 1) = (x / (x + 1)) ^ (1 - γ) := by
        rw [Real.div_rpow hx0.le hx1.le, show γ - 1 = -(1 - γ) by ring, Real.rpow_neg hx1.le,
          div_eq_mul_inv]
      rw [h1]
      calc x / (x + 1) = (x / (x + 1)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (x / (x + 1)) ^ (1 - γ) := Real.rpow_le_rpow_of_exponent_ge hrat0 hrat (by linarith)
    have h2 : x ^ (1 - γ) / γ * (γ * (x + 1) ^ (γ - 1)) = x ^ (1 - γ) * (x + 1) ^ (γ - 1) := by
      field_simp [hγ.ne']
    exact hpow.trans ((h2.symm.le).trans (mul_le_mul_of_nonneg_left hlo hW))
  rw [abs_le]
  have hsub : 1 - x / (x + 1) = 1 / (x + 1) := by field_simp [hx1.ne']; ring
  have hinv : 1 / (x + 1) ≤ 1 / x := one_div_le_one_div_of_le hx0 (by linarith)
  constructor <;> linarith

lemma card_isPS_Icc {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (P : ℕ) (hP : 1 ≤ P) :
    ((@Finset.filter ℕ (isPS γ) (Classical.decPred _) (Icc 1 P)).card : ℝ) ≤ 2 * (P : ℝ) ^ γ := by
  classical
  let S := @Finset.filter ℕ (isPS γ) (Classical.decPred _) (Icc 1 P)
  let M : ℕ := ⌊((P : ℝ) + 1) ^ γ⌋₊
  have hcard : S.card ≤ (Icc 1 M).card := by
    have hchoose : ∀ n ∈ S, ∃ m ∈ Icc 1 M, (n : ℝ) ^ γ ≤ (m : ℝ) ∧ (m : ℝ) < ((n : ℝ) + 1) ^ γ := by
      intro n hn
      have hmem := mem_filter.mp hn
      have hn1 : 1 ≤ n := (mem_Icc.mp hmem.1).1
      have hnP : n ≤ P := (mem_Icc.mp hmem.1).2
      obtain ⟨m, hmlo, hmhi⟩ := (isPS_iff_interval hγ hn1).mp hmem.2
      have hm1 : 1 ≤ m := by
        have : (1 : ℝ) ≤ m := (Real.one_le_rpow (by exact_mod_cast hn1) hγ.le).trans hmlo
        exact_mod_cast this
      have hmM : m ≤ M := by
        apply Nat.le_floor
        have hlt : (m : ℝ) < ((P : ℝ) + 1) ^ γ :=
          hmhi.trans_le (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hnP 1) hγ.le)
        exact hlt.le
      exact ⟨m, mem_Icc.mpr ⟨hm1, hmM⟩, hmlo, hmhi⟩
    let f : ℕ → ℕ := fun n => if h : n ∈ S then (hchoose n h).choose else 0
    refine Finset.card_le_card_of_injOn f (fun n hn => ?_) (fun n₁ hn₁ n₂ hn₂ heq => ?_)
    · simp only [Finset.mem_coe] at hn ⊢
      simp only [f, dif_pos hn]
      exact (hchoose n hn).choose_spec.1
    · simp only [Finset.mem_coe] at hn₁ hn₂
      simp only [f, dif_pos hn₁, dif_pos hn₂] at heq
      have h1 := (hchoose n₁ hn₁).choose_spec.2
      have h2 := (hchoose n₂ hn₂).choose_spec.2
      rw [heq] at h1
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((n₁ : ℝ) + 1) ^ γ ≤ (n₂ : ℝ) ^ γ :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlt) hγ.le
        linarith [h1.2, h2.1]
      · have hle : ((n₂ : ℝ) + 1) ^ γ ≤ (n₁ : ℝ) ^ γ :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hgt) hγ.le
        linarith [h2.2, h1.1]
  have hM : ((Icc 1 M).card : ℝ) ≤ ((P : ℝ) + 1) ^ γ := by
    rw [Nat.card_Icc]
    have h1 : (M + 1 - 1 : ℕ) = M := by omega
    rw [h1]
    exact Nat.floor_le (Real.rpow_nonneg (by positivity) _)
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hP_pos : (0 : ℝ) < P := by linarith
  have h2P : ((P : ℝ) + 1) ^ γ ≤ 2 * (P : ℝ) ^ γ := by
    calc ((P : ℝ) + 1) ^ γ ≤ (2 * (P : ℝ)) ^ γ :=
          Real.rpow_le_rpow (by positivity) (by linarith) hγ.le
      _ = (2 : ℝ) ^ γ * (P : ℝ) ^ γ := Real.mul_rpow (by norm_num) hP_pos.le
      _ ≤ 2 * (P : ℝ) ^ γ := by
          have h2g : (2 : ℝ) ^ γ ≤ 2 := by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hγ1
          exact mul_le_mul_of_nonneg_right h2g (Real.rpow_nonneg hP_pos.le _)
  exact ((Nat.cast_le.mpr hcard).trans hM).trans h2P

lemma sum_wPS_sq_le {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (P : ℕ) (hP : 1 ≤ P) :
    ∑ n ∈ Icc 1 P, (wPS γ n) ^ 2 ≤
      (2 / γ ^ 2) * (Real.log (P : ℝ) + 1) ^ 2 * (P : ℝ) ^ (2 - γ) := by
  classical
  let S := (Icc 1 P).filter (isPS γ)
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hlogP : 0 ≤ Real.log (P : ℝ) := Real.log_natCast_nonneg P
  have hterm : ∀ n ∈ Icc 1 P,
      (wPS γ n) ^ 2 ≤ if isPS γ n then
        ((P : ℝ) ^ (1 - γ) * (Real.log (P : ℝ) + 1) / γ) ^ 2 else 0 := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    have hnP : n ≤ P := (mem_Icc.mp hn).2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    unfold wPS
    by_cases hps : isPS γ n
    · rw [if_pos hps]
      split_ifs with h
      · apply pow_le_pow_left₀ (by positivity)
        apply div_le_div_of_nonneg_right _ hγ.le
        have h1 : (n : ℝ) ^ (1 - γ) ≤ (P : ℝ) ^ (1 - γ) :=
          Real.rpow_le_rpow hn_pos.le (by exact_mod_cast hnP) (sub_nonneg.mpr hγ1)
        have h2 : Real.log (n : ℝ) ≤ Real.log (P : ℝ) + 1 := by
          have := Real.log_le_log hn_pos (show (n : ℝ) ≤ (P : ℝ) by exact_mod_cast hnP)
          linarith
        exact mul_le_mul h1 h2 (Real.log_natCast_nonneg n) (Real.rpow_nonneg hP_pos.le _)
      · rw [zero_pow (by norm_num)]; exact sq_nonneg _
    · have hnot : ¬ (5 ≤ n ∧ n.Prime ∧ isPS γ n) := fun hh => hps hh.2.2
      rw [if_neg hnot, if_neg hps]; norm_num
  have hcard_le := card_isPS_Icc hγ hγ1 P hP
  have hS_eq : (S.card : ℝ) = ((@Finset.filter ℕ (isPS γ) (Classical.decPred _) (Icc 1 P)).card : ℝ) := by
    congr 2
  calc ∑ n ∈ Icc 1 P, (wPS γ n) ^ 2
      ≤ ∑ n ∈ Icc 1 P, (if isPS γ n then
          ((P : ℝ) ^ (1 - γ) * (Real.log (P : ℝ) + 1) / γ) ^ 2 else 0) :=
        Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * ((P : ℝ) ^ (1 - γ) * (Real.log (P : ℝ) + 1) / γ) ^ 2 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (P : ℝ) ^ γ) * ((P : ℝ) ^ (1 - γ) * (Real.log (P : ℝ) + 1) / γ) ^ 2 := by
        rw [hS_eq]; exact mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)
    _ = (2 / γ ^ 2) * (Real.log (P : ℝ) + 1) ^ 2 * ((P : ℝ) ^ γ * ((P : ℝ) ^ (1 - γ)) ^ 2) := by
        ring
    _ = (2 / γ ^ 2) * (Real.log (P : ℝ) + 1) ^ 2 * (P : ℝ) ^ (2 - γ) := by
        congr 1
        rw [← Real.rpow_natCast ((P : ℝ) ^ (1 - γ)) 2, ← Real.rpow_mul hP_pos.le,
          ← Real.rpow_add hP_pos]
        congr 1; push_cast; ring

/-! ## Discrete Orthogonality on `range M` -/

lemma discrete_ortho_int {M : ℕ} (hM : 1 ≤ M) (k : ℤ) :
    ∑ r ∈ range M, ePhase ((k : ℝ) * (r : ℝ) / (M : ℝ)) =
      if (M : ℤ) ∣ k then (M : ℂ) else 0 := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  by_cases hdvd : (M : ℤ) ∣ k
  · rw [if_pos hdvd]
    obtain ⟨m, rfl⟩ := hdvd
    have hterm : ∀ r ∈ range M, ePhase ((((M : ℤ) * m : ℤ) : ℝ) * (r : ℝ) / (M : ℝ)) = 1 := by
      intro r _
      have heq : ((((M : ℤ) * m : ℤ) : ℝ) * (r : ℝ) / (M : ℝ)) = ((m * (r : ℤ) : ℤ) : ℝ) := by
        push_cast; field_simp [hM_pos.ne']
      rw [heq, ePhase_int]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_range, nsmul_eq_mul, mul_one]
  · rw [if_neg hdvd]
    let z : ℂ := ePhase ((k : ℝ) / (M : ℝ))
    have hz1 : z ≠ 1 := by
      intro hz
      unfold z ePhase at hz
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hz
      have him := congrArg Complex.im hm
      have harg : (2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) / (M : ℝ) : ℝ) : ℂ)).im =
          2 * Real.pi * ((k : ℝ) / (M : ℝ)) := by
        have : 2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) / (M : ℝ) : ℝ) : ℂ) =
            ((2 * Real.pi * ((k : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.mul_I_im, Complex.ofReal_re]
      have hmul : (m : ℂ) * (2 * Real.pi * Complex.I) = ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, hmul, Complex.mul_I_im, Complex.ofReal_re] at him
      have hkm : (k : ℝ) / (M : ℝ) = (m : ℝ) := by
        apply mul_left_cancel₀ (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
        linarith
      have hk_eq : (k : ℝ) = (M : ℝ) * (m : ℝ) := by
        rw [← hkm]; field_simp [hM_pos.ne']
      have hk_int : k = (M : ℤ) * m := by exact_mod_cast hk_eq
      exact hdvd ⟨m, hk_int⟩
    have hgeom : (∑ r ∈ range M, ePhase ((k : ℝ) * (r : ℝ) / (M : ℝ))) * (z - 1) = 0 := by
      have hpow : ∀ r : ℕ, ePhase ((k : ℝ) * (r : ℝ) / (M : ℝ)) = z ^ r := by
        intro r
        induction r with
        | zero => simp [ePhase_zero]
        | succ r ih =>
          rw [pow_succ, ← ih]
          unfold z
          rw [← ePhase_add]
          congr 1; push_cast; ring
      simp_rw [hpow]
      rw [geom_sum_mul z M]
      have hzM : z ^ M = 1 := by
        rw [← hpow M]
        have heq : (k : ℝ) * (M : ℝ) / (M : ℝ) = (k : ℝ) := mul_div_cancel_right₀ _ hM_pos.ne'
        rw [heq, ePhase_int]
      rw [hzM, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz1)

lemma discrete_ortho_nat_eq {M a b : ℕ} (ha : a < M) (hb : b < M) :
    ∑ r ∈ range M, ePhase ((((a : ℝ) - (b : ℝ)) * ((r : ℝ) / (M : ℝ)))) =
      if a = b then (M : ℂ) else 0 := by
  have hM : 1 ≤ M := by omega
  have hcast : ∀ r ∈ range M,
      ePhase (((a : ℝ) - (b : ℝ)) * ((r : ℝ) / (M : ℝ))) =
        ePhase ((((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * (r : ℝ) / (M : ℝ)) := by
    intro r _; congr 1; push_cast; ring
  rw [Finset.sum_congr rfl hcast, discrete_ortho_int hM ((a : ℤ) - (b : ℤ))]
  have hiff : ((M : ℤ) ∣ (a : ℤ) - (b : ℤ)) ↔ a = b := by
    constructor
    · rintro ⟨m, hm⟩
      have hab : -((M : ℤ)) < (a : ℤ) - (b : ℤ) ∧ (a : ℤ) - (b : ℤ) < (M : ℤ) := by omega
      have hm0 : m = 0 := by nlinarith
      subst hm0
      simp only [mul_zero] at hm
      omega
    · rintro rfl; simp
  by_cases hab : a = b
  · rw [if_pos (hiff.mpr hab), if_pos hab]
  · rw [if_neg (mt hiff.mp hab), if_neg hab]

lemma discrete_rep_five (w₁ w₂ w₃ w₄ w₅ : ℕ → ℝ) (P M N : ℕ)
    (hM : 5 * P ^ 2 < M) (hN : N < M) :
    ((M : ℂ)⁻¹) * ∑ r ∈ range M,
      quadSum w₁ P ((r : ℝ) / (M : ℝ)) *
      quadSum w₂ P ((r : ℝ) / (M : ℝ)) *
      quadSum w₃ P ((r : ℝ) / (M : ℝ)) *
      quadSum w₄ P ((r : ℝ) / (M : ℝ)) *
      quadSum w₅ P ((r : ℝ) / (M : ℝ)) *
      ePhase (-(N : ℝ) * ((r : ℝ) / (M : ℝ))) =
    ∑ p₁ ∈ Icc 1 P, ∑ p₂ ∈ Icc 1 P, ∑ p₃ ∈ Icc 1 P, ∑ p₄ ∈ Icc 1 P, ∑ p₅ ∈ Icc 1 P,
      if p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2 = N then
        ((w₁ p₁ * w₂ p₂ * w₃ p₃ * w₄ p₄ * w₅ p₅ : ℝ) : ℂ)
      else 0 := by
  have hMpos : 0 < M := by omega
  have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  let S := Icc 1 P
  have hexpand : ∀ r ∈ range M,
      quadSum w₁ P ((r : ℝ) / (M : ℝ)) *
      quadSum w₂ P ((r : ℝ) / (M : ℝ)) *
      quadSum w₃ P ((r : ℝ) / (M : ℝ)) *
      quadSum w₄ P ((r : ℝ) / (M : ℝ)) *
      quadSum w₅ P ((r : ℝ) / (M : ℝ)) *
      ePhase (-(N : ℝ) * ((r : ℝ) / (M : ℝ))) =
      ∑ p₁ ∈ S, ∑ p₂ ∈ S, ∑ p₃ ∈ S, ∑ p₄ ∈ S, ∑ p₅ ∈ S,
        ((w₁ p₁ * w₂ p₂ * w₃ p₃ * w₄ p₄ * w₅ p₅ : ℝ) : ℂ) *
          ePhase (((((p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2 : ℕ) : ℝ) - (N : ℝ)) *
            ((r : ℝ) / (M : ℝ)))) := by
    intro r _
    unfold quadSum
    have hmul5 : ∀ (f₁ f₂ f₃ f₄ f₅ : ℕ → ℂ) (c : ℂ),
        (∑ p₁ ∈ S, f₁ p₁) * (∑ p₂ ∈ S, f₂ p₂) * (∑ p₃ ∈ S, f₃ p₃) *
        (∑ p₄ ∈ S, f₄ p₄) * (∑ p₅ ∈ S, f₅ p₅) * c =
        ∑ p₁ ∈ S, ∑ p₂ ∈ S, ∑ p₃ ∈ S, ∑ p₄ ∈ S, ∑ p₅ ∈ S,
          f₁ p₁ * f₂ p₂ * f₃ p₃ * f₄ p₄ * f₅ p₅ * c := by
      intro f₁ f₂ f₃ f₄ f₅ c
      have h1 : (∑ p₁ ∈ S, f₁ p₁) * (∑ p₂ ∈ S, f₂ p₂) * (∑ p₃ ∈ S, f₃ p₃) *
          (∑ p₄ ∈ S, f₄ p₄) * (∑ p₅ ∈ S, f₅ p₅) * c =
          (∑ p₁ ∈ S, f₁ p₁) * ((∑ p₂ ∈ S, f₂ p₂) * ((∑ p₃ ∈ S, f₃ p₃) *
          ((∑ p₄ ∈ S, f₄ p₄) * ((∑ p₅ ∈ S, f₅ p₅) * c)))) := by ring
      rw [h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₃ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₄ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₅ _ => by ring
    rw [hmul5]
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ =>
      Finset.sum_congr rfl fun p₃ _ => Finset.sum_congr rfl fun p₄ _ =>
        Finset.sum_congr rfl fun p₅ _ => ?_
    have hph : ePhase ((r : ℝ) / (M : ℝ) * (p₁ : ℝ) ^ 2) *
        ePhase ((r : ℝ) / (M : ℝ) * (p₂ : ℝ) ^ 2) *
        ePhase ((r : ℝ) / (M : ℝ) * (p₃ : ℝ) ^ 2) *
        ePhase ((r : ℝ) / (M : ℝ) * (p₄ : ℝ) ^ 2) *
        ePhase ((r : ℝ) / (M : ℝ) * (p₅ : ℝ) ^ 2) *
        ePhase (-(N : ℝ) * ((r : ℝ) / (M : ℝ))) =
        ePhase (((((p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2 : ℕ) : ℝ) - (N : ℝ)) *
          ((r : ℝ) / (M : ℝ)))) := by
      rw [← ePhase_add, ← ePhase_add, ← ePhase_add, ← ePhase_add, ← ePhase_add]
      congr 1; push_cast; ring
    rw [← hph]; push_cast; ring
  rw [Finset.sum_congr rfl hexpand]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₃ hp₃ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₄ hp₄ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₅ hp₅ => ?_
  rw [← Finset.mul_sum, ← mul_assoc]
  have hlt : p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2 < M := by
    have h1 := Nat.pow_le_pow_left (mem_Icc.mp hp₁).2 2
    have h2 := Nat.pow_le_pow_left (mem_Icc.mp hp₂).2 2
    have h3 := Nat.pow_le_pow_left (mem_Icc.mp hp₃).2 2
    have h4 := Nat.pow_le_pow_left (mem_Icc.mp hp₄).2 2
    have h5 := Nat.pow_le_pow_left (mem_Icc.mp hp₅).2 2
    omega
  rw [discrete_ortho_nat_eq hlt hN]
  split_ifs
  · rw [mul_comm _ (M : ℂ), ← mul_assoc, mul_inv_cancel₀ hMne, one_mul]
  · simp

/-! ## Elementary `ℓ² → L⁴` Strichartz / Divisor Inequality for Squares -/

/-- Number of pairs `(a, b) ∈ [1, P]²` with `a² - b² = m` is at most `d(m)`. -/
lemma card_sq_diff_le_divisors (P m : ℕ) (hm : 1 ≤ m) :
    (((Icc 1 P ×ˢ Icc 1 P).filter (fun p => p.2 < p.1 ∧ p.1 ^ 2 - p.2 ^ 2 = m)).card) ≤
      m.divisors.card := by
  refine Finset.card_le_card_of_injOn (fun p => p.1 - p.2) ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, mem_filter, mem_product, mem_Icc, Nat.mem_divisors] at hp ⊢
    refine ⟨⟨p.1 + p.2, ?_⟩, by omega⟩
    have hsq : (p.1 - p.2) * (p.1 + p.2) = p.1 ^ 2 - p.2 ^ 2 := by
      rw [mul_comm, ← Nat.sq_sub_sq]
    rw [hsq, hp.2.2]
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, mem_filter] at hp₁ hp₂
    dsimp only at heq
    have h1 : (p₁.1 - p₁.2) * (p₁.1 + p₁.2) = m := by
      rw [mul_comm, ← Nat.sq_sub_sq, hp₁.2.2]
    have h2 : (p₂.1 - p₂.2) * (p₂.1 + p₂.2) = m := by
      rw [mul_comm, ← Nat.sq_sub_sq, hp₂.2.2]
    have hd_pos : 0 < p₁.1 - p₁.2 := by omega
    have hsum : p₁.1 + p₁.2 = p₂.1 + p₂.2 := by
      apply Nat.eq_of_mul_eq_mul_left hd_pos
      rw [h1, heq, h2]
    ext <;> omega

/-- Discrete fourth-moment `ℓ² → L⁴` bound on quadratic exponential sums via the divisor bound. -/
theorem l2_to_l4_squares (P M : ℕ) (hM : 2 * P ^ 2 < M) (b : ℕ → ℂ)
    {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ m ∈ Icc 1 (P ^ 2), (m.divisors.card : ℝ) ≤ D) :
    (1 / (M : ℝ)) * ∑ r ∈ range M,
      ‖∑ n ∈ Icc 1 P, b n * ePhase (((r : ℝ) / (M : ℝ)) * (n : ℝ) ^ 2)‖ ^ 4 ≤
      (1 + 2 * D) * (∑ n ∈ Icc 1 P, ‖b n‖ ^ 2) ^ 2 := by
  have hMpos : 0 < M := by omega
  have hMRpos : (0 : ℝ) < M := by exact_mod_cast hMpos
  let S := Icc 1 P
  let F : ℕ → ℂ := fun r => ∑ n ∈ S, b n * ePhase (((r : ℝ) / (M : ℝ)) * (n : ℝ) ^ 2)
  -- Express ∑_r ‖F r‖^4 as a real part of a 4-fold sum via orthogonality
  have hnorm4_eq : ∀ r : ℕ, ((‖F r‖ ^ 4 : ℝ) : ℂ) = F r * F r * conj (F r) * conj (F r) := by
    intro r
    have h2 : ((‖F r‖ ^ 2 : ℝ) : ℂ) = F r * conj (F r) := by
      rw [Complex.ofReal_pow]; exact (Complex.mul_conj' (F r)).symm
    calc ((‖F r‖ ^ 4 : ℝ) : ℂ) = ((‖F r‖ ^ 2 : ℝ) : ℂ) * ((‖F r‖ ^ 2 : ℝ) : ℂ) := by
          push_cast; ring
      _ = (F r * conj (F r)) * (F r * conj (F r)) := by rw [h2]
      _ = F r * F r * conj (F r) * conj (F r) := by ring
  have hexpand : ∑ r ∈ range M, ((‖F r‖ ^ 4 : ℝ) : ℂ) =
      (M : ℂ) * ∑ n₁ ∈ S, ∑ n₂ ∈ S, ∑ n₃ ∈ S, ∑ n₄ ∈ S,
        if n₁ ^ 2 + n₂ ^ 2 = n₃ ^ 2 + n₄ ^ 2 then
          b n₁ * b n₂ * conj (b n₃) * conj (b n₄)
        else 0 := by
    have hstep : ∀ r ∈ range M, ((‖F r‖ ^ 4 : ℝ) : ℂ) =
        ∑ n₁ ∈ S, ∑ n₂ ∈ S, ∑ n₃ ∈ S, ∑ n₄ ∈ S,
          (b n₁ * b n₂ * conj (b n₃) * conj (b n₄)) *
            ePhase ((((n₁ ^ 2 + n₂ ^ 2 : ℕ) : ℝ) - ((n₃ ^ 2 + n₄ ^ 2 : ℕ) : ℝ)) *
              ((r : ℝ) / (M : ℝ))) := by
      intro r _
      rw [hnorm4_eq]
      dsimp only [F]
      rw [map_sum]
      simp_rw [map_mul, star_ePhase]
      have hmul4 : ∀ (f₁ f₂ f₃ f₄ : ℕ → ℂ),
          (∑ n₁ ∈ S, f₁ n₁) * (∑ n₂ ∈ S, f₂ n₂) * (∑ n₃ ∈ S, f₃ n₃) * (∑ n₄ ∈ S, f₄ n₄) =
          ∑ n₁ ∈ S, ∑ n₂ ∈ S, ∑ n₃ ∈ S, ∑ n₄ ∈ S, f₁ n₁ * f₂ n₂ * f₃ n₃ * f₄ n₄ := by
        intro f₁ f₂ f₃ f₄
        have h1 : (∑ n₁ ∈ S, f₁ n₁) * (∑ n₂ ∈ S, f₂ n₂) * (∑ n₃ ∈ S, f₃ n₃) * (∑ n₄ ∈ S, f₄ n₄) =
            (∑ n₁ ∈ S, f₁ n₁) * ((∑ n₂ ∈ S, f₂ n₂) * ((∑ n₃ ∈ S, f₃ n₃) * (∑ n₄ ∈ S, f₄ n₄))) := by ring
        rw [h1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n₁ _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n₂ _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n₃ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n₄ _ => by ring
      rw [hmul4]
      refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ =>
        Finset.sum_congr rfl fun n₃ _ => Finset.sum_congr rfl fun n₄ _ => ?_
      have hph : ePhase ((r : ℝ) / (M : ℝ) * (n₁ : ℝ) ^ 2) *
          ePhase ((r : ℝ) / (M : ℝ) * (n₂ : ℝ) ^ 2) *
          ePhase (-((r : ℝ) / (M : ℝ) * (n₃ : ℝ) ^ 2)) *
          ePhase (-((r : ℝ) / (M : ℝ) * (n₄ : ℝ) ^ 2)) =
          ePhase ((((n₁ ^ 2 + n₂ ^ 2 : ℕ) : ℝ) - ((n₃ ^ 2 + n₄ ^ 2 : ℕ) : ℝ)) *
            ((r : ℝ) / (M : ℝ))) := by
        rw [← ePhase_add, ← ePhase_add, ← ePhase_add]
        congr 1; push_cast; ring
      rw [← hph]; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₂ hn₂ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₃ hn₃ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₄ hn₄ => ?_
    rw [← Finset.mul_sum]
    have hlt1 : n₁ ^ 2 + n₂ ^ 2 < M := by
      have h1 := Nat.pow_le_pow_left (mem_Icc.mp hn₁).2 2
      have h2 := Nat.pow_le_pow_left (mem_Icc.mp hn₂).2 2
      omega
    have hlt2 : n₃ ^ 2 + n₄ ^ 2 < M := by
      have h3 := Nat.pow_le_pow_left (mem_Icc.mp hn₃).2 2
      have h4 := Nat.pow_le_pow_left (mem_Icc.mp hn₄).2 2
      omega
    rw [discrete_ortho_nat_eq hlt1 hlt2]
    split_ifs <;> ring
  have hreal : (1 / (M : ℝ)) * ∑ r ∈ range M, ‖F r‖ ^ 4 ≤
      ∑ n₁ ∈ S, ∑ n₂ ∈ S, ∑ n₃ ∈ S, ∑ n₄ ∈ S,
        if n₁ ^ 2 + n₂ ^ 2 = n₃ ^ 2 + n₄ ^ 2 then
          ‖b n₁‖ * ‖b n₂‖ * ‖b n₃‖ * ‖b n₄‖
        else 0 := by
    have hnn : 0 ≤ ∑ r ∈ range M, ‖F r‖ ^ 4 := sum_nonneg fun r _ => by positivity
    have hnorm : ∑ r ∈ range M, ‖F r‖ ^ 4 = ‖∑ r ∈ range M, ((‖F r‖ ^ 4 : ℝ) : ℂ)‖ := by
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    rw [one_div, inv_mul_le_iff₀ hMRpos, hnorm, hexpand, norm_mul, Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
    refine (norm_sum_le _ _).trans (sum_le_sum fun n₁ _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun n₂ _ =>
        (norm_sum_le _ _).trans (sum_le_sum fun n₃ _ =>
          (norm_sum_le _ _).trans (sum_le_sum fun n₄ _ => ?_))))
    split_ifs
    · simp only [norm_mul, Complex.norm_conj]; exact le_rfl
    · simp
  -- Split the 4-fold sum into diagonal (n₁ = n₃), upper (n₁ > n₃), and lower (n₁ < n₃)
  let B : ℕ → ℝ := fun m =>
    ∑ p ∈ (S ×ˢ S).filter (fun p => p.2 < p.1 ∧ p.1 ^ 2 - p.2 ^ 2 = m), ‖b p.1‖ * ‖b p.2‖
  have hB_sq : ∀ m ∈ Icc 1 (P ^ 2), B m ^ 2 ≤ D *
      ∑ p ∈ (S ×ˢ S).filter (fun p => p.2 < p.1 ∧ p.1 ^ 2 - p.2 ^ 2 = m),
        ‖b p.1‖ ^ 2 * ‖b p.2‖ ^ 2 := by
    intro m hm
    have hcs := sq_sum_le_card_mul_sum_sq
      (s := (S ×ˢ S).filter (fun p => p.2 < p.1 ∧ p.1 ^ 2 - p.2 ^ 2 = m))
      (f := fun p => ‖b p.1‖ * ‖b p.2‖)
    have hcard : (((S ×ˢ S).filter (fun p => p.2 < p.1 ∧ p.1 ^ 2 - p.2 ^ 2 = m)).card : ℝ) ≤ D :=
      (Nat.cast_le.mpr (card_sq_diff_le_divisors P m (mem_Icc.mp hm).1)).trans (hD m hm)
    calc B m ^ 2
        ≤ (((S ×ˢ S).filter (fun p => p.2 < p.1 ∧ p.1 ^ 2 - p.2 ^ 2 = m)).card : ℝ) *
            ∑ p ∈ (S ×ˢ S).filter (fun p => p.2 < p.1 ∧ p.1 ^ 2 - p.2 ^ 2 = m),
              (‖b p.1‖ * ‖b p.2‖) ^ 2 := hcs
      _ ≤ D * ∑ p ∈ (S ×ˢ S).filter (fun p => p.2 < p.1 ∧ p.1 ^ 2 - p.2 ^ 2 = m),
            (‖b p.1‖ * ‖b p.2‖) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (sum_nonneg fun _ _ => sq_nonneg _)
      _ = _ := by
          congr 1
          exact sum_congr rfl fun p _ => mul_pow _ _ 2
  have hsum_B_sq : ∑ m ∈ Icc 1 (P ^ 2), B m ^ 2 ≤ D * (∑ n ∈ S, ‖b n‖ ^ 2) ^ 2 := by
    calc ∑ m ∈ Icc 1 (P ^ 2), B m ^ 2
        ≤ ∑ m ∈ Icc 1 (P ^ 2), D *
            ∑ p ∈ (S ×ˢ S).filter (fun p => p.2 < p.1 ∧ p.1 ^ 2 - p.2 ^ 2 = m),
              ‖b p.1‖ ^ 2 * ‖b p.2‖ ^ 2 := sum_le_sum hB_sq
      _ = D * ∑ m ∈ Icc 1 (P ^ 2),
            ∑ p ∈ (S ×ˢ S).filter (fun p => p.2 < p.1 ∧ p.1 ^ 2 - p.2 ^ 2 = m),
              ‖b p.1‖ ^ 2 * ‖b p.2‖ ^ 2 := (mul_sum _ _ _).symm
      _ ≤ D * ∑ p ∈ S ×ˢ S, ‖b p.1‖ ^ 2 * ‖b p.2‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ hD0
          have hdisj : Set.PairwiseDisjoint (↑(Icc 1 (P ^ 2)) : Set ℕ)
              (fun m => (S ×ˢ S).filter (fun p => p.2 < p.1 ∧ p.1 ^ 2 - p.2 ^ 2 = m)) := by
            intro m₁ _ m₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro p hp₁ hp₂
            exact hne ((mem_filter.mp hp₁).2.2.symm.trans (mem_filter.mp hp₂).2.2)
          rw [← Finset.sum_biUnion hdisj]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.biUnion_subset.mpr fun m _ => Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ = D * (∑ n ∈ S, ‖b n‖ ^ 2) ^ 2 := by
          rw [Finset.sum_product, sq, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum S (fun y => ‖b y‖ ^ 2) (‖b x‖ ^ 2)).symm
  -- Rewrite the 4-fold sum as diag + 2 * ∑ B(m)^2
  have h4_le :
      (∑ n₁ ∈ S, ∑ n₂ ∈ S, ∑ n₃ ∈ S, ∑ n₄ ∈ S,
        if n₁ ^ 2 + n₂ ^ 2 = n₃ ^ 2 + n₄ ^ 2 then
          ‖b n₁‖ * ‖b n₂‖ * ‖b n₃‖ * ‖b n₄‖
        else 0) ≤
      (∑ n ∈ S, ‖b n‖ ^ 2) ^ 2 + 2 * ∑ m ∈ Icc 1 (P ^ 2), B m ^ 2 := by
    have hsplit : ∀ n₁ ∈ S, ∀ n₂ ∈ S, ∀ n₃ ∈ S, ∀ n₄ ∈ S,
        (if n₁ ^ 2 + n₂ ^ 2 = n₃ ^ 2 + n₄ ^ 2 then ‖b n₁‖ * ‖b n₂‖ * ‖b n₃‖ * ‖b n₄‖ else 0) =
        (if n₁ = n₃ ∧ n₂ = n₄ then ‖b n₁‖ ^ 2 * ‖b n₂‖ ^ 2 else 0) +
        (if n₃ < n₁ ∧ n₂ < n₄ ∧ n₁ ^ 2 - n₃ ^ 2 = n₄ ^ 2 - n₂ ^ 2 then
          ‖b n₁‖ * ‖b n₃‖ * (‖b n₄‖ * ‖b n₂‖) else 0) +
        (if n₁ < n₃ ∧ n₄ < n₂ ∧ n₃ ^ 2 - n₁ ^ 2 = n₂ ^ 2 - n₄ ^ 2 then
          ‖b n₃‖ * ‖b n₁‖ * (‖b n₂‖ * ‖b n₄‖) else 0) := by
      intro n₁ _ n₂ _ n₃ _ n₄ _
      rcases lt_trichotomy n₁ n₃ with hlt | heq | hgt
      · have hsq_lt : n₁ ^ 2 < n₃ ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
        by_cases hsum : n₁ ^ 2 + n₂ ^ 2 = n₃ ^ 2 + n₄ ^ 2
        · have h42 : n₄ ^ 2 < n₂ ^ 2 := by omega
          have h42' : n₄ < n₂ := by
            by_contra hge
            have := Nat.pow_le_pow_left (not_lt.mp hge) 2
            omega
          have hsub : n₃ ^ 2 - n₁ ^ 2 = n₂ ^ 2 - n₄ ^ 2 := by omega
          rw [if_pos hsum, if_neg (by omega), if_neg (by omega), if_pos ⟨hlt, h42', hsub⟩]
          ring
        · have hnot : ¬ (n₁ < n₃ ∧ n₄ < n₂ ∧ n₃ ^ 2 - n₁ ^ 2 = n₂ ^ 2 - n₄ ^ 2) := by
            rintro ⟨_, h42', hsub⟩
            have : n₄ ^ 2 < n₂ ^ 2 := Nat.pow_lt_pow_left h42' (by norm_num)
            omega
          rw [if_neg hsum, if_neg (by omega), if_neg (by omega), if_neg hnot]; ring
      · subst heq
        by_cases h24 : n₂ = n₄
        · subst h24
          simp only [lt_self_iff_false, false_and, ↓reduceIte, and_self, add_zero]
          ring
        · have hne : n₁ ^ 2 + n₂ ^ 2 ≠ n₁ ^ 2 + n₄ ^ 2 := by
            intro h
            have hsq : n₂ ^ 2 = n₄ ^ 2 := by omega
            have : n₂ = n₄ := by
              rcases lt_trichotomy n₂ n₄ with h1 | h1 | h1
              · exact absurd hsq (Nat.pow_lt_pow_left h1 (by norm_num)).ne
              · exact h1
              · exact absurd hsq (Nat.pow_lt_pow_left h1 (by norm_num)).ne'
            exact h24 this
          rw [if_neg hne, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
      · have hsq_gt : n₃ ^ 2 < n₁ ^ 2 := Nat.pow_lt_pow_left hgt (by norm_num)
        by_cases hsum : n₁ ^ 2 + n₂ ^ 2 = n₃ ^ 2 + n₄ ^ 2
        · have h24 : n₂ ^ 2 < n₄ ^ 2 := by omega
          have h24' : n₂ < n₄ := by
            by_contra hge
            have := Nat.pow_le_pow_left (not_lt.mp hge) 2
            omega
          have hsub : n₁ ^ 2 - n₃ ^ 2 = n₄ ^ 2 - n₂ ^ 2 := by omega
          rw [if_pos hsum, if_neg (by omega), if_pos ⟨hgt, h24', hsub⟩, if_neg (by omega)]
          ring
        · have hnot : ¬ (n₃ < n₁ ∧ n₂ < n₄ ∧ n₁ ^ 2 - n₃ ^ 2 = n₄ ^ 2 - n₂ ^ 2) := by
            rintro ⟨_, h24', hsub⟩
            have : n₂ ^ 2 < n₄ ^ 2 := Nat.pow_lt_pow_left h24' (by norm_num)
            omega
          rw [if_neg hsum, if_neg (by omega), if_neg hnot, if_neg (by omega)]; ring
    have hdiag :
        (∑ n₁ ∈ S, ∑ n₂ ∈ S, ∑ n₃ ∈ S, ∑ n₄ ∈ S,
          if n₁ = n₃ ∧ n₂ = n₄ then ‖b n₁‖ ^ 2 * ‖b n₂‖ ^ 2 else 0) =
        (∑ n ∈ S, ‖b n‖ ^ 2) ^ 2 := by
      have h1 : ∀ n₁ ∈ S, ∀ n₂ ∈ S,
          (∑ n₃ ∈ S, ∑ n₄ ∈ S, if n₁ = n₃ ∧ n₂ = n₄ then ‖b n₁‖ ^ 2 * ‖b n₂‖ ^ 2 else 0) =
          ‖b n₁‖ ^ 2 * ‖b n₂‖ ^ 2 := by
        intro n₁ hn₁ n₂ hn₂
        rw [Finset.sum_eq_single n₁]
        · rw [Finset.sum_eq_single n₂]
          · simp
          · intro n₄ _ hne; simp [Ne.symm hne]
          · intro h; exact absurd hn₂ h
        · intro n₃ _ hne; apply Finset.sum_eq_zero; intro n₄ _; simp [Ne.symm hne]
        · intro h; exact absurd hn₁ h
      calc _ = ∑ n₁ ∈ S, ∑ n₂ ∈ S, ‖b n₁‖ ^ 2 * ‖b n₂‖ ^ 2 :=
            Finset.sum_congr rfl fun n₁ hn₁ => Finset.sum_congr rfl fun n₂ hn₂ => h1 n₁ hn₁ n₂ hn₂
        _ = (∑ n ∈ S, ‖b n‖ ^ 2) ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun n₁ _ => (Finset.mul_sum _ _ _).symm
    have hupper :
        (∑ n₁ ∈ S, ∑ n₂ ∈ S, ∑ n₃ ∈ S, ∑ n₄ ∈ S,
          if n₃ < n₁ ∧ n₂ < n₄ ∧ n₁ ^ 2 - n₃ ^ 2 = n₄ ^ 2 - n₂ ^ 2 then
            ‖b n₁‖ * ‖b n₃‖ * (‖b n₄‖ * ‖b n₂‖) else 0) =
        ∑ m ∈ Icc 1 (P ^ 2), B m ^ 2 := by
      -- Express ∑_m B(m)^2 as a 4-fold sum
      have hBm : ∀ m ∈ Icc 1 (P ^ 2), B m ^ 2 =
          ∑ p ∈ S ×ˢ S, ∑ q ∈ S ×ˢ S,
            if (p.2 < p.1 ∧ p.1 ^ 2 - p.2 ^ 2 = m) ∧ (q.2 < q.1 ∧ q.1 ^ 2 - q.2 ^ 2 = m) then
              ‖b p.1‖ * ‖b p.2‖ * (‖b q.1‖ * ‖b q.2‖) else 0 := by
        intro m _
        dsimp only [B]
        rw [sq, Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hp : p.2 < p.1 ∧ p.1 ^ 2 - p.2 ^ 2 = m
        · by_cases hq : q.2 < q.1 ∧ q.1 ^ 2 - q.2 ^ 2 = m
          · simp only [hp, hq, and_self, ↓reduceIte]
          · simp only [hp, hq, and_false, ↓reduceIte, mul_zero]
        · simp only [hp, false_and, ↓reduceIte, zero_mul]
      rw [Finset.sum_congr rfl hBm]
      have hswap_m :
          (∑ m ∈ Icc 1 (P ^ 2), ∑ p ∈ S ×ˢ S, ∑ q ∈ S ×ˢ S,
            if (p.2 < p.1 ∧ p.1 ^ 2 - p.2 ^ 2 = m) ∧ (q.2 < q.1 ∧ q.1 ^ 2 - q.2 ^ 2 = m) then
              ‖b p.1‖ * ‖b p.2‖ * (‖b q.1‖ * ‖b q.2‖) else 0) =
          ∑ p ∈ S ×ˢ S, ∑ q ∈ S ×ˢ S,
            if p.2 < p.1 ∧ q.2 < q.1 ∧ p.1 ^ 2 - p.2 ^ 2 = q.1 ^ 2 - q.2 ^ 2 then
              ‖b p.1‖ * ‖b p.2‖ * (‖b q.1‖ * ‖b q.2‖) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hcond : p.2 < p.1 ∧ q.2 < q.1 ∧ p.1 ^ 2 - p.2 ^ 2 = q.1 ^ 2 - q.2 ^ 2
        · rw [if_pos hcond]
          have hm_mem : p.1 ^ 2 - p.2 ^ 2 ∈ Icc 1 (P ^ 2) := by
            have hp1 : p.1 ≤ P := (mem_Icc.mp (mem_product.mp hp).1).2
            have hsq_lt : p.2 ^ 2 < p.1 ^ 2 := Nat.pow_lt_pow_left hcond.1 (by norm_num)
            have hsq_le : p.1 ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left hp1 2
            exact mem_Icc.mpr ⟨by omega, by omega⟩
          rw [Finset.sum_eq_single (p.1 ^ 2 - p.2 ^ 2)]
          · rw [if_pos ⟨⟨hcond.1, rfl⟩, ⟨hcond.2.1, hcond.2.2.symm⟩⟩]
          · intro m _ hne; rw [if_neg (by tauto)]
          · intro h; exact absurd hm_mem h
        · rw [if_neg hcond]
          apply Finset.sum_eq_zero
          intro m _
          rw [if_neg]; rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
          exact hcond ⟨h1, h3, h2.trans h4.symm⟩
      rw [hswap_m, Finset.sum_product]
      simp_rw [Finset.sum_product]
      -- Reorder `(n₁, n₂, n₃, n₄)` to `(n₁, n₃, n₄, n₂)`
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      calc ∑ n₂ ∈ S, ∑ n₃ ∈ S, ∑ n₄ ∈ S,
            (if n₃ < n₁ ∧ n₂ < n₄ ∧ n₁ ^ 2 - n₃ ^ 2 = n₄ ^ 2 - n₂ ^ 2 then
              ‖b n₁‖ * ‖b n₃‖ * (‖b n₄‖ * ‖b n₂‖) else 0)
          = ∑ n₃ ∈ S, ∑ n₂ ∈ S, ∑ n₄ ∈ S,
            (if n₃ < n₁ ∧ n₂ < n₄ ∧ n₁ ^ 2 - n₃ ^ 2 = n₄ ^ 2 - n₂ ^ 2 then
              ‖b n₁‖ * ‖b n₃‖ * (‖b n₄‖ * ‖b n₂‖) else 0) := Finset.sum_comm
        _ = ∑ n₃ ∈ S, ∑ n₄ ∈ S, ∑ n₂ ∈ S,
            (if n₃ < n₁ ∧ n₂ < n₄ ∧ n₁ ^ 2 - n₃ ^ 2 = n₄ ^ 2 - n₂ ^ 2 then
              ‖b n₁‖ * ‖b n₃‖ * (‖b n₄‖ * ‖b n₂‖) else 0) :=
            Finset.sum_congr rfl fun n₃ _ => Finset.sum_comm
    have hlower :
        (∑ n₁ ∈ S, ∑ n₂ ∈ S, ∑ n₃ ∈ S, ∑ n₄ ∈ S,
          if n₁ < n₃ ∧ n₄ < n₂ ∧ n₃ ^ 2 - n₁ ^ 2 = n₂ ^ 2 - n₄ ^ 2 then
            ‖b n₃‖ * ‖b n₁‖ * (‖b n₂‖ * ‖b n₄‖) else 0) =
        ∑ m ∈ Icc 1 (P ^ 2), B m ^ 2 := by
      rw [← hupper]
      -- Reorder `(n₁, n₂, n₃, n₄) ↦ (n₃, n₄, n₁, n₂)`
      calc ∑ n₁ ∈ S, ∑ n₂ ∈ S, ∑ n₃ ∈ S, ∑ n₄ ∈ S,
            (if n₁ < n₃ ∧ n₄ < n₂ ∧ n₃ ^ 2 - n₁ ^ 2 = n₂ ^ 2 - n₄ ^ 2 then
              ‖b n₃‖ * ‖b n₁‖ * (‖b n₂‖ * ‖b n₄‖) else 0)
          = ∑ n₁ ∈ S, ∑ n₃ ∈ S, ∑ n₂ ∈ S, ∑ n₄ ∈ S,
            (if n₁ < n₃ ∧ n₄ < n₂ ∧ n₃ ^ 2 - n₁ ^ 2 = n₂ ^ 2 - n₄ ^ 2 then
              ‖b n₃‖ * ‖b n₁‖ * (‖b n₂‖ * ‖b n₄‖) else 0) :=
            Finset.sum_congr rfl fun n₁ _ => Finset.sum_comm
        _ = ∑ n₃ ∈ S, ∑ n₁ ∈ S, ∑ n₂ ∈ S, ∑ n₄ ∈ S,
            (if n₁ < n₃ ∧ n₄ < n₂ ∧ n₃ ^ 2 - n₁ ^ 2 = n₂ ^ 2 - n₄ ^ 2 then
              ‖b n₃‖ * ‖b n₁‖ * (‖b n₂‖ * ‖b n₄‖) else 0) := Finset.sum_comm
        _ = ∑ n₃ ∈ S, ∑ n₁ ∈ S, ∑ n₄ ∈ S, ∑ n₂ ∈ S,
            (if n₁ < n₃ ∧ n₄ < n₂ ∧ n₃ ^ 2 - n₁ ^ 2 = n₂ ^ 2 - n₄ ^ 2 then
              ‖b n₃‖ * ‖b n₁‖ * (‖b n₂‖ * ‖b n₄‖) else 0) :=
            Finset.sum_congr rfl fun n₃ _ => Finset.sum_congr rfl fun n₁ _ => Finset.sum_comm
        _ = ∑ n₃ ∈ S, ∑ n₄ ∈ S, ∑ n₁ ∈ S, ∑ n₂ ∈ S,
            (if n₁ < n₃ ∧ n₄ < n₂ ∧ n₃ ^ 2 - n₁ ^ 2 = n₂ ^ 2 - n₄ ^ 2 then
              ‖b n₃‖ * ‖b n₁‖ * (‖b n₂‖ * ‖b n₄‖) else 0) :=
            Finset.sum_congr rfl fun n₃ _ => Finset.sum_comm
    have htot_eq :
        (∑ n₁ ∈ S, ∑ n₂ ∈ S, ∑ n₃ ∈ S, ∑ n₄ ∈ S,
          if n₁ ^ 2 + n₂ ^ 2 = n₃ ^ 2 + n₄ ^ 2 then
            ‖b n₁‖ * ‖b n₂‖ * ‖b n₃‖ * ‖b n₄‖ else 0) =
        (∑ n₁ ∈ S, ∑ n₂ ∈ S, ∑ n₃ ∈ S, ∑ n₄ ∈ S,
          if n₁ = n₃ ∧ n₂ = n₄ then ‖b n₁‖ ^ 2 * ‖b n₂‖ ^ 2 else 0) +
        (∑ n₁ ∈ S, ∑ n₂ ∈ S, ∑ n₃ ∈ S, ∑ n₄ ∈ S,
          if n₃ < n₁ ∧ n₂ < n₄ ∧ n₁ ^ 2 - n₃ ^ 2 = n₄ ^ 2 - n₂ ^ 2 then
            ‖b n₁‖ * ‖b n₃‖ * (‖b n₄‖ * ‖b n₂‖) else 0) +
        (∑ n₁ ∈ S, ∑ n₂ ∈ S, ∑ n₃ ∈ S, ∑ n₄ ∈ S,
          if n₁ < n₃ ∧ n₄ < n₂ ∧ n₃ ^ 2 - n₁ ^ 2 = n₂ ^ 2 - n₄ ^ 2 then
            ‖b n₃‖ * ‖b n₁‖ * (‖b n₂‖ * ‖b n₄‖) else 0) := by
      have hcongr := Finset.sum_congr rfl fun n₁ hn₁ =>
        Finset.sum_congr rfl fun n₂ hn₂ =>
          Finset.sum_congr rfl fun n₃ hn₃ =>
            Finset.sum_congr rfl fun n₄ hn₄ => hsplit n₁ hn₁ n₂ hn₂ n₃ hn₃ n₄ hn₄
      rw [hcongr]
      simp only [Finset.sum_add_distrib]
    rw [htot_eq, hdiag, hupper, hlower]
    linarith
  have hfinal := hreal.trans h4_le
  nlinarith [hsum_B_sq]

end

end Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares
