import Mathlib
import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation
import Conjectures.Goldbach.KcOmegaParityExceptionalIntervalV2.MertensPnt
import Conjectures.Goldbach.KcOmegaParityExceptionalIntervalV2.VaughanSplit

/-!
# Unified Type I engine for Moebius and Liouville shifted-prime sums

Wraps `ChowlaPoolTypeI.typeI_phiJ_bound` (for `moebius`) and
`ChowlaLiouvilleTypeI.typeI_phiJ_liouville_bound` (for `liouville`), proves discrete
Abel summation with `Real.log`, and bounds the Type I log sum, Type I bilinear sum,
and the Type II bottom remainder sum arising from `VaughanSplit`.
-/

namespace KcOmegaParityExceptionalIntervalV2.TypeIEngine

open Finset ArithmeticFunction KcOmegaParityExceptionalIntervalV2.MertensPnt KcOmegaParityExceptionalIntervalV2.VaughanSplit
open scoped BigOperators Classical

/-- Unified arithmetic function: `liouville` if `isLiou = true`, `moebius` if `isLiou = false`. -/
def targetFn (isLiou : Bool) (v : ℕ) : ℤ :=
  if isLiou then ArithmeticFunction.liouville v else ArithmeticFunction.moebius v

lemma abs_targetFn_le_one (isLiou : Bool) (v : ℕ) : |(targetFn isLiou v : ℝ)| ≤ 1 := by
  unfold targetFn
  cases isLiou
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := v)
  · simp only [↓reduceIte]
    by_cases hv : v = 0
    · subst hv; simp
    · rw [ArithmeticFunction.liouville_apply hv]
      simp

/-- Unified GRH Type I bound for `targetFn isLiou` with `H = h = N`, `g_sm = ∅`,
and `c.Coprime N ∧ isRough z c`. -/
lemma unified_typeI_phiJ_bound (isLiou : Bool) (hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ))
    {ε A_t : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hAt : 1 ≤ A_t) (k : ℕ) :
    ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let L : ℝ := Real.log (N : ℝ)
      let z : ℕ := ⌊Real.exp (L ^ (1 / 2 - ε / 16))⌋₊
      ∀ (J Avoid : Finset ℕ),
        J ⊆ Finset.range (ChowlaPoolTypeI.poolB ε N) → J.card = 3 * k →
        Avoid ⊆ Finset.range (ChowlaPoolTypeI.poolB ε N) →
      ∀ (q N₁ N₂ : ℕ), 1 ≤ q → q.Coprime N → (q : ℝ) ≤ (N : ℝ) ^ (3 / 50 : ℝ) →
        N₁ ≤ N₂ → q * N₂ < N →
        |∑ c ∈ Finset.Ioc N₁ N₂,
          if c.Coprime N ∧ ChowlaCore.isRough z c ∧
             ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε N j (N - q * c)) ∧
              (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε N j (N - q * c)))
          then (targetFn isLiou (N - q * c) : ℝ) else 0| ≤
          ((N₂ - N₁ : ℕ) : ℝ) / L ^ A_t + (N : ℝ) ^ (85 / 100 : ℝ) := by
  have hh_lo : ∀ N : ℕ, 100 ≤ N →
      (N : ℝ) * Real.exp (-((Real.log (N : ℝ)) ^ (3 / 5 : ℝ))) ≤ (N : ℝ) := by
    intro N hN
    have hLnn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hexp : Real.exp (-((Real.log (N : ℝ)) ^ (3 / 5 : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hLnn _))
    exact mul_le_of_le_one_right (Nat.cast_nonneg N) hexp
  cases isLiou
  · obtain ⟨N₀, hN₀, hbd⟩ := ChowlaPoolTypeI.typeI_phiJ_bound hGRH hε0 hε1 hAt k
    refine ⟨N₀, hN₀, fun N hN => ?_⟩
    dsimp only
    intro J Avoid hJsub hJcard hAvoid q N₁ N₂ hq hqN hq_le hN12 hqN2
    have hraw := hbd N N hN (dvd_refl N) (hh_lo N (hN₀.trans hN))
      J Avoid hJsub hJcard hAvoid ∅ (by simp) q N₁ N₂ hq hqN hq_le hN12 hqN2
    have hcongr :
        (∑ c ∈ Finset.Ioc N₁ N₂,
          if c.Coprime N ∧ ChowlaCore.isRough ⌊Real.exp ((Real.log (N : ℝ)) ^ (1 / 2 - ε / 16))⌋₊ c ∧
             ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε N j (N - q * c)) ∧
              (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε N j (N - q * c)))
          then (targetFn false (N - q * c) : ℝ) else 0) =
        (∑ c ∈ Finset.Ioc N₁ N₂,
          if c.Coprime N ∧
             (∀ p ∈ (Finset.Icc 1 ⌊Real.exp ((Real.log (N : ℝ)) ^ (1 / 2 - ε / 16))⌋₊).filter
               (fun p => p.Prime ∧ p.Coprime N), ¬ p ∣ c) ∧
             (∀ p ∈ (∅ : Finset ℕ), ¬ p ∣ N - q * c) ∧
             ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε N j (N - q * c)) ∧
              (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε N j (N - q * c)))
          then (ArithmeticFunction.moebius (N - q * c) : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc1 : 1 ≤ c := by have := (Finset.mem_Ioc.mp hc).1; omega
      simp only [targetFn, Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty, IsEmpty.forall_iff,
        implies_true, true_and]
      by_cases hcop : c.Coprime N
      · simp only [hcop, true_and, isRough_iff_not_dvd_P1 hc1 hcop]
      · simp only [hcop, false_and, ↓reduceIte]
    rw [hcongr]
    exact hraw
  · obtain ⟨N₀, hN₀, hbd⟩ := ChowlaLiouvilleTypeI.typeI_phiJ_liouville_bound hGRH hε0 hε1 hAt k
    refine ⟨N₀, hN₀, fun N hN => ?_⟩
    dsimp only
    intro J Avoid hJsub hJcard hAvoid q N₁ N₂ hq hqN hq_le hN12 hqN2
    have hraw := hbd N N hN (dvd_refl N) (hh_lo N (hN₀.trans hN))
      J Avoid hJsub hJcard hAvoid q N₁ N₂ hq hqN hq_le hN12 hqN2
    have hcongr :
        (∑ c ∈ Finset.Ioc N₁ N₂,
          if c.Coprime N ∧ ChowlaCore.isRough ⌊Real.exp ((Real.log (N : ℝ)) ^ (1 / 2 - ε / 16))⌋₊ c ∧
             ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε N j (N - q * c)) ∧
              (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε N j (N - q * c)))
          then (targetFn true (N - q * c) : ℝ) else 0) =
        (∑ c ∈ Finset.Ioc N₁ N₂,
          if c.Coprime N ∧
             (∀ p ∈ (Finset.Icc 1 ⌊Real.exp ((Real.log (N : ℝ)) ^ (1 / 2 - ε / 16))⌋₊).filter
               (fun p => p.Prime ∧ p.Coprime N), ¬ p ∣ c) ∧
             ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε N j (N - q * c)) ∧
              (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε N j (N - q * c)))
          then (ArithmeticFunction.liouville (N - q * c) : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc1 : 1 ≤ c := by have := (Finset.mem_Ioc.mp hc).1; omega
      simp only [targetFn, ↓reduceIte]
      by_cases hcop : c.Coprime N
      · simp only [hcop, true_and, isRough_iff_not_dvd_P1 hc1 hcop]
      · simp only [hcop, false_and, ↓reduceIte]
    rw [hcongr]
    exact hraw

/-- Discrete Abel summation for `Real.log` weight: if all initial sub-sums on `Ioc N₁ k`
(`k ≤ U`) are bounded by `B`, then the log-weighted sum on `Ioc N₁ U` is bounded by `2 * log N * B`. -/
lemma abel_log_bound {N₁ U N : ℕ} {B : ℝ} (hB : 0 ≤ B) (hNU : U ≤ N) (hN2 : 2 ≤ N)
    (g : ℕ → ℝ) (hS : ∀ k ∈ Finset.Icc N₁ U, |∑ c ∈ Finset.Ioc N₁ k, g c| ≤ B) :
    |∑ c ∈ Finset.Ioc N₁ U, Real.log (c : ℝ) * g c| ≤ 2 * Real.log (N : ℝ) * B := by
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  by_cases hlt : N₁ < U
  · let S : ℕ → ℝ := fun k => ∑ c ∈ Finset.Ioc N₁ k, g c
    have hS0 : S N₁ = 0 := by
      dsimp only [S]
      rw [Finset.Ioc_eq_empty (lt_irrefl N₁), Finset.sum_empty]
    have hdiff : ∀ c ∈ Finset.Ioc N₁ U, Real.log (c : ℝ) * g c = (S c - S (c - 1)) * Real.log (c : ℝ) := by
      intro c hc
      have hc1 : N₁ < c := (Finset.mem_Ioc.mp hc).1
      have hIoc : Finset.Ioc N₁ c = insert c (Finset.Ioc N₁ (c - 1)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : c ∉ Finset.Ioc N₁ (c - 1) := by simp; omega
      dsimp only [S]
      rw [hIoc, Finset.sum_insert hnot]
      ring
    rw [Finset.sum_congr rfl hdiff, sum_Ioc_diff_mul N₁ U hlt S (fun k => Real.log (k : ℝ)),
      hS0, zero_mul, sub_zero]
    have hSU : |S U| ≤ B := hS U (Finset.mem_Icc.mpr ⟨hlt.le, le_refl U⟩)
    have hlogU_nn : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ U))
    have hlogU_le : Real.log (U : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hNU)
    have hterm1 : |S U * Real.log (U : ℝ)| ≤ Real.log (N : ℝ) * B := by
      rw [abs_mul, abs_of_nonneg hlogU_nn]
      calc |S U| * Real.log (U : ℝ) ≤ B * Real.log (N : ℝ) :=
            mul_le_mul hSU hlogU_le hlogU_nn hB
        _ = Real.log (N : ℝ) * B := mul_comm _ _
    have htel : ∀ U' : ℕ, N₁ < U' →
        ∑ k ∈ Finset.Ico (N₁ + 1) U', (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) =
        Real.log (U' : ℝ) - Real.log ((N₁ + 1 : ℕ) : ℝ) := by
      intro U' hlt'
      induction U', hlt' using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hI : Finset.Ico (N₁ + 1) (m + 1) = insert m (Finset.Ico (N₁ + 1) m) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp), ih]
        ring
    have hterm2 : |∑ k ∈ Finset.Ico (N₁ + 1) U, S k * (Real.log (k : ℝ) - Real.log ((k + 1 : ℕ) : ℝ))| ≤
        Real.log (N : ℝ) * B := by
      calc _ ≤ ∑ k ∈ Finset.Ico (N₁ + 1) U, |S k * (Real.log (k : ℝ) - Real.log ((k + 1 : ℕ) : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Ico (N₁ + 1) U, B * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rcases Finset.mem_Ico.mp hk with ⟨hklo, hkhi⟩
            have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
            have hlog_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
              Real.log_le_log hk_pos (by exact_mod_cast (by omega : k ≤ k + 1))
            rw [abs_mul, abs_of_nonpos (show Real.log (k : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) ≤ 0 by linarith), neg_sub]
            exact mul_le_mul_of_nonneg_right (hS k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) (by linarith)
        _ = B * ∑ k ∈ Finset.Ico (N₁ + 1) U, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ = B * (Real.log (U : ℝ) - Real.log ((N₁ + 1 : ℕ) : ℝ)) := by rw [htel U hlt]
        _ ≤ B * Real.log (N : ℝ) := by
            have hlog1_nn : 0 ≤ Real.log ((N₁ + 1 : ℕ) : ℝ) :=
              Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N₁ + 1))
            exact mul_le_mul_of_nonneg_left (by linarith) hB
        _ = Real.log (N : ℝ) * B := mul_comm _ _
    exact (abs_add_le _ _).trans (by linarith)
  · have hempty : Finset.Ioc N₁ U = ∅ := by
      ext c; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty, abs_zero]
    positivity

/-- Telescoping bound on a subset of blocks along a monotone chain `lo b ≤ hi b = lo (b + 1)`. -/
lemma sum_chain_diff_le {K M_max : ℕ} (lo hi φ : ℕ → ℕ)
    (hle : ∀ b < K, lo b ≤ hi b)
    (hstep : ∀ b, b + 1 < K → lo (b + 1) = hi b)
    (hφ : Monotone φ)
    (S : Finset ℕ) (hSK : S ⊆ Finset.range K) (hSmax : ∀ b ∈ S, hi b ≤ M_max) :
    ∑ b ∈ S, ((φ (hi b) - φ (lo b) : ℕ) : ℝ) ≤ (φ M_max : ℝ) := by
  by_cases hSne : S.Nonempty
  · set bmax := S.max' hSne
    have hbmax_mem : bmax ∈ S := Finset.max'_mem S hSne
    have hbmax_lt : bmax < K := Finset.mem_range.mp (hSK hbmax_mem)
    have hSsub : S ⊆ Finset.range (bmax + 1) := fun b hb =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S b hb))
    have htel : ∀ m < K, ∑ b ∈ Finset.range (m + 1), ((φ (hi b) - φ (lo b) : ℕ) : ℝ) =
        (φ (hi m) : ℝ) - (φ (lo 0) : ℝ) := by
      intro m hm
      induction m with
      | zero =>
        simp only [zero_add, Finset.range_one, Finset.sum_singleton]
        rw [Nat.cast_sub (hφ (hle 0 hm))]
      | succ t ih =>
        rw [Finset.sum_range_succ, ih (by omega), Nat.cast_sub (hφ (hle (t + 1) hm)),
          hstep t hm]
        ring
    calc ∑ b ∈ S, ((φ (hi b) - φ (lo b) : ℕ) : ℝ)
        ≤ ∑ b ∈ Finset.range (bmax + 1), ((φ (hi b) - φ (lo b) : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSsub fun _ _ _ => Nat.cast_nonneg _
      _ = (φ (hi bmax) : ℝ) - (φ (lo 0) : ℝ) := htel bmax hbmax_lt
      _ ≤ (φ (hi bmax) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (φ (lo 0))]
      _ ≤ (φ M_max : ℝ) := by exact_mod_cast hφ (hSmax bmax hbmax_mem)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty]
    exact Nat.cast_nonneg _

/-- Type I bound for the log-weighted Vaughan sum (Term 1 of `vaughan_rough_sum_decomp`). -/
lemma typeI_log_vaughan_bound {N W z : ℕ} {A_t : ℝ}
    (hN : 2 ≤ N) (hW : 1 ≤ W) (hW_le : (W : ℝ) ≤ (N : ℝ) ^ (3 / 50 : ℝ))
    (F : ℕ → ℝ)
    (hTypeI : ∀ (q N₁ N₂ : ℕ), 1 ≤ q → q.Coprime N → (q : ℝ) ≤ (N : ℝ) ^ (3 / 50 : ℝ) →
      N₁ ≤ N₂ → q * N₂ < N →
      |∑ c ∈ Finset.Ioc N₁ N₂,
        if c.Coprime N ∧ ChowlaCore.isRough z c then F (N - q * c) else 0| ≤
        ((N₂ - N₁ : ℕ) : ℝ) / (Real.log (N : ℝ)) ^ A_t + (N : ℝ) ^ (85 / 100 : ℝ)) :
    let L : ℝ := Real.log (N : ℝ)
    |∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime N ∧ ChowlaCore.isRough z d),
      (ArithmeticFunction.moebius d : ℝ) *
        ∑ c ∈ (Finset.Ioc (W / d) ((N - 1) / d)).filter (fun c => c.Coprime N ∧ ChowlaCore.isRough z c),
          Real.log (c : ℝ) * F (N - d * c)| ≤
      2 * L * ((N : ℝ) * (1 + Real.log (W : ℝ)) / L ^ A_t + (W : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ)) := by
  intro L
  have hLpos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hper_d : ∀ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime N ∧ ChowlaCore.isRough z d),
      |(ArithmeticFunction.moebius d : ℝ) *
        ∑ c ∈ (Finset.Ioc (W / d) ((N - 1) / d)).filter (fun c => c.Coprime N ∧ ChowlaCore.isRough z c),
          Real.log (c : ℝ) * F (N - d * c)| ≤
      2 * L * (((N : ℝ) / (d : ℝ)) / L ^ A_t + (N : ℝ) ^ (85 / 100 : ℝ)) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdI, hdcop, _⟩
    rcases Finset.mem_Icc.mp hdI with ⟨hd1, hdW⟩
    have hmoeb : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    rw [abs_mul]
    set N₁ := W / d
    set U := (N - 1) / d
    set B_d : ℝ := ((N : ℝ) / (d : ℝ)) / L ^ A_t + (N : ℝ) ^ (85 / 100 : ℝ)
    have hBd_nn : 0 ≤ B_d := by dsimp [B_d]; positivity
    have hinner :
        |∑ c ∈ (Finset.Ioc N₁ U).filter (fun c => c.Coprime N ∧ ChowlaCore.isRough z c),
          Real.log (c : ℝ) * F (N - d * c)| ≤ 2 * L * B_d := by
      rw [Finset.sum_filter]
      have hcongr :
          (∑ c ∈ Finset.Ioc N₁ U, if c.Coprime N ∧ ChowlaCore.isRough z c
            then Real.log (c : ℝ) * F (N - d * c) else 0) =
          ∑ c ∈ Finset.Ioc N₁ U, Real.log (c : ℝ) *
            (if c.Coprime N ∧ ChowlaCore.isRough z c then F (N - d * c) else 0) :=
        Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
      rw [hcongr]
      refine abel_log_bound hBd_nn (Nat.div_le_self (N - 1) d |>.trans (Nat.sub_le N 1)) hN _ ?_
      intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
      have hd_le : (d : ℝ) ≤ (N : ℝ) ^ (3 / 50 : ℝ) :=
        (Nat.cast_le.mpr hdW).trans hW_le
      have hdk_lt : d * k < N := by
        have h1 : d * k ≤ d * ((N - 1) / d) := Nat.mul_le_mul_left d hk2
        have h2 : d * ((N - 1) / d) ≤ N - 1 := Nat.mul_div_le (N - 1) d
        omega
      have hti := hTypeI d N₁ k hd1 hdcop hd_le hk1 hdk_lt
      refine hti.trans ?_
      have hk_le_Nd : ((k - N₁ : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hd1)]
        have h1 : (k - N₁) * d ≤ k * d := Nat.mul_le_mul_right d (Nat.sub_le k N₁)
        have h2 : k * d ≤ N := by rw [mul_comm]; exact hdk_lt.le
        exact_mod_cast h1.trans h2
      have hdiv := div_le_div_of_nonneg_right hk_le_Nd (Real.rpow_pos_of_pos hLpos A_t).le
      dsimp only [B_d]; linarith
    calc |(ArithmeticFunction.moebius d : ℝ)| * _
        ≤ 1 * (2 * L * B_d) := mul_le_mul hmoeb hinner (abs_nonneg _) zero_le_one
      _ = 2 * L * B_d := one_mul _
  have hharm : ∑ d ∈ Finset.Icc 1 W, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (W : ℝ) :=
    ChowlaCore.harmonic_sum_le W hW
  calc |∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime N ∧ ChowlaCore.isRough z d),
        (ArithmeticFunction.moebius d : ℝ) *
          ∑ c ∈ (Finset.Ioc (W / d) ((N - 1) / d)).filter (fun c => c.Coprime N ∧ ChowlaCore.isRough z c),
            Real.log (c : ℝ) * F (N - d * c)|
      ≤ ∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime N ∧ ChowlaCore.isRough z d),
          |(ArithmeticFunction.moebius d : ℝ) *
            ∑ c ∈ (Finset.Ioc (W / d) ((N - 1) / d)).filter (fun c => c.Coprime N ∧ ChowlaCore.isRough z c),
              Real.log (c : ℝ) * F (N - d * c)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime N ∧ ChowlaCore.isRough z d),
          2 * L * (((N : ℝ) / (d : ℝ)) / L ^ A_t + (N : ℝ) ^ (85 / 100 : ℝ)) :=
        Finset.sum_le_sum hper_d
    _ ≤ ∑ d ∈ Finset.Icc 1 W,
          2 * L * (((N : ℝ) / (d : ℝ)) / L ^ A_t + (N : ℝ) ^ (85 / 100 : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    _ = 2 * L * (((N : ℝ) / L ^ A_t) * (∑ d ∈ Finset.Icc 1 W, (1 : ℝ) / (d : ℝ)) +
          (W : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
          show W + 1 - 1 = W by omega, nsmul_eq_mul, Finset.mul_sum]
        congr 2
        refine Finset.sum_congr rfl fun d _ => by ring
    _ ≤ 2 * L * (((N : ℝ) / L ^ A_t) * (1 + Real.log (W : ℝ)) + (W : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := mul_le_mul_of_nonneg_left hharm (show (0 : ℝ) ≤ (N : ℝ) / L ^ A_t by positivity)
        linarith
    _ = 2 * L * ((N : ℝ) * (1 + Real.log (W : ℝ)) / L ^ A_t + (W : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ)) := by ring

/-- Type I bound for the bilinear Vaughan sum (Term 2 of `vaughan_rough_sum_decomp`). -/
lemma typeI_bilinear_vaughan_bound {N W z : ℕ} {A_t : ℝ}
    (hN : 2 ≤ N) (hW : 1 ≤ W) (hW2_le : ((W * W : ℕ) : ℝ) ≤ (N : ℝ) ^ (3 / 50 : ℝ))
    (F : ℕ → ℝ)
    (hTypeI : ∀ (q N₁ N₂ : ℕ), 1 ≤ q → q.Coprime N → (q : ℝ) ≤ (N : ℝ) ^ (3 / 50 : ℝ) →
      N₁ ≤ N₂ → q * N₂ < N →
      |∑ c ∈ Finset.Ioc N₁ N₂,
        if c.Coprime N ∧ ChowlaCore.isRough z c then F (N - q * c) else 0| ≤
        ((N₂ - N₁ : ℕ) : ℝ) / (Real.log (N : ℝ)) ^ A_t + (N : ℝ) ^ (85 / 100 : ℝ)) :
    let L : ℝ := Real.log (N : ℝ)
    |∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime N ∧ ChowlaCore.isRough z d),
      ∑ r ∈ (Finset.Icc 1 W).filter (fun r => r.Coprime N ∧ ChowlaCore.isRough z r),
        (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt r *
          ∑ c ∈ (Finset.Ioc (W / (d * r)) ((N - 1) / (d * r))).filter
            (fun c => c.Coprime N ∧ ChowlaCore.isRough z c), F (N - (d * r) * c)| ≤
      Real.log (W : ℝ) *
        ((N : ℝ) * (1 + Real.log (W : ℝ)) ^ 2 / L ^ A_t + (W : ℝ) ^ 2 * (N : ℝ) ^ (85 / 100 : ℝ)) := by
  intro L
  have hLpos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogW_nn : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (by exact_mod_cast hW)
  set Dset := (Finset.Icc 1 W).filter (fun d => d.Coprime N ∧ ChowlaCore.isRough z d)
  have hper_dr : ∀ d ∈ Dset, ∀ r ∈ Dset,
      |(ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt r *
        ∑ c ∈ (Finset.Ioc (W / (d * r)) ((N - 1) / (d * r))).filter
          (fun c => c.Coprime N ∧ ChowlaCore.isRough z c), F (N - (d * r) * c)| ≤
      Real.log (W : ℝ) * (((N : ℝ) / ((d : ℝ) * (r : ℝ))) / L ^ A_t + (N : ℝ) ^ (85 / 100 : ℝ)) := by
    intro d hd r hr
    rcases Finset.mem_filter.mp hd with ⟨hdI, hdcop, _⟩
    rcases Finset.mem_Icc.mp hdI with ⟨hd1, hdW⟩
    rcases Finset.mem_filter.mp hr with ⟨hrI, hrcop, _⟩
    rcases Finset.mem_Icc.mp hrI with ⟨hr1, hrW⟩
    have hmoeb : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    have hvm : |ArithmeticFunction.vonMangoldt r| ≤ Real.log (W : ℝ) := by
      rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (Nat.cast_pos.mpr hr1) (by exact_mod_cast hrW))
    have hcoeff : |(ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt r| ≤ Real.log (W : ℝ) := by
      rw [abs_mul]
      calc _ ≤ 1 * Real.log (W : ℝ) := mul_le_mul hmoeb hvm (abs_nonneg _) zero_le_one
        _ = Real.log (W : ℝ) := one_mul _
    rw [abs_mul]
    set q := d * r
    have hq1 : 1 ≤ q := Nat.mul_pos hd1 hr1
    have hq_le : (q : ℝ) ≤ (N : ℝ) ^ (3 / 50 : ℝ) := by
      have : q ≤ W * W := Nat.mul_le_mul hdW hrW
      exact (Nat.cast_le.mpr this).trans hW2_le
    have hinner :
        |∑ c ∈ (Finset.Ioc (W / q) ((N - 1) / q)).filter (fun c => c.Coprime N ∧ ChowlaCore.isRough z c),
          F (N - q * c)| ≤
        ((N : ℝ) / ((d : ℝ) * (r : ℝ))) / L ^ A_t + (N : ℝ) ^ (85 / 100 : ℝ) := by
      by_cases hle : W / q ≤ (N - 1) / q
      · rw [Finset.sum_filter]
        have hqN2 : q * ((N - 1) / q) < N := by
          have := Nat.mul_div_le (N - 1) q; omega
        have hti := hTypeI q (W / q) ((N - 1) / q) hq1 (hdcop.mul_left hrcop) hq_le hle hqN2
        refine hti.trans ?_
        have hlen : (((N - 1) / q - W / q : ℕ) : ℝ) ≤ (N : ℝ) / ((d : ℝ) * (r : ℝ)) := by
          have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
          have hcast : ((d : ℝ) * (r : ℝ)) = (q : ℝ) := by dsimp [q]; push_cast; ring
          rw [hcast, le_div_iff₀ hqpos]
          have h1 : ((N - 1) / q - W / q) * q ≤ ((N - 1) / q) * q := Nat.mul_le_mul_right q (Nat.sub_le _ _)
          have h2 : ((N - 1) / q) * q ≤ N - 1 := by rw [mul_comm]; exact Nat.mul_div_le (N - 1) q
          exact_mod_cast h1.trans (h2.trans (Nat.sub_le N 1))
        have hdiv := div_le_div_of_nonneg_right hlen (Real.rpow_pos_of_pos hLpos A_t).le
        linarith
      · have hempty : Finset.Ioc (W / q) ((N - 1) / q) = ∅ := by
          ext c; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
        rw [hempty, Finset.filter_empty, Finset.sum_empty, abs_zero]
        positivity
    exact mul_le_mul hcoeff hinner (abs_nonneg _) hlogW_nn
  have hharm : ∑ d ∈ Finset.Icc 1 W, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (W : ℝ) :=
    ChowlaCore.harmonic_sum_le W hW
  calc |∑ d ∈ Dset, ∑ r ∈ Dset,
        (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt r *
          ∑ c ∈ (Finset.Ioc (W / (d * r)) ((N - 1) / (d * r))).filter
            (fun c => c.Coprime N ∧ ChowlaCore.isRough z c), F (N - (d * r) * c)|
      ≤ ∑ d ∈ Dset, |∑ r ∈ Dset,
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt r *
            ∑ c ∈ (Finset.Ioc (W / (d * r)) ((N - 1) / (d * r))).filter
              (fun c => c.Coprime N ∧ ChowlaCore.isRough z c), F (N - (d * r) * c)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Dset, ∑ r ∈ Dset,
          |(ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt r *
            ∑ c ∈ (Finset.Ioc (W / (d * r)) ((N - 1) / (d * r))).filter
              (fun c => c.Coprime N ∧ ChowlaCore.isRough z c), F (N - (d * r) * c)| :=
        Finset.sum_le_sum fun d _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Dset, ∑ r ∈ Dset,
          Real.log (W : ℝ) * (((N : ℝ) / ((d : ℝ) * (r : ℝ))) / L ^ A_t + (N : ℝ) ^ (85 / 100 : ℝ)) :=
        Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun r hr => hper_dr d hd r hr
    _ ≤ ∑ d ∈ Finset.Icc 1 W, ∑ r ∈ Finset.Icc 1 W,
          Real.log (W : ℝ) * (((N : ℝ) / ((d : ℝ) * (r : ℝ))) / L ^ A_t + (N : ℝ) ^ (85 / 100 : ℝ)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity) |>.trans ?_
        refine Finset.sum_le_sum fun d _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    _ = Real.log (W : ℝ) *
          (((N : ℝ) / L ^ A_t) * (∑ d ∈ Finset.Icc 1 W, (1 : ℝ) / (d : ℝ)) *
            (∑ r ∈ Finset.Icc 1 W, (1 : ℝ) / (r : ℝ)) +
            (W : ℝ) ^ 2 * (N : ℝ) ^ (85 / 100 : ℝ)) := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
          show W + 1 - 1 = W by omega, nsmul_eq_mul]
        congr 1
        have hprod : ∑ d ∈ Finset.Icc 1 W, ∑ r ∈ Finset.Icc 1 W, ((N : ℝ) / ((d : ℝ) * (r : ℝ))) / L ^ A_t =
            ((N : ℝ) / L ^ A_t) * (∑ d ∈ Finset.Icc 1 W, (1 : ℝ) / (d : ℝ)) *
              (∑ r ∈ Finset.Icc 1 W, (1 : ℝ) / (r : ℝ)) := by
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [hprod]; ring
    _ ≤ Real.log (W : ℝ) *
          (((N : ℝ) / L ^ A_t) * (1 + Real.log (W : ℝ)) ^ 2 + (W : ℝ) ^ 2 * (N : ℝ) ^ (85 / 100 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hlogW_nn
        have hsq : (∑ d ∈ Finset.Icc 1 W, (1 : ℝ) / (d : ℝ)) *
            (∑ r ∈ Finset.Icc 1 W, (1 : ℝ) / (r : ℝ)) ≤ (1 + Real.log (W : ℝ)) ^ 2 := by
          rw [sq]
          exact mul_le_mul hharm hharm (Finset.sum_nonneg fun _ _ => by positivity) (by linarith)
        have h1 : ((N : ℝ) / L ^ A_t) * ((∑ d ∈ Finset.Icc 1 W, (1 : ℝ) / (d : ℝ)) *
            (∑ r ∈ Finset.Icc 1 W, (1 : ℝ) / (r : ℝ))) ≤
            ((N : ℝ) / L ^ A_t) * (1 + Real.log (W : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        linarith
    _ = Real.log (W : ℝ) *
          ((N : ℝ) * (1 + Real.log (W : ℝ)) ^ 2 / L ^ A_t + (W : ℝ) ^ 2 * (N : ℝ) ^ (85 / 100 : ℝ)) := by
        ring

set_option maxHeartbeats 1200000 in
/-- Type I bound for the Type II bottom remainder (`m ∈ Ioc W (uT b)` with `uT b < 2 * W`). -/
lemma typeII_bottom_vaughan_bound {N W z K : ℕ} {A_t : ℝ}
    (hN : 2 ≤ N) (hW : 1 ≤ W) (hW_le_N : 2 * W ≤ N)
    (h2W2_le : ((2 * W * W : ℕ) : ℝ) ≤ (N : ℝ) ^ (3 / 50 : ℝ))
    (pt uT : ℕ → ℕ) (hpt_mono : ∀ b < K, pt b ≤ pt (b + 1))
    (huT_lt : ∀ b < K, uT b < 2 * W)
    (hm_safe : ∀ b < K, ∀ m ∈ Finset.Ioc W (uT b), m * min (pt (b + 1)) (N - 1) < N)
    (F : ℕ → ℝ)
    (hTypeI : ∀ (q N₁ N₂ : ℕ), 1 ≤ q → q.Coprime N → (q : ℝ) ≤ (N : ℝ) ^ (3 / 50 : ℝ) →
      N₁ ≤ N₂ → q * N₂ < N →
      |∑ c ∈ Finset.Ioc N₁ N₂,
        if c.Coprime N ∧ ChowlaCore.isRough z c then F (N - q * c) else 0| ≤
        ((N₂ - N₁ : ℕ) : ℝ) / (Real.log (N : ℝ)) ^ A_t + (N : ℝ) ^ (85 / 100 : ℝ)) :
    let L : ℝ := Real.log (N : ℝ)
    let α₀ : ℕ → ℝ := fun m =>
      if m.Coprime N ∧ ChowlaCore.isRough z m then (ArithmeticFunction.moebius m : ℝ) else 0
    let β₀ : ℕ → ℝ := fun u =>
      if u.Coprime N ∧ ChowlaCore.isRough z u then
        ∑ r ∈ u.divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r
      else 0
    |∑ b ∈ Finset.range K, ∑ m ∈ Finset.Ioc W (uT b),
      ∑ u ∈ (Finset.Ioc (pt b) (pt (b + 1))).filter (fun u => u < N),
        α₀ m * β₀ u * F (N - m * u)| ≤
      2 * L * ((N : ℝ) * (1 + L) / L ^ A_t + (2 * W : ℝ) * (K : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ)) +
      L * ((N : ℝ) * (1 + L) ^ 2 / L ^ A_t + (2 * W : ℝ) * (W : ℝ) * (K : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ)) := by
  intro L α₀ β₀
  have hLpos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogW_le_L : Real.log (W : ℝ) ≤ L :=
    Real.log_le_log (Nat.cast_pos.mpr hW) (by exact_mod_cast (by omega : W ≤ N))
  have hlog2W_le_L : Real.log ((2 * W : ℕ) : ℝ) ≤ L :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hW_le_N)
  -- Express filtered Ioc as Ioc (lo b) (hi b) forming a monotone chain
  let lo : ℕ → ℕ := fun b => min (pt b) (N - 1)
  let hi : ℕ → ℕ := fun b => min (pt (b + 1)) (N - 1)
  have hlo_le_hi : ∀ b < K, lo b ≤ hi b := fun b hb => min_le_min_right (N - 1) (hpt_mono b hb)
  have hchain : ∀ b, b + 1 < K → lo (b + 1) = hi b := fun _ _ => rfl
  have hIoc_eq : ∀ b, (Finset.Ioc (pt b) (pt (b + 1))).filter (fun u => u < N) = Finset.Ioc (lo b) (hi b) := by
    intro b; ext u; simp only [Finset.mem_filter, Finset.mem_Ioc, lo, hi, lt_min_iff, le_min_iff]; omega
  -- Rewrite β₀ u = 1_{u ⊥ N ∧ rough_z u} * (log u - ∑_{r ∣ u, r ≤ W} Λ(r))
  have hbeta_split : ∀ u : ℕ, 1 ≤ u →
      β₀ u =
      (if u.Coprime N ∧ ChowlaCore.isRough z u then Real.log (u : ℝ) else 0) -
      (if u.Coprime N ∧ ChowlaCore.isRough z u then
        ∑ r ∈ u.divisors.filter (fun r => r ≤ W), ArithmeticFunction.vonMangoldt r else 0) := by
    intro u hu
    dsimp only [β₀]
    split_ifs with hcond
    · have h1 := (ArithmeticFunction.vonMangoldt_sum (n := u)).symm
      rw [h1, ← Finset.sum_filter_add_sum_filter_not u.divisors (fun r => r ≤ W)]
      have hcongr : ∑ r ∈ u.divisors.filter (fun r => ¬ r ≤ W), ArithmeticFunction.vonMangoldt r =
          ∑ r ∈ u.divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r :=
        Finset.sum_congr (by ext r; simp only [Finset.mem_filter, not_le]) fun _ _ => rfl
      linarith
    · ring
  -- Swap sum over b and m: b ∈ range K, m ∈ Ioc W (uT b) <-> m ∈ Ioc W (2 * W), b ∈ B_m
  let Bm : ℕ → Finset ℕ := fun m => (Finset.range K).filter (fun b => m ≤ uT b)
  have hswap_bm : ∀ G : ℕ → ℕ → ℝ,
      (∑ b ∈ Finset.range K, ∑ m ∈ Finset.Ioc W (uT b), G b m) =
      ∑ m ∈ Finset.Ioc W (2 * W), ∑ b ∈ Bm m, G b m := by
    intro G
    have h1 : ∀ b ∈ Finset.range K,
        ∑ m ∈ Finset.Ioc W (uT b), G b m =
        ∑ m ∈ Finset.Ioc W (2 * W), if m ≤ uT b then G b m else 0 := by
      intro b hb
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext m
      have hlt := huT_lt b (Finset.mem_range.mp hb)
      simp only [Finset.mem_filter, Finset.mem_Ioc]; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_filter]
  -- Split total sum into log-part (S_log) minus small-r-part (S_rem)
  let S_log : ℝ := ∑ m ∈ Finset.Ioc W (2 * W), α₀ m * ∑ b ∈ Bm m,
    ∑ u ∈ Finset.Ioc (lo b) (hi b),
      Real.log (u : ℝ) * (if u.Coprime N ∧ ChowlaCore.isRough z u then F (N - m * u) else 0)
  let S_rem : ℝ := ∑ m ∈ Finset.Ioc W (2 * W), α₀ m * ∑ b ∈ Bm m,
    ∑ u ∈ Finset.Ioc (lo b) (hi b),
      (if u.Coprime N ∧ ChowlaCore.isRough z u then
        (∑ r ∈ u.divisors.filter (fun r => r ≤ W), ArithmeticFunction.vonMangoldt r) * F (N - m * u)
       else 0)
  have htot_eq :
      (∑ b ∈ Finset.range K, ∑ m ∈ Finset.Ioc W (uT b),
        ∑ u ∈ (Finset.Ioc (pt b) (pt (b + 1))).filter (fun u => u < N),
          α₀ m * β₀ u * F (N - m * u)) = S_log - S_rem := by
    rw [hswap_bm]
    dsimp only [S_log, S_rem]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hIoc_eq b, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu1 : 1 ≤ u := by have := (Finset.mem_Ioc.mp hu).1; omega
    rw [hbeta_split u hu1]
    split_ifs <;> ring
  rw [htot_eq]
  -- Part A: Bound |S_log|
  have hSlog_bd :
      |S_log| ≤ 2 * L * ((N : ℝ) * (1 + L) / L ^ A_t + (2 * W : ℝ) * (K : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ)) := by
    have hper_m : ∀ m ∈ Finset.Ioc W (2 * W),
        |α₀ m * ∑ b ∈ Bm m, ∑ u ∈ Finset.Ioc (lo b) (hi b),
          Real.log (u : ℝ) * (if u.Coprime N ∧ ChowlaCore.isRough z u then F (N - m * u) else 0)| ≤
        2 * L * (((N : ℝ) / (m : ℝ)) / L ^ A_t + (K : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ)) := by
      intro m hm
      rcases Finset.mem_Ioc.mp hm with ⟨hWm, hm2W⟩
      have hm1 : 1 ≤ m := by omega
      dsimp only [α₀]
      split_ifs with hmcond
      · have hmoeb : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
        rw [abs_mul]
        have hm_le : (m : ℝ) ≤ (N : ℝ) ^ (3 / 50 : ℝ) := by
          have : m ≤ 2 * W * W := by nlinarith
          exact (Nat.cast_le.mpr this).trans h2W2_le
        have hper_b : ∀ b ∈ Bm m,
            |∑ u ∈ Finset.Ioc (lo b) (hi b),
              Real.log (u : ℝ) * (if u.Coprime N ∧ ChowlaCore.isRough z u then F (N - m * u) else 0)| ≤
            2 * L * (((hi b - lo b : ℕ) : ℝ) / L ^ A_t + (N : ℝ) ^ (85 / 100 : ℝ)) := by
          intro b hb
          have hbK : b < K := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
          have hmuT : m ≤ uT b := (Finset.mem_filter.mp hb).2
          have hhi_le_N : hi b ≤ N := (min_le_right _ _).trans (Nat.sub_le N 1)
          refine abel_log_bound (by positivity) hhi_le_N hN _ ?_
          intro k hk
          rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
          have hmk_lt : m * k < N :=
            lt_of_le_of_lt (Nat.mul_le_mul_left m hk2) (hm_safe b hbK m (Finset.mem_Ioc.mpr ⟨hWm, hmuT⟩))
          have hti := hTypeI m (lo b) k hm1 hmcond.1 hm_le hk1 hmk_lt
          refine hti.trans ?_
          have hlen : ((k - lo b : ℕ) : ℝ) ≤ ((hi b - lo b : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le_sub_right hk2 (lo b)
          have hdiv := div_le_div_of_nonneg_right hlen (Real.rpow_pos_of_pos hLpos A_t).le
          linarith
        have hsum_len : ∑ b ∈ Bm m, ((hi b - lo b : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
          have hmax : ∀ b ∈ Bm m, hi b ≤ (N - 1) / m := by
            intro b hb
            have hbK : b < K := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
            have hmuT : m ≤ uT b := (Finset.mem_filter.mp hb).2
            have hlt := hm_safe b hbK m (Finset.mem_Ioc.mpr ⟨hWm, hmuT⟩)
            exact (Nat.le_div_iff_mul_le hm1).mpr (by rw [mul_comm]; exact Nat.le_sub_one_of_lt hlt)
          have h1 := sum_chain_diff_le lo hi id hlo_le_hi hchain monotone_id (Bm m) (Finset.filter_subset _ _) hmax
          refine h1.trans ?_
          rw [le_div_iff₀ (Nat.cast_pos.mpr hm1)]
          have h2 : ((N - 1) / m) * m ≤ N - 1 := by rw [mul_comm]; exact Nat.mul_div_le (N - 1) m
          exact_mod_cast h2.trans (Nat.sub_le N 1)
        have hBm_card : ((Bm m).card : ℝ) ≤ (K : ℝ) := by
          have : (Bm m).card ≤ K := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range K)
          exact_mod_cast this
        have hsum_b :
            |∑ b ∈ Bm m, ∑ u ∈ Finset.Ioc (lo b) (hi b),
              Real.log (u : ℝ) * (if u.Coprime N ∧ ChowlaCore.isRough z u then F (N - m * u) else 0)| ≤
            2 * L * (((N : ℝ) / (m : ℝ)) / L ^ A_t + (K : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ)) := by
          calc _ ≤ ∑ b ∈ Bm m, |∑ u ∈ Finset.Ioc (lo b) (hi b),
                    Real.log (u : ℝ) * (if u.Coprime N ∧ ChowlaCore.isRough z u then F (N - m * u) else 0)| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ b ∈ Bm m, 2 * L * (((hi b - lo b : ℕ) : ℝ) / L ^ A_t + (N : ℝ) ^ (85 / 100 : ℝ)) :=
                  Finset.sum_le_sum hper_b
            _ = 2 * L * ((∑ b ∈ Bm m, ((hi b - lo b : ℕ) : ℝ)) / L ^ A_t +
                  ((Bm m).card : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ)) := by
                  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
            _ ≤ 2 * L * (((N : ℝ) / (m : ℝ)) / L ^ A_t + (K : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ)) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  exact add_le_add (div_le_div_of_nonneg_right hsum_len (Real.rpow_pos_of_pos hLpos A_t).le)
                    (mul_le_mul_of_nonneg_right hBm_card (by positivity))
        calc |(ArithmeticFunction.moebius m : ℝ)| * _
            ≤ 1 * (2 * L * (((N : ℝ) / (m : ℝ)) / L ^ A_t + (K : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ))) :=
              mul_le_mul hmoeb hsum_b (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      · simp only [zero_mul, abs_zero]; positivity
    have hharm2W : ∑ m ∈ Finset.Ioc W (2 * W), (1 : ℝ) / (m : ℝ) ≤ 1 + L := by
      have hsub : Finset.Ioc W (2 * W) ⊆ Finset.Icc 1 (2 * W) := fun m hm =>
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hm).1; omega, (Finset.mem_Ioc.mp hm).2⟩
      calc _ ≤ ∑ m ∈ Finset.Icc 1 (2 * W), (1 : ℝ) / (m : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ 1 + Real.log ((2 * W : ℕ) : ℝ) := ChowlaCore.harmonic_sum_le (2 * W) (by omega)
        _ ≤ 1 + L := by linarith
    calc |S_log| ≤ ∑ m ∈ Finset.Ioc W (2 * W),
            |α₀ m * ∑ b ∈ Bm m, ∑ u ∈ Finset.Ioc (lo b) (hi b),
              Real.log (u : ℝ) * (if u.Coprime N ∧ ChowlaCore.isRough z u then F (N - m * u) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Ioc W (2 * W),
            2 * L * (((N : ℝ) / (m : ℝ)) / L ^ A_t + (K : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ)) :=
          Finset.sum_le_sum hper_m
      _ = 2 * L * (((N : ℝ) / L ^ A_t) * (∑ m ∈ Finset.Ioc W (2 * W), (1 : ℝ) / (m : ℝ)) +
            ((Finset.Ioc W (2 * W)).card : ℝ) * (K : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
          congr 1; congr 1
          · refine Finset.sum_congr rfl fun m _ => by ring
          · ring
      _ ≤ 2 * L * (((N : ℝ) / L ^ A_t) * (1 + L) + (2 * W : ℝ) * (K : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hcard : ((Finset.Ioc W (2 * W)).card : ℝ) ≤ (2 * W : ℝ) := by
            rw [Nat.card_Ioc]; exact_mod_cast (by omega : 2 * W - W ≤ 2 * W)
          exact add_le_add (mul_le_mul_of_nonneg_left hharm2W (by positivity))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg K)) (by positivity))
      _ = 2 * L * ((N : ℝ) * (1 + L) / L ^ A_t + (2 * W : ℝ) * (K : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ)) := by ring
  -- Part B: Bound |S_rem| by factoring u = r * c with r ≤ W
  have hSrem_bd :
      |S_rem| ≤ L * ((N : ℝ) * (1 + L) ^ 2 / L ^ A_t + (2 * W : ℝ) * (W : ℝ) * (K : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ)) := by
    set Rset := (Finset.Icc 1 W).filter (fun r => r.Coprime N ∧ ChowlaCore.isRough z r)
    -- Re-index inner u-sum on Ioc (lo b) (hi b) as ∑ r ∈ Rset, Λ(r) * ∑ c ∈ Ioc (lo b / r) (hi b / r), ...
    have hreindex : ∀ m b,
        (∑ u ∈ Finset.Ioc (lo b) (hi b),
          if u.Coprime N ∧ ChowlaCore.isRough z u then
            (∑ r ∈ u.divisors.filter (fun r => r ≤ W), ArithmeticFunction.vonMangoldt r) * F (N - m * u)
          else 0) =
        ∑ r ∈ Rset, ArithmeticFunction.vonMangoldt r *
          ∑ c ∈ Finset.Ioc (lo b / r) (hi b / r),
            if c.Coprime N ∧ ChowlaCore.isRough z c then F (N - (m * r) * c) else 0 := by
      intro m b
      rw [← Finset.sum_filter]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      have hR : (∑ r ∈ Rset, ∑ c ∈ Finset.Ioc (lo b / r) (hi b / r),
          ArithmeticFunction.vonMangoldt r *
            (if c.Coprime N ∧ ChowlaCore.isRough z c then F (N - (m * r) * c) else 0)) =
          ∑ r ∈ Rset, ∑ c ∈ (Finset.Ioc (lo b / r) (hi b / r)).filter (fun c => c.Coprime N ∧ ChowlaCore.isRough z c),
            ArithmeticFunction.vonMangoldt r * F (N - (m * r) * c) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
      rw [hR, Finset.sum_sigma' ((Finset.Ioc (lo b) (hi b)).filter (fun u => u.Coprime N ∧ ChowlaCore.isRough z u))
          (fun u => u.divisors.filter (fun r => r ≤ W))
          (fun u r => ArithmeticFunction.vonMangoldt r * F (N - m * u)),
        Finset.sum_sigma' Rset
          (fun r => (Finset.Ioc (lo b / r) (hi b / r)).filter (fun c => c.Coprime N ∧ ChowlaCore.isRough z c))
          (fun r c => ArithmeticFunction.vonMangoldt r * F (N - (m * r) * c))]
      refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 / x.2⟩) ?_ ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_sigma.mp hx with ⟨hxu, hxr⟩
        rcases Finset.mem_filter.mp hxu with ⟨huI, hucop, hurough⟩
        rcases Finset.mem_Ioc.mp huI with ⟨hlo, hhi⟩
        rcases Finset.mem_filter.mp hxr with ⟨hr_div, hrW⟩
        have hr_dvd : x.2 ∣ x.1 := (Nat.mem_divisors.mp hr_div).1
        have hu_pos : 0 < x.1 := by omega
        have hr_pos : 0 < x.2 := Nat.pos_of_dvd_of_pos hr_dvd hu_pos
        have hc_pos : 0 < x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd hu_pos hr_dvd) hr_pos
        have hmul : x.2 * (x.1 / x.2) = x.1 := Nat.mul_div_cancel' hr_dvd
        have hcop_rc := Nat.coprime_mul_iff_left.mp (hmul.symm ▸ hucop)
        have hrough_rc := (isRough_mul_iff hr_pos hc_pos).mp (hmul.symm ▸ hurough)
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr_pos, hrW⟩, hcop_rc.1, hrough_rc.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hcop_rc.2, hrough_rc.2⟩⟩
        · exact (Nat.div_lt_iff_lt_mul hr_pos).mpr (by rw [mul_comm, hmul]; exact hlo)
        · exact (Nat.le_div_iff_mul_le hr_pos).mpr (by rw [mul_comm, hmul]; exact hhi)
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 : x₁.2 ∣ x₁.1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).1).1
        have h2 : x₂.2 ∣ x₂.1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2).1).1
        rcases x₁ with ⟨a₁, b₁⟩
        rcases x₂ with ⟨a₂, b₂⟩
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        rcases heq with ⟨rfl, hc⟩
        have h1eq := Nat.mul_div_cancel' h1
        have h2eq := Nat.mul_div_cancel' h2
        dsimp only at h1eq h2eq hc
        have hu : a₁ = a₂ := h1eq.symm.trans (hc ▸ h2eq)
        subst hu; rfl
      · intro y hy
        rcases Finset.mem_sigma.mp hy with ⟨hyr, hyc⟩
        rcases Finset.mem_filter.mp hyr with ⟨hrI, hrcop, hrrough⟩
        rcases Finset.mem_Icc.mp hrI with ⟨hr1, hrW⟩
        rcases Finset.mem_filter.mp hyc with ⟨hcI, hccop, hcrough⟩
        rcases Finset.mem_Ioc.mp hcI with ⟨hclo, hchi⟩
        have hc_pos : 0 < y.2 := Nat.zero_lt_of_lt hclo
        have hlo_lt : lo b < y.1 * y.2 := by
          have := (Nat.div_lt_iff_lt_mul hr1).mp hclo; rw [mul_comm] at this; exact this
        have hle_hi : y.1 * y.2 ≤ hi b := by
          have := (Nat.le_div_iff_mul_le hr1).mp hchi; rw [mul_comm] at this; exact this
        have hcop : (y.1 * y.2).Coprime N := hrcop.mul_left hccop
        have hrough : ChowlaCore.isRough z (y.1 * y.2) := (isRough_mul_iff hr1 hc_pos).mpr ⟨hrrough, hcrough⟩
        refine ⟨⟨y.1 * y.2, y.1⟩, Finset.mem_sigma.mpr ⟨
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo_lt, hle_hi⟩, hcop, hrough⟩,
          Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right y.1 y.2, (Nat.mul_pos hr1 hc_pos).ne'⟩, hrW⟩⟩, ?_⟩
        simp [Nat.mul_div_cancel_left y.2 hr1]
      · intro x hx
        have hr_dvd : x.2 ∣ x.1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).1).1
        dsimp only
        rw [mul_assoc, Nat.mul_div_cancel' hr_dvd]
    have hper_m : ∀ m ∈ Finset.Ioc W (2 * W),
        |α₀ m * ∑ b ∈ Bm m, ∑ u ∈ Finset.Ioc (lo b) (hi b),
          (if u.Coprime N ∧ ChowlaCore.isRough z u then
            (∑ r ∈ u.divisors.filter (fun r => r ≤ W), ArithmeticFunction.vonMangoldt r) * F (N - m * u)
           else 0)| ≤
        L * (((N : ℝ) / (m : ℝ)) * (1 + L) / L ^ A_t + (W : ℝ) * (K : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ)) := by
      intro m hm
      rcases Finset.mem_Ioc.mp hm with ⟨hWm, hm2W⟩
      have hm1 : 1 ≤ m := by omega
      dsimp only [α₀]
      split_ifs with hmcond
      · have hmoeb : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
        rw [abs_mul]
        have hsum_eq :
            (∑ b ∈ Bm m, ∑ u ∈ Finset.Ioc (lo b) (hi b),
              if u.Coprime N ∧ ChowlaCore.isRough z u then
                (∑ r ∈ u.divisors.filter (fun r => r ≤ W), ArithmeticFunction.vonMangoldt r) * F (N - m * u)
              else 0) =
            ∑ r ∈ Rset, ArithmeticFunction.vonMangoldt r *
              ∑ b ∈ Bm m, ∑ c ∈ Finset.Ioc (lo b / r) (hi b / r),
                if c.Coprime N ∧ ChowlaCore.isRough z c then F (N - (m * r) * c) else 0 := by
          simp_rw [hreindex m]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
        rw [hsum_eq]
        have hper_r : ∀ r ∈ Rset,
            |ArithmeticFunction.vonMangoldt r *
              ∑ b ∈ Bm m, ∑ c ∈ Finset.Ioc (lo b / r) (hi b / r),
                if c.Coprime N ∧ ChowlaCore.isRough z c then F (N - (m * r) * c) else 0| ≤
            L * (((N : ℝ) / ((m : ℝ) * (r : ℝ))) / L ^ A_t + (K : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ)) := by
          intro r hr
          rcases Finset.mem_filter.mp hr with ⟨hrI, hrcop, _⟩
          rcases Finset.mem_Icc.mp hrI with ⟨hr1, hrW⟩
          have hvm : |ArithmeticFunction.vonMangoldt r| ≤ L := by
            rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact ArithmeticFunction.vonMangoldt_le_log.trans
              ((Real.log_le_log (Nat.cast_pos.mpr hr1) (by exact_mod_cast hrW)).trans hlogW_le_L)
          rw [abs_mul]
          have hmr_le : ((m * r : ℕ) : ℝ) ≤ (N : ℝ) ^ (3 / 50 : ℝ) := by
            have : m * r ≤ 2 * W * W := Nat.mul_le_mul hm2W hrW
            exact (Nat.cast_le.mpr this).trans h2W2_le
          have hper_b : ∀ b ∈ Bm m,
              |∑ c ∈ Finset.Ioc (lo b / r) (hi b / r),
                if c.Coprime N ∧ ChowlaCore.isRough z c then F (N - (m * r) * c) else 0| ≤
              ((hi b / r - lo b / r : ℕ) : ℝ) / L ^ A_t + (N : ℝ) ^ (85 / 100 : ℝ) := by
            intro b hb
            have hbK : b < K := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
            have hmuT : m ≤ uT b := (Finset.mem_filter.mp hb).2
            have hle_div : lo b / r ≤ hi b / r := Nat.div_le_div_right (hlo_le_hi b hbK)
            have hmr_hi : (m * r) * (hi b / r) < N := by
              have h1 : (m * r) * (hi b / r) = m * (r * (hi b / r)) := by ring
              have h2 : r * (hi b / r) ≤ hi b := Nat.mul_div_le (hi b) r
              have h3 : m * hi b < N := hm_safe b hbK m (Finset.mem_Ioc.mpr ⟨hWm, hmuT⟩)
              exact lt_of_le_of_lt (by rw [h1]; exact Nat.mul_le_mul_left m h2) h3
            exact hTypeI (m * r) (lo b / r) (hi b / r) (Nat.mul_pos hm1 hr1)
              (hmcond.1.mul_left hrcop) hmr_le hle_div hmr_hi
          have hsum_len : ∑ b ∈ Bm m, ((hi b / r - lo b / r : ℕ) : ℝ) ≤ (N : ℝ) / ((m : ℝ) * (r : ℝ)) := by
            have hmax : ∀ b ∈ Bm m, hi b ≤ (N - 1) / m := by
              intro b hb
              have hbK : b < K := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
              have hmuT : m ≤ uT b := (Finset.mem_filter.mp hb).2
              have hlt := hm_safe b hbK m (Finset.mem_Ioc.mpr ⟨hWm, hmuT⟩)
              exact (Nat.le_div_iff_mul_le hm1).mpr (by rw [mul_comm]; exact Nat.le_sub_one_of_lt hlt)
            have h1 := sum_chain_diff_le lo hi (fun x => x / r) hlo_le_hi hchain
              (fun _ _ h => Nat.div_le_div_right h) (Bm m) (Finset.filter_subset _ _) hmax
            refine h1.trans ?_
            rw [Nat.div_div_eq_div_mul, le_div_iff₀ (by positivity)]
            have h2 : ((N - 1) / (m * r)) * (m * r) ≤ N - 1 := by rw [mul_comm]; exact Nat.mul_div_le (N - 1) (m * r)
            have h3 : (((N - 1) / (m * r) : ℕ) : ℝ) * ((m : ℝ) * (r : ℝ)) =
                ((((N - 1) / (m * r)) * (m * r) : ℕ) : ℝ) := by
              push_cast; ring
            rw [h3]
            exact_mod_cast h2.trans (Nat.sub_le N 1)
          have hBm_card : ((Bm m).card : ℝ) ≤ (K : ℝ) := by
            have : (Bm m).card ≤ K := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range K)
            exact_mod_cast this
          have hsum_b :
              |∑ b ∈ Bm m, ∑ c ∈ Finset.Ioc (lo b / r) (hi b / r),
                if c.Coprime N ∧ ChowlaCore.isRough z c then F (N - (m * r) * c) else 0| ≤
              ((N : ℝ) / ((m : ℝ) * (r : ℝ))) / L ^ A_t + (K : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ) := by
            calc _ ≤ ∑ b ∈ Bm m, |∑ c ∈ Finset.Ioc (lo b / r) (hi b / r),
                      if c.Coprime N ∧ ChowlaCore.isRough z c then F (N - (m * r) * c) else 0| :=
                    Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ b ∈ Bm m, (((hi b / r - lo b / r : ℕ) : ℝ) / L ^ A_t + (N : ℝ) ^ (85 / 100 : ℝ)) :=
                    Finset.sum_le_sum hper_b
              _ = (∑ b ∈ Bm m, ((hi b / r - lo b / r : ℕ) : ℝ)) / L ^ A_t +
                    ((Bm m).card : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ) := by
                    rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
              _ ≤ ((N : ℝ) / ((m : ℝ) * (r : ℝ))) / L ^ A_t + (K : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ) := by
                    exact add_le_add (div_le_div_of_nonneg_right hsum_len (Real.rpow_pos_of_pos hLpos A_t).le)
                      (mul_le_mul_of_nonneg_right hBm_card (by positivity))
          exact mul_le_mul hvm hsum_b (abs_nonneg _) hLpos.le
        have hharmW : ∑ r ∈ Finset.Icc 1 W, (1 : ℝ) / (r : ℝ) ≤ 1 + L :=
          (ChowlaCore.harmonic_sum_le W hW).trans (by linarith)
        have hsum_r :
            |∑ r ∈ Rset, ArithmeticFunction.vonMangoldt r *
              ∑ b ∈ Bm m, ∑ c ∈ Finset.Ioc (lo b / r) (hi b / r),
                if c.Coprime N ∧ ChowlaCore.isRough z c then F (N - (m * r) * c) else 0| ≤
            L * (((N : ℝ) / (m : ℝ)) * (1 + L) / L ^ A_t + (W : ℝ) * (K : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ)) := by
          calc _ ≤ ∑ r ∈ Rset, |ArithmeticFunction.vonMangoldt r *
                    ∑ b ∈ Bm m, ∑ c ∈ Finset.Ioc (lo b / r) (hi b / r),
                      if c.Coprime N ∧ ChowlaCore.isRough z c then F (N - (m * r) * c) else 0| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ r ∈ Rset, L * (((N : ℝ) / ((m : ℝ) * (r : ℝ))) / L ^ A_t + (K : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ)) :=
                  Finset.sum_le_sum hper_r
            _ ≤ ∑ r ∈ Finset.Icc 1 W, L * (((N : ℝ) / ((m : ℝ) * (r : ℝ))) / L ^ A_t + (K : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ)) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
            _ = L * ((((N : ℝ) / (m : ℝ)) / L ^ A_t) * (∑ r ∈ Finset.Icc 1 W, (1 : ℝ) / (r : ℝ)) +
                  (W : ℝ) * (K : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ)) := by
                  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
                    show W + 1 - 1 = W by omega, nsmul_eq_mul, Finset.mul_sum]
                  congr 1; congr 1
                  · refine Finset.sum_congr rfl fun r _ => by ring
                  · ring
            _ ≤ L * ((((N : ℝ) / (m : ℝ)) / L ^ A_t) * (1 + L) + (W : ℝ) * (K : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ)) := by
                  refine mul_le_mul_of_nonneg_left ?_ hLpos.le
                  have := mul_le_mul_of_nonneg_left hharmW (show (0 : ℝ) ≤ ((N : ℝ) / (m : ℝ)) / L ^ A_t by positivity)
                  linarith
            _ = L * (((N : ℝ) / (m : ℝ)) * (1 + L) / L ^ A_t + (W : ℝ) * (K : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ)) := by ring
        calc |(ArithmeticFunction.moebius m : ℝ)| * _
            ≤ 1 * _ := mul_le_mul hmoeb hsum_r (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      · simp only [zero_mul, abs_zero]; positivity
    have hharm2W : ∑ m ∈ Finset.Ioc W (2 * W), (1 : ℝ) / (m : ℝ) ≤ 1 + L := by
      have hsub : Finset.Ioc W (2 * W) ⊆ Finset.Icc 1 (2 * W) := fun m hm =>
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hm).1; omega, (Finset.mem_Ioc.mp hm).2⟩
      calc _ ≤ ∑ m ∈ Finset.Icc 1 (2 * W), (1 : ℝ) / (m : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ 1 + Real.log ((2 * W : ℕ) : ℝ) := ChowlaCore.harmonic_sum_le (2 * W) (by omega)
        _ ≤ 1 + L := by linarith
    calc |S_rem| ≤ ∑ m ∈ Finset.Ioc W (2 * W),
            |α₀ m * ∑ b ∈ Bm m, ∑ u ∈ Finset.Ioc (lo b) (hi b),
              (if u.Coprime N ∧ ChowlaCore.isRough z u then
                (∑ r ∈ u.divisors.filter (fun r => r ≤ W), ArithmeticFunction.vonMangoldt r) * F (N - m * u)
               else 0)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Ioc W (2 * W),
            L * (((N : ℝ) / (m : ℝ)) * (1 + L) / L ^ A_t + (W : ℝ) * (K : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ)) :=
          Finset.sum_le_sum hper_m
      _ = L * ((((N : ℝ) * (1 + L)) / L ^ A_t) * (∑ m ∈ Finset.Ioc W (2 * W), (1 : ℝ) / (m : ℝ)) +
            ((Finset.Ioc W (2 * W)).card : ℝ) * (W : ℝ) * (K : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
          congr 1; congr 1
          · refine Finset.sum_congr rfl fun m _ => by ring
          · ring
      _ ≤ L * ((((N : ℝ) * (1 + L)) / L ^ A_t) * (1 + L) +
            (2 * W : ℝ) * (W : ℝ) * (K : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hLpos.le
          have hcard : ((Finset.Ioc W (2 * W)).card : ℝ) ≤ (2 * W : ℝ) := by
            rw [Nat.card_Ioc]; exact_mod_cast (by omega : 2 * W - W ≤ 2 * W)
          exact add_le_add (mul_le_mul_of_nonneg_left hharm2W (by positivity))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg W)) (Nat.cast_nonneg K)) (by positivity))
      _ = L * ((N : ℝ) * (1 + L) ^ 2 / L ^ A_t + (2 * W : ℝ) * (W : ℝ) * (K : ℝ) * (N : ℝ) ^ (85 / 100 : ℝ)) := by
          ring
  exact (abs_sub S_log S_rem).trans (add_le_add hSlog_bd hSrem_bd)

end KcOmegaParityExceptionalIntervalV2.TypeIEngine
