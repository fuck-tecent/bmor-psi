import Mathlib
import Conjectures.Goldbach.GrhGoldbachExceptionDensity

-- SPDX-License-Identifier: Apache-2.0
-- Upstream source: AlpogeWangPrimeBoxGrhSingleMellinMainTerm
-- Goldbach-Proofs main commit e9da2a5078d09b605fcf80715601c00a5892bf06; author kaiserunix.
-- Original source SHA256 b97b9e3a36b3cc4a3b95c627065db02286c1d838d5ef438eb2e5d2b88a6eb4be.
-- Adapted with task-local names.

namespace StepWindowOwnedAlpogeWangSingleMellin

open scoped BigOperators Topology Interval
open Complex Real Set Filter MeasureTheory ArithmeticFunction DirichletCharacter
open GoldbachDensityProgression GoldbachDensity

private noncomputable def phase (t y : ℝ) : ℂ :=
  Complex.exp (((-t * Real.log y : ℝ) : ℂ) * Complex.I)

private theorem norm_phase (t y : ℝ) : ‖phase t y‖ = 1 := by
  unfold phase
  exact Complex.norm_exp_ofReal_mul_I _

private theorem phase_eq_cpow (t : ℝ) {y : ℝ} (hy : 0 < y) :
    phase t y = (y : ℂ) ^ (-(t : ℂ) * Complex.I) := by
  have hne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log hy.le]
  unfold phase
  congr 1
  push_cast
  ring

private noncomputable def mainPhasePrimitive (t x : ℝ) : ℂ :=
  ((x : ℂ) ^ ((1 : ℂ) - (t : ℂ) * Complex.I)) / ((1 : ℂ) - (t : ℂ) * Complex.I)

private theorem mainPhasePrimitive_sub_eq_integral (t : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    mainPhasePrimitive t b - mainPhasePrimitive t a = ∫ y : ℝ in a..b, phase t y := by
  have hr : (-1 : ℝ) < (-(t : ℂ) * Complex.I).re := by simp
  have hcp := integral_cpow (a := a) (b := b) (r := -(t : ℂ) * Complex.I) (Or.inl hr)
  have hcongr :
      (∫ y : ℝ in a..b, phase t y) = ∫ y : ℝ in a..b, (y : ℂ) ^ (-(t : ℂ) * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le hab] at hy
    exact phase_eq_cpow t (ha.trans_le hy.1)
  rw [hcongr, hcp]
  have hexp : -(t : ℂ) * Complex.I + 1 = (1 : ℂ) - (t : ℂ) * Complex.I := by ring
  rw [hexp, sub_div]
  rfl

private theorem unitPerronKernel_sub_mainPhasePrimitive_le {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖unitPerronKernel x ((1 : ℂ) - (t : ℂ) * Complex.I) - mainPhasePrimitive t x‖ ≤ 1 := by
  let s : ℂ := (1 : ℂ) - (t : ℂ) * Complex.I
  have hsre : s.re = 1 := by simp [s]
  have hcp := integral_cpow (a := x) (b := x + 1) (r := s) (Or.inl (by rw [hsre]; norm_num))
  have huk : unitPerronKernel x s = ∫ y : ℝ in x..(x + 1), (y : ℂ) ^ s / s := by
    rw [intervalIntegral.integral_div, hcp]
    unfold unitPerronKernel
    rw [div_div, mul_comm s (s + 1)]
  have hconst : mainPhasePrimitive t x = ∫ _y : ℝ in x..(x + 1), (x : ℂ) ^ s / s := by
    simp [mainPhasePrimitive, s]
  have hint1 : IntervalIntegrable (fun y : ℝ => (y : ℂ) ^ s / s) volume x (x + 1) := by
    have heq : Set.EqOn (fun y : ℝ => (y : ℂ) ^ s / s)
        (fun y : ℝ => Complex.exp ((Real.log y : ℂ) * s) / s) (Set.uIcc x (x + 1)) := by
      intro y hy
      rw [Set.uIcc_of_le (by linarith)] at hy
      have hypos : 0 < y := hx.trans_le hy.1
      dsimp only
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hypos.ne'),
        ← Complex.ofReal_log hypos.le]
    have hcont : ContinuousOn (fun y : ℝ => Complex.exp ((Real.log y : ℂ) * s) / s)
        (Set.uIcc x (x + 1)) := by
      have hlog : ContinuousOn Real.log (Set.uIcc x (x + 1)) :=
        Real.continuousOn_log.mono fun y hy => by
          rw [Set.uIcc_of_le (by linarith)] at hy
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          linarith [hy.1]
      exact (Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn hlog).mul continuousOn_const)).div_const s
    exact (hcont.congr heq).intervalIntegrable
  have hint2 : IntervalIntegrable (fun _y : ℝ => (x : ℂ) ^ s / s) volume x (x + 1) :=
    intervalIntegrable_const
  have hdiff :
      unitPerronKernel x s - mainPhasePrimitive t x =
        ∫ y : ℝ in x..(x + 1), ((y : ℂ) ^ s / s - (x : ℂ) ^ s / s) := by
    rw [huk, hconst, ← intervalIntegral.integral_sub hint1 hint2]
  rw [show unitPerronKernel x ((1 : ℂ) - (t : ℂ) * Complex.I) = unitPerronKernel x s from rfl, hdiff]
  calc
    ‖∫ y : ℝ in x..(x + 1), ((y : ℂ) ^ s / s - (x : ℂ) ^ s / s)‖
        ≤ 1 * |(x + 1) - x| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro y hy
      rw [Set.uIoc_of_le (by linarith)] at hy
      have hsub : (y : ℂ) ^ s / s - (x : ℂ) ^ s / s = ∫ w : ℝ in x..y, phase t w :=
        mainPhasePrimitive_sub_eq_integral t hx hy.1.le
      rw [hsub]
      calc
        ‖∫ w : ℝ in x..y, phase t w‖ ≤ 1 * |y - x| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro w _
          rw [norm_phase]
        _ = y - x := by rw [one_mul, abs_of_pos (sub_pos.mpr hy.1)]
        _ ≤ 1 := by linarith [hy.2]
    _ = 1 := by norm_num

private theorem prime_sum_sub_vonMangoldt_div_log_le (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1)
    {lo hi : ℕ} (hlo : 2 ≤ lo) (hle : lo ≤ hi) :
    ‖(∑ p ∈ (Finset.Icc lo hi).filter Nat.Prime, w p) -
      (∑ n ∈ Finset.Icc lo hi,
        w n * ((vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ))‖ ≤
      Real.sqrt (hi : ℝ) * (Real.log (hi : ℝ) / Real.log 2) := by
  classical
  let g (n : ℕ) : ℂ := w n * ((vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ)
  have hprime_eq :
      ∑ p ∈ (Finset.Icc lo hi).filter Nat.Prime, w p =
        ∑ p ∈ (Finset.Icc lo hi).filter Nat.Prime, g p := by
    apply Finset.sum_congr rfl
    intro p hp
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hlogne : Real.log (p : ℝ) ≠ 0 := by
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.one_lt
      exact (Real.log_pos hp1).ne'
    dsimp only [g]
    rw [vonMangoldt_apply_prime hpr, div_self hlogne, Complex.ofReal_one, mul_one]
  have hsplit :
      (∑ n ∈ (Finset.Icc lo hi).filter Nat.Prime, g n) +
        (∑ n ∈ (Finset.Icc lo hi).filter (fun n => ¬ n.Prime), g n) =
        ∑ n ∈ Finset.Icc lo hi, g n :=
    Finset.sum_filter_add_sum_filter_not (Finset.Icc lo hi) Nat.Prime g
  have hdiff :
      (∑ p ∈ (Finset.Icc lo hi).filter Nat.Prime, w p) - (∑ n ∈ Finset.Icc lo hi, g n) =
        -(∑ n ∈ (Finset.Icc lo hi).filter (fun n => ¬ n.Prime), g n) := by
    rw [hprime_eq, ← hsplit]
    ring
  let B := ((Finset.Icc lo hi).filter (fun n => ¬ n.Prime)).filter IsPrimePow
  have hsupp :
      ∑ n ∈ (Finset.Icc lo hi).filter (fun n => ¬ n.Prime), g n = ∑ n ∈ B, g n := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hnb
    have hnp : ¬ IsPrimePow n := fun hp => hnb (Finset.mem_filter.mpr ⟨hn, hp⟩)
    simp [g, vonMangoldt_eq_zero_iff.mpr hnp]
  let box := Finset.Icc 1 (Nat.sqrt hi) ×ˢ Finset.Icc 1 (Nat.log 2 hi)
  have hmaps : ∀ n ∈ B, (n.minFac, Nat.log n.minFac n) ∈ box := by
    intro n hn
    obtain ⟨hn', hpp⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnIcc, hnotp⟩ := Finset.mem_filter.mp hn'
    obtain ⟨hnlo, hnhi⟩ := Finset.mem_Icc.mp hnIcc
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      simp at hnotp
      exact hnotp hp
    have hmin : (p ^ k).minFac = p := hp.pow_minFac hk.ne'
    have hlogp : Nat.log p (p ^ k) = k := Nat.log_pow hp.one_lt k
    have hp_sq : p * p ≤ hi := calc
      p * p = p ^ 2 := by ring
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
      _ ≤ hi := hnhi
    have hp_le : p ≤ Nat.sqrt hi := Nat.le_sqrt.mpr hp_sq
    have hk_le : k ≤ Nat.log 2 hi := by
      have h2k : 2 ^ k ≤ hi := calc
        2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        _ ≤ hi := hnhi
      exact (Nat.le_log_iff_pow_le (by norm_num : 1 < 2) (by omega : hi ≠ 0)).2 h2k
    rw [hmin, hlogp]
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hp_le⟩,
      Finset.mem_Icc.mpr ⟨by omega, hk_le⟩⟩
  have hinj : Set.InjOn (fun n : ℕ => (n.minFac, Nat.log n.minFac n)) (B : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    have hpp₁ : IsPrimePow n₁ := (Finset.mem_filter.mp hn₁).2
    have hpp₂ : IsPrimePow n₂ := (Finset.mem_filter.mp hn₂).2
    obtain ⟨p₁, k₁, hp₁, hk₁, rfl⟩ := (isPrimePow_nat_iff n₁).mp hpp₁
    obtain ⟨p₂, k₂, hp₂, hk₂, rfl⟩ := (isPrimePow_nat_iff n₂).mp hpp₂
    simp only [hp₁.pow_minFac hk₁.ne', hp₂.pow_minFac hk₂.ne',
      Nat.log_pow hp₁.one_lt, Nat.log_pow hp₂.one_lt, Prod.mk.injEq] at heq
    rw [heq.1, heq.2]
  have hcardB : B.card ≤ Nat.sqrt hi * Nat.log 2 hi := by
    have hle' : B.card ≤ box.card := Finset.card_le_card_of_injOn _ hmaps hinj
    simpa [box, Finset.card_product] using hle'
  have hsqrt : (Nat.sqrt hi : ℝ) ≤ Real.sqrt (hi : ℝ) := by
    have hsq : ((Nat.sqrt hi : ℝ)) ^ 2 ≤ (hi : ℝ) := by
      rw [sq]
      exact_mod_cast Nat.sqrt_le hi
    calc
      (Nat.sqrt hi : ℝ) = Real.sqrt (((Nat.sqrt hi : ℝ)) ^ 2) :=
        (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt (hi : ℝ) := Real.sqrt_le_sqrt hsq
  have hlog2 : (Nat.log 2 hi : ℝ) ≤ Real.log (hi : ℝ) / Real.log 2 := by
    have hpow : (2 : ℝ) ^ Nat.log 2 hi ≤ (hi : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : hi ≠ 0)
    apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) hpow
  have hg_le (n : ℕ) (hn : n ∈ B) : ‖g n‖ ≤ 1 := by
    have hnlo : lo ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1
    have hlogpos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hratio : 0 ≤ vonMangoldt n / Real.log (n : ℝ) ∧ vonMangoldt n / Real.log (n : ℝ) ≤ 1 :=
      ⟨div_nonneg vonMangoldt_nonneg hlogpos.le,
        (div_le_one hlogpos).2 vonMangoldt_le_log⟩
    rw [show g n = w n * ((vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ) from rfl,
      norm_mul, Complex.norm_of_nonneg hratio.1]
    exact (mul_le_mul_of_nonneg_right (hw n) hratio.1).trans (by linarith)
  rw [hdiff, norm_neg, hsupp]
  calc
    ‖∑ n ∈ B, g n‖ ≤ ∑ n ∈ B, ‖g n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ B, (1 : ℝ) := Finset.sum_le_sum hg_le
    _ = (B.card : ℝ) := by simp
    _ ≤ (Nat.sqrt hi : ℝ) * (Nat.log 2 hi : ℝ) := by exact_mod_cast hcardB
    _ ≤ Real.sqrt (hi : ℝ) * (Real.log (hi : ℝ) / Real.log 2) :=
      mul_le_mul hsqrt hlog2 (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

private theorem abel_summation_inv_log_of_diff (S : ℕ → ℂ) {lo hi : ℕ} (hlo : 2 ≤ lo) (hle : lo ≤ hi)
    {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ m ∈ Finset.Icc (lo - 1) hi, ‖S m‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc lo hi, (S n - S (n - 1)) * (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ)‖ ≤
      (2 / Real.log 2) * B := by
  let f (n : ℕ) : ℝ := (Real.log (n : ℝ))⁻¹
  have hident : ∀ k : ℕ,
      ∑ n ∈ Finset.Icc lo (lo + k), (S n - S (n - 1)) * ((f n : ℝ) : ℂ) =
        S (lo + k) * ((f (lo + k) : ℝ) : ℂ) - S (lo - 1) * ((f lo : ℝ) : ℂ) +
          ∑ n ∈ Finset.Ico lo (lo + k), S n * (((f n - f (n + 1) : ℝ) : ℂ)) := by
    intro k
    induction k with
    | zero =>
      simp only [add_zero, Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self,
        Finset.sum_empty]
      ring
    | succ k ih =>
      have hIcc : Finset.Icc lo (lo + (k + 1)) = insert (lo + k + 1) (Finset.Icc lo (lo + k)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : lo + k + 1 ∉ Finset.Icc lo (lo + k) := by
        simp only [Finset.mem_Icc]
        omega
      have hIco : Finset.Ico lo (lo + (k + 1)) = insert (lo + k) (Finset.Ico lo (lo + k)) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnotmem' : lo + k ∉ Finset.Ico lo (lo + k) := by
        simp only [Finset.mem_Ico]
        omega
      rw [hIcc, Finset.sum_insert hnotmem, ih, hIco, Finset.sum_insert hnotmem']
      simp only [show lo + (k + 1) = lo + k + 1 by omega, show lo + k + 1 - 1 = lo + k by omega,
        Complex.ofReal_sub]
      ring
  have hf_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ f n := by
    dsimp only [f]
    exact inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
  have hf_anti {n : ℕ} (hn : 2 ≤ n) : 0 ≤ f n - f (n + 1) := by
    dsimp only [f]
    apply sub_nonneg.mpr
    apply inv_anti₀ (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
    apply Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
    exact_mod_cast (show n ≤ n + 1 by omega)
  have htele : ∀ k : ℕ, ∑ n ∈ Finset.Ico lo (lo + k), (f n - f (n + 1)) = f lo - f (lo + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hIco : Finset.Ico lo (lo + (k + 1)) = insert (lo + k) (Finset.Ico lo (lo + k)) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnotmem' : lo + k ∉ Finset.Ico lo (lo + k) := by
        simp only [Finset.mem_Ico]
        omega
      rw [hIco, Finset.sum_insert hnotmem', ih]
      simp only [show lo + (k + 1) = lo + k + 1 by omega]
      ring
  obtain ⟨k, rfl⟩ : ∃ k, hi = lo + k := ⟨hi - lo, by omega⟩
  rw [hident k]
  have h1 : ‖S (lo + k) * ((f (lo + k) : ℝ) : ℂ)‖ ≤ B * f (lo + k) := by
    rw [norm_mul, Complex.norm_of_nonneg (hf_nonneg (by omega))]
    exact mul_le_mul_of_nonneg_right (hS (lo + k) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
      (hf_nonneg (by omega))
  have h2 : ‖S (lo - 1) * ((f lo : ℝ) : ℂ)‖ ≤ B * f lo := by
    rw [norm_mul, Complex.norm_of_nonneg (hf_nonneg hlo)]
    exact mul_le_mul_of_nonneg_right (hS (lo - 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
      (hf_nonneg hlo)
  have h3 : ‖∑ n ∈ Finset.Ico lo (lo + k), S n * (((f n - f (n + 1) : ℝ) : ℂ))‖ ≤
      B * (f lo - f (lo + k)) := by
    calc
      ‖∑ n ∈ Finset.Ico lo (lo + k), S n * (((f n - f (n + 1) : ℝ) : ℂ))‖
          ≤ ∑ n ∈ Finset.Ico lo (lo + k), ‖S n * (((f n - f (n + 1) : ℝ) : ℂ))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ico lo (lo + k), B * (f n - f (n + 1)) := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.mp hn
        have hd : 0 ≤ f n - f (n + 1) := hf_anti (by omega)
        rw [norm_mul, Complex.norm_of_nonneg hd]
        exact mul_le_mul_of_nonneg_right
          (hS n (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) hd
      _ = B * ∑ n ∈ Finset.Ico lo (lo + k), (f n - f (n + 1)) := (Finset.mul_sum ..).symm
      _ = B * (f lo - f (lo + k)) := by rw [htele k]
  have hflo : f lo ≤ (Real.log 2)⁻¹ := by
    dsimp only [f]
    apply inv_anti₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hlo)
  calc
    ‖S (lo + k) * ((f (lo + k) : ℝ) : ℂ) - S (lo - 1) * ((f lo : ℝ) : ℂ) +
        ∑ n ∈ Finset.Ico lo (lo + k), S n * (((f n - f (n + 1) : ℝ) : ℂ))‖
        ≤ ‖S (lo + k) * ((f (lo + k) : ℝ) : ℂ) - S (lo - 1) * ((f lo : ℝ) : ℂ)‖ +
          ‖∑ n ∈ Finset.Ico lo (lo + k), S n * (((f n - f (n + 1) : ℝ) : ℂ))‖ :=
      norm_add_le _ _
    _ ≤ (‖S (lo + k) * ((f (lo + k) : ℝ) : ℂ)‖ + ‖S (lo - 1) * ((f lo : ℝ) : ℂ)‖) +
          B * (f lo - f (lo + k)) := by
      exact add_le_add (norm_sub_le _ _) h3
    _ ≤ (B * f (lo + k) + B * f lo) + B * (f lo - f (lo + k)) := by linarith
    _ = 2 * f lo * B := by ring
    _ ≤ 2 * (Real.log 2)⁻¹ * B := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hflo (by norm_num)) hB
    _ = (2 / Real.log 2) * B := by rw [div_eq_mul_inv]

private theorem changeLevel_phase_twisted_sum_sub_le {d q : ℕ} (hd : d ∣ q) (hq : 0 < q)
    (ψ : DirichletCharacter ℂ d) (t : ℝ) (M : ℕ) (hM : 0 < M) :
    ‖(∑ n ∈ Finset.range (M + 1),
        (DirichletCharacter.changeLevel hd ψ) (n : ZMod q) * (vonMangoldt n : ℂ) * phase t (n : ℝ)) -
      (∑ n ∈ Finset.range (M + 1),
        ψ (n : ZMod d) * (vonMangoldt n : ℂ) * phase t (n : ℝ))‖ ≤
      (Real.log (q : ℝ) / Real.log 2) * Real.log (M : ℝ) := by
  classical
  let χ := DirichletCharacter.changeLevel hd ψ
  let δ (n : ℕ) : ℂ :=
    χ (n : ZMod q) * (vonMangoldt n : ℂ) * phase t (n : ℝ) -
      ψ (n : ZMod d) * (vonMangoldt n : ℂ) * phase t (n : ℝ)
  have hterm (n : ℕ) : ‖δ n‖ ≤ if ¬ n.Coprime q then vonMangoldt n else 0 := by
    by_cases hn : n.Coprime q
    · have hi : IsCoprime (n : ℤ) (q : ℤ) := hn.cast
      have heq : χ (n : ZMod q) = ψ (n : ZMod d) := by
        simpa [χ] using ψ.changeLevel_eq_cast_of_dvd' hd hi
      simp [δ, heq, hn]
    · have hz : χ (n : ZMod q) = 0 :=
        MulChar.map_nonunit χ (fun hu => hn ((ZMod.isUnit_iff_coprime n q).mp hu))
      simp only [δ, hz, zero_mul, zero_sub, norm_neg, norm_mul, norm_phase, mul_one,
        Complex.norm_of_nonneg (vonMangoldt_nonneg (n := n)), ite_eq_left hn]
      exact mul_le_of_le_one_left vonMangoldt_nonneg (ψ.norm_le_one _)
  calc
    _ = ‖∑ n ∈ Finset.range (M + 1), δ n‖ := by rw [← Finset.sum_sub_distrib]
    _ ≤ ∑ n ∈ Finset.range (M + 1), ‖δ n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range (M + 1), (if ¬ n.Coprime q then vonMangoldt n else 0) :=
      Finset.sum_le_sum fun n _ => hterm n
    _ = ∑ n ∈ (Finset.range (M + 1)).filter (fun n => ¬ n.Coprime q), vonMangoldt n := by
      rw [Finset.sum_filter]
    _ ≤ (Real.log (q : ℝ) / Real.log 2) * Real.log (M : ℝ) :=
      sum_vonMangoldt_not_coprime_le_logs q M hq hM

private noncomputable def shiftedTriangularTwist {d : ℕ}
    (ψ : DirichletCharacter ℂ d) (t : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1),
    ψ (n : ZMod d) * (vonMangoldt n : ℂ) * phase t (n : ℝ) * ((N : ℂ) - n)

private theorem shiftedTriangularTwist_unit_difference {d : ℕ}
    (ψ : DirichletCharacter ℂ d) (t : ℝ) (N : ℕ) :
    shiftedTriangularTwist ψ t (N + 1) - shiftedTriangularTwist ψ t N =
      ∑ n ∈ Finset.range (N + 1),
        ψ (n : ZMod d) * (vonMangoldt n : ℂ) * phase t (n : ℝ) := by
  unfold shiftedTriangularTwist
  rw [Finset.sum_range_succ]
  simp only [sub_self, mul_zero, add_zero, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  push_cast
  ring

private theorem one_div_cpow_neg_mul {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) * ((1 / x : ℝ) : ℂ) ^ (-s) = (x : ℂ) ^ (s + 1) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have h1x : ((1 / x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (one_div_pos.mpr hx).ne'
  have hlog : Complex.log ((1 / x : ℝ) : ℂ) = -Complex.log (x : ℂ) := by
    rw [← Complex.ofReal_log (one_div_pos.mpr hx).le, ← Complex.ofReal_log hx.le,
      one_div, Real.log_inv, Complex.ofReal_neg]
  have hpow : ((1 / x : ℝ) : ℂ) ^ (-s) = (x : ℂ) ^ s := by
    rw [Complex.cpow_def_of_ne_zero h1x, Complex.cpow_def_of_ne_zero hx0, hlog]
    congr 1
    ring
  rw [hpow, Complex.cpow_add _ _ hx0, Complex.cpow_one, mul_comm]

private theorem inv_line_norm_bound (τ : ℝ) :
    1 + τ ^ 2 ≤ ‖(2 : ℂ) + (τ : ℂ) * Complex.I‖ * ‖((2 : ℂ) + (τ : ℂ) * Complex.I) + 1‖ := by
  let s : ℂ := (2 : ℂ) + (τ : ℂ) * Complex.I
  have h1 : ‖s‖ ^ 2 = 2 * 2 + τ * τ := by
    simpa [s, Complex.normSq_apply] using Complex.sq_norm s
  have h2 : ‖s + 1‖ ^ 2 = (2 + 1) * (2 + 1) + τ * τ := by
    simpa [s, Complex.normSq_apply] using Complex.sq_norm (s + 1)
  have hn : ‖s‖ ≤ ‖s + 1‖ := by nlinarith [norm_nonneg (s + 1)]
  nlinarith [mul_le_mul_of_nonneg_left hn (norm_nonneg s)]

private theorem shifted_perron_term_integrable {d : ℕ} [NeZero d]
    (ψ : DirichletCharacter ℂ d) (t : ℝ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun τ : ℝ =>
      negLogL ψ (verticalPoint 2 (τ + t)) *
        ((x : ℂ) ^ (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1) /
          (((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1)))) := by
  have hcont : Continuous (fun τ : ℝ =>
      negLogL ψ (verticalPoint 2 (τ + t)) *
        ((x : ℂ) ^ (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1) /
          (((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1)))) := by
    have h1 : Continuous (fun τ : ℝ => negLogL ψ (verticalPoint 2 (τ + t))) :=
      (negLogL_continuous_right ψ).comp (continuous_id.add continuous_const)
    have h2 : Continuous (fun τ : ℝ => (x : ℂ) ^ (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1)) :=
      Continuous.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.mpr hx.ne'))
    have h3 : Continuous (fun τ : ℝ =>
        ((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1)) := by
      fun_prop
    have hne : ∀ τ : ℝ,
        ((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1) ≠ 0 := by
      intro τ
      apply mul_ne_zero
      · intro h
        have := congrArg Complex.re h
        norm_num at this
      · intro h
        have := congrArg Complex.re h
        norm_num at this
    exact h1.mul (h2.div h3 hne)
  apply (integrable_inv_one_add_sq.const_mul (rightLineBound * x ^ (3 : ℝ))).mono'
    hcont.aestronglyMeasurable
  apply Eventually.of_forall
  intro τ
  have hre : (verticalPoint 2 (τ + t)).re = 2 := by simp [verticalPoint]
  have hL : ‖negLogL ψ (verticalPoint 2 (τ + t))‖ ≤ rightLineBound :=
    negLogL_bound_right ψ hre
  have hpow : ‖(x : ℂ) ^ (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1)‖ = x ^ (3 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
    norm_num
  have hden : 1 + τ ^ 2 ≤ ‖(2 : ℂ) + (τ : ℂ) * Complex.I‖ * ‖((2 : ℂ) + (τ : ℂ) * Complex.I) + 1‖ :=
    inv_line_norm_bound τ
  rw [norm_mul, norm_div, norm_mul, hpow]
  have hinv :
      x ^ (3 : ℝ) / (‖(2 : ℂ) + (τ : ℂ) * Complex.I‖ * ‖((2 : ℂ) + (τ : ℂ) * Complex.I) + 1‖) ≤
        x ^ (3 : ℝ) * (1 + τ ^ 2)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hden) (by positivity)
  calc
    ‖negLogL ψ (verticalPoint 2 (τ + t))‖ *
        (x ^ (3 : ℝ) / (‖(2 : ℂ) + (τ : ℂ) * Complex.I‖ * ‖((2 : ℂ) + (τ : ℂ) * Complex.I) + 1‖))
        ≤ rightLineBound * (x ^ (3 : ℝ) * (1 + τ ^ 2)⁻¹) :=
      mul_le_mul hL hinv (by positivity) rightLineBound_nonneg
    _ = rightLineBound * x ^ (3 : ℝ) * (1 + τ ^ 2)⁻¹ := by ring

private theorem shiftedTriangularTwist_eq_integral {d : ℕ} [NeZero d]
    (ψ : DirichletCharacter ℂ d) (t : ℝ) (N : ℕ) (hN : 0 < N) :
    shiftedTriangularTwist ψ t N =
      (1 / (2 * Real.pi) : ℝ) •
        ∫ τ : ℝ,
          negLogL ψ (verticalPoint 2 (τ + t)) *
            (((N : ℝ) : ℂ) ^ (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1) /
              (((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1))) := by
  let a (n : ℕ) : ℂ := ψ (n : ZMod d) * (vonMangoldt n : ℂ) * phase t (n : ℝ)
  have ha₀ : a 0 = 0 := by simp [a]
  have ha : LSeriesSummable a 2 := by
    have hbase := (LSeriesSummable_twist_vonMangoldt ψ (s := 2) (by norm_num)).norm
    apply Summable.of_norm
    refine hbase.congr fun n => ?_
    simp only [LSeries.norm_term_eq, Pi.mul_apply, a, norm_mul, norm_phase, mul_one]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hLs (τ : ℝ) :
      LSeries a ((2 : ℂ) + (τ : ℂ) * Complex.I) =
        negLogL ψ (verticalPoint 2 (τ + t)) := by
    have hterm (n : ℕ) :
        LSeries.term a ((2 : ℂ) + (τ : ℂ) * Complex.I) n =
          LSeries.term ((fun k : ℕ => ψ (k : ZMod d)) * (fun k : ℕ => (vonMangoldt k : ℂ)))
            (verticalPoint 2 (τ + t)) n := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have hn1 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
        rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0]
        dsimp only [a, Pi.mul_apply, verticalPoint]
        rw [phase_eq_cpow t hn1, Complex.ofReal_natCast]
        have hexp : ((2 : ℝ) : ℂ) + ((τ + t : ℝ) : ℂ) * Complex.I =
            ((2 : ℂ) + (τ : ℂ) * Complex.I) + (t : ℂ) * Complex.I := by
          push_cast
          ring
        have hpow : (n : ℂ) ^ (((2 : ℝ) : ℂ) + ((τ + t : ℝ) : ℂ) * Complex.I) =
            (n : ℂ) ^ ((2 : ℂ) + (τ : ℂ) * Complex.I) * (n : ℂ) ^ ((t : ℂ) * Complex.I) := by
          rw [hexp, Complex.cpow_add _ _ hnc]
        rw [hpow,
          show -(t : ℂ) * Complex.I = -((t : ℂ) * Complex.I) by ring,
          Complex.cpow_neg, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
        ring
    have hsum :
        LSeries a ((2 : ℂ) + (τ : ℂ) * Complex.I) =
          LSeries ((fun k : ℕ => ψ (k : ZMod d)) * (fun k : ℕ => (vonMangoldt k : ℂ)))
            (verticalPoint 2 (τ + t)) := by
      unfold LSeries
      exact tsum_congr hterm
    have hre : 1 < (verticalPoint 2 (τ + t)).re := by
      simp [verticalPoint]
    rw [hsum, LSeries_twist_vonMangoldt_eq ψ hre,
      ← deriv_LFunction_eq_deriv_LSeries ψ hre, ← LFunction_eq_LSeries ψ hre]
    rfl
  have hperron := smoothed_lseries_perron a ha₀ ha (one_div_pos.mpr hNpos)
  have htsum :
      (∑' n : ℕ, a n * perronWeight ((n : ℝ) * (1 / (N : ℝ)))) =
        ∑ n ∈ Finset.Icc 1 N, a n * (1 - (n : ℂ) / (N : ℂ)) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 N) (fun n hn => ?_)]
    · apply Finset.sum_congr rfl
      intro n hn
      obtain ⟨hnp, hnf⟩ := Finset.mem_Icc.mp hn
      have hnℝ : 0 < (n : ℝ) := Nat.cast_pos.mpr hnp
      have hnx : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnf
      have hm : (n : ℝ) * (1 / (N : ℝ)) ∈ Set.Ioc (0 : ℝ) 1 := by
        rw [mul_one_div]
        exact ⟨div_pos hnℝ hNpos, (div_le_one hNpos).mpr hnx⟩
      rw [perronWeight, Set.indicator_of_mem hm]
      simp only [mul_one_div, Complex.ofReal_div, Complex.ofReal_natCast]
    · by_cases hz : n = 0
      · simp [hz, ha₀]
      · have hn' : N < n := by
          by_contra! h
          exact hn (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hz, h⟩)
        have hx : (N : ℝ) < (n : ℝ) := by exact_mod_cast hn'
        have hm : (n : ℝ) * (1 / (N : ℝ)) ∉ Set.Ioc (0 : ℝ) 1 := by
          intro h
          rw [mul_one_div] at h
          exact (not_le.mpr hx) ((div_le_one hNpos).mp h.2)
        rw [perronWeight, Set.indicator_of_notMem hm, mul_zero]
  have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have htri : shiftedTriangularTwist ψ t N =
      (N : ℂ) * mellinInv 2 (fun s => LSeries a s * (1 / (s * (s + 1)))) (1 / (N : ℝ)) := by
    rw [hperron, htsum, Finset.mul_sum]
    calc
      shiftedTriangularTwist ψ t N = ∑ n ∈ Finset.Icc 1 N, a n * ((N : ℂ) - n) := by
        rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sub _ (by omega)]
        simp [shiftedTriangularTwist, a]
      _ = ∑ n ∈ Finset.Icc 1 N, (N : ℂ) * (a n * (1 - (n : ℂ) / (N : ℂ))) := by
        apply Finset.sum_congr rfl
        intro n _
        field_simp [hNne]
  rw [htri]
  unfold mellinInv
  rw [mul_smul_comm]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro τ
  simp only [Complex.ofReal_ofNat, smul_eq_mul, hLs τ]
  have hcp := one_div_cpow_neg_mul hNpos ((2 : ℂ) + (τ : ℂ) * Complex.I)
  rw [Complex.ofReal_natCast]
  calc
    (N : ℂ) *
        (((1 / (N : ℝ) : ℝ) : ℂ) ^ (-((2 : ℂ) + (τ : ℂ) * Complex.I)) *
          (negLogL ψ (verticalPoint 2 (τ + t)) *
            (1 / (((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1)))))
        = negLogL ψ (verticalPoint 2 (τ + t)) *
            (((N : ℂ) * ((1 / (N : ℝ) : ℝ) : ℂ) ^ (-((2 : ℂ) + (τ : ℂ) * Complex.I))) /
              (((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1))) := by
      ring
    _ = negLogL ψ (verticalPoint 2 (τ + t)) *
          ((N : ℂ) ^ (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1) /
            (((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1))) := by
      rw [← Complex.ofReal_natCast, hcp, Complex.ofReal_natCast]

private theorem shifted_sharp_eq_right_integral {d : ℕ} [NeZero d]
    (ψ : DirichletCharacter ℂ d) (t : ℝ) (N : ℕ) (hN : 0 < N) :
    let F : ℂ → ℂ := fun s =>
      -logDeriv ψ.LFunction s * unitPerronKernel (N : ℝ) (s - (t : ℂ) * Complex.I)
    Integrable (fun y : ℝ => F ((2 : ℂ) + (y : ℂ) * Complex.I)) ∧
      (∑ n ∈ Finset.range (N + 1),
        ψ (n : ZMod d) * (vonMangoldt n : ℂ) * phase t (n : ℝ)) =
        (1 / (2 * Real.pi) : ℝ) • ∫ y : ℝ, F ((2 : ℂ) + (y : ℂ) * Complex.I) := by
  intro F
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1pos : (0 : ℝ) < ((N : ℝ) + 1) := by linarith
  have hi1 := shifted_perron_term_integrable ψ t hN1pos
  have hi0 := shifted_perron_term_integrable ψ t hNpos
  have hsubInt : Integrable (fun τ : ℝ => F ((2 : ℂ) + ((τ + t : ℝ) : ℂ) * Complex.I)) := by
    refine (hi1.sub hi0).congr (Eventually.of_forall fun τ => ?_)
    have hneg : -logDeriv ψ.LFunction ((2 : ℂ) + ((τ + t : ℝ) : ℂ) * Complex.I) =
        negLogL ψ (verticalPoint 2 (τ + t)) := by
      simp [logDeriv_apply, negLogL, verticalPoint, neg_div]
    have hshift :
        ((2 : ℂ) + ((τ + t : ℝ) : ℂ) * Complex.I) - (t : ℂ) * Complex.I =
          (2 : ℂ) + (τ : ℂ) * Complex.I := by
      push_cast
      ring
    dsimp only [F]
    simp only [Pi.sub_apply]
    rw [hneg, hshift, unitPerronKernel]
    ring
  have hshiftInt : Integrable (fun y : ℝ => F ((2 : ℂ) + (y : ℂ) * Complex.I)) := by
    have hcomp := hsubInt.comp_sub_right t
    refine hcomp.congr (Eventually.of_forall fun y => ?_)
    simp
  refine ⟨hshiftInt, ?_⟩
  rw [← shiftedTriangularTwist_unit_difference ψ t N,
    shiftedTriangularTwist_eq_integral ψ t (N + 1) (by omega),
    shiftedTriangularTwist_eq_integral ψ t N hN, ← smul_sub]
  congr 1
  simp only [Nat.cast_add_one]
  rw [← integral_sub hi1 hi0]
  have heq :
      (∫ τ : ℝ,
        (negLogL ψ (verticalPoint 2 (τ + t)) *
            ((((N : ℝ) + 1 : ℝ) : ℂ) ^ (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1) /
              (((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1))) -
          negLogL ψ (verticalPoint 2 (τ + t)) *
            (((N : ℝ) : ℂ) ^ (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1) /
              (((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1))))) =
        ∫ τ : ℝ, F ((2 : ℂ) + ((τ + t : ℝ) : ℂ) * Complex.I) := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro τ
    have hneg : -logDeriv ψ.LFunction ((2 : ℂ) + ((τ + t : ℝ) : ℂ) * Complex.I) =
        negLogL ψ (verticalPoint 2 (τ + t)) := by
      simp [logDeriv_apply, negLogL, verticalPoint, neg_div]
    have hshift :
        ((2 : ℂ) + ((τ + t : ℝ) : ℂ) * Complex.I) - (t : ℂ) * Complex.I =
          (2 : ℂ) + (τ : ℂ) * Complex.I := by
      push_cast
      ring
    dsimp only [F]
    rw [hneg, hshift, unitPerronKernel]
    ring
  rw [heq]
  exact integral_add_right_eq_self (fun y : ℝ => F ((2 : ℂ) + (y : ℂ) * Complex.I)) t

private theorem shifted_primitive_reciprocal_zero_sum {d : ℕ} [NeZero d]
    (ψ : DirichletCharacter ℂ d) (hprim : ψ.IsPrimitive) {t T : ℝ}
    (hT : 2 ≤ T) (htT : 2 * |t| ≤ T) (Z : Finset ℂ)
    (hGRH : ∀ z : ℂ, 0 < z.re → z.re < 1 → ψ.LFunction z = 0 → z.re = 1 / 2)
    (hZ : ∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T + 1 ∧ ψ.LFunction z = 0) :
    (∑ z ∈ Z, (analyticOrderNatAt ψ.LFunction z : ℝ) / ‖z - (t : ℂ) * Complex.I‖) ≤
      (120 / Real.log (23 / 22)) * (Real.log (4 * (d : ℝ) * (T + 2))) ^ 2 := by
  classical
  let A : ℝ := 10 / Real.log (23 / 22)
  have hA : 0 ≤ A := div_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  let w (z : ℂ) : ℝ := analyticOrderNatAt ψ.LFunction z
  let level (z : ℂ) : ℕ := ⌊|z.im - t|⌋₊
  let J : ℕ := ⌊2 * T + 1⌋₊ + 1
  let shell (j : ℕ) := Z.filter (fun z => level z = j)
  let L : ℝ := Real.log (4 * (d : ℝ) * (T + 2))
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from d.pos_of_neZero)
  have hLhalf : 1 / 2 ≤ L := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (show 2 ≤ 4 * (d : ℝ) * (T + 2) by nlinarith)
    dsimp only [L]
    linarith only [hh, Real.log_two_gt_d9]
  have hL : 0 ≤ L := by linarith
  have hjT {j : ℕ} (hj : j < J) : (j : ℝ) ≤ 2 * T + 1 := by
    have hj' : j ≤ ⌊2 * T + 1⌋₊ := Nat.le_of_lt_succ hj
    exact (Nat.cast_le.mpr hj').trans (Nat.floor_le (by linarith))
  have hmaps (z : ℂ) (hz : z ∈ Z) : level z ∈ Finset.range J := by
    have him : |z.im - t| ≤ 2 * T + 1 := by
      have h1 := (hZ z hz).2.2.1
      have h2 := abs_sub z.im t
      linarith
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono him))
  have hloc {j : ℕ} {z : ℂ} (hz : z ∈ shell j) :
      z ∈ Z ∧ (j : ℝ) ≤ |z.im - t| ∧ |z.im - t| < (j : ℝ) + 1 := by
    obtain ⟨hzZ, hj⟩ := Finset.mem_filter.mp hz
    rw [← hj]
    exact ⟨hzZ, Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩
  have hcount (j : ℕ) (hj : j < J) : (∑ z ∈ shell j, w z) ≤ 2 * A * L := by
    have hw (S : Finset ℂ) (c : ℝ) (hc : |c| ≤ |t| + (j : ℝ))
        (hS : ∀ z ∈ S, z ∈ Z ∧ |z.im - c| ≤ 1) : (∑ z ∈ S, w z) ≤ A * L := by
      have hlog : Real.log ((d : ℝ) * (2 + |c|)) ≤ L := by
        apply Real.log_le_log (by positivity)
        have hstep : 2 + |c| ≤ 4 * (T + 2) := by linarith [hjT hj]
        calc
          (d : ℝ) * (2 + |c|) ≤ (d : ℝ) * (4 * (T + 2)) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = 4 * (d : ℝ) * (T + 2) := by ring
      have hc' := primitive_character_window_count ψ hprim c S hGRH (fun z hz =>
        let v := hZ z (hS z hz).1
        ⟨v.1, v.2.1, v.2.2.2, (hS z hz).2⟩)
      exact hc'.trans (mul_le_mul_of_nonneg_left hlog hA)
    have hj0 : |(j : ℝ)| = (j : ℝ) := abs_of_nonneg (Nat.cast_nonneg j)
    have hp : (∑ z ∈ (shell j).filter (fun z => 0 ≤ z.im - t), w z) ≤ A * L := by
      apply hw _ (t + (j : ℝ))
      · calc
          |t + (j : ℝ)| ≤ |t| + |(j : ℝ)| := abs_add_le _ _
          _ = |t| + (j : ℝ) := by rw [hj0]
      · intro z hz
        obtain ⟨hs, him⟩ := Finset.mem_filter.mp hz
        obtain ⟨hzZ, hlo, hhi⟩ := hloc hs
        rw [abs_of_nonneg him] at hlo hhi
        exact ⟨hzZ, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hn : (∑ z ∈ (shell j).filter (fun z => ¬ 0 ≤ z.im - t), w z) ≤ A * L := by
      apply hw _ (t - (j : ℝ))
      · calc
          |t - (j : ℝ)| ≤ |t| + |(j : ℝ)| := abs_sub _ _
          _ = |t| + (j : ℝ) := by rw [hj0]
      · intro z hz
        obtain ⟨hs, him⟩ := Finset.mem_filter.mp hz
        obtain ⟨hzZ, hlo, hhi⟩ := hloc hs
        rw [abs_of_neg (lt_of_not_ge him)] at hlo hhi
        exact ⟨hzZ, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    rw [← Finset.sum_filter_add_sum_filter_not (shell j) (fun z => 0 ≤ z.im - t) w]
    linarith only [hp, hn]
  have hbin (j : ℕ) (hj : j < J) :
      (∑ z ∈ shell j, w z / ‖z - (t : ℂ) * Complex.I‖) ≤
        (4 * A * L) * ((j : ℝ) + 1)⁻¹ := by
    have hjpos : 0 < (j : ℝ) + 1 := by positivity
    have hi (z : ℂ) (hz : z ∈ shell j) :
        ‖z - (t : ℂ) * Complex.I‖⁻¹ ≤ 2 / ((j : ℝ) + 1) := by
      obtain ⟨hzZ, hlo, _⟩ := hloc hz
      obtain ⟨hz0, hz1, _, hroot⟩ := hZ z hzZ
      have hre := Complex.abs_re_le_norm (z - (t : ℂ) * Complex.I)
      have hre' : (z - (t : ℂ) * Complex.I).re = 1 / 2 := by
        simp [hGRH z hz0 hz1 hroot]
      rw [hre'] at hre
      norm_num at hre
      have him := Complex.abs_im_le_norm (z - (t : ℂ) * Complex.I)
      have him' : (z - (t : ℂ) * Complex.I).im = z.im - t := by simp
      rw [him'] at him
      have hnorm : 0 < ‖z - (t : ℂ) * Complex.I‖ := by linarith
      rw [← one_div, div_le_div_iff₀ hnorm hjpos]
      rcases Nat.eq_zero_or_pos j with rfl | hj'
      · norm_num
        linarith
      · have hj1 : 1 ≤ (j : ℝ) := by exact_mod_cast hj'
        linarith only [hj1, hlo, him]
    calc
      ∑ z ∈ shell j, w z / ‖z - (t : ℂ) * Complex.I‖
          ≤ ∑ z ∈ shell j, w z * (2 / ((j : ℝ) + 1)) := by
        apply Finset.sum_le_sum
        intro z hz
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (hi z hz) (Nat.cast_nonneg _)
      _ = (∑ z ∈ shell j, w z) * (2 / ((j : ℝ) + 1)) := (Finset.sum_mul ..).symm
      _ ≤ (2 * A * L) * (2 / ((j : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (hcount j hj) (by positivity)
      _ = (4 * A * L) * ((j : ℝ) + 1)⁻¹ := by ring
  have hJ : (J : ℝ) ≤ 4 * (d : ℝ) * (T + 2) := by
    have hf := Nat.floor_le (show 0 ≤ 2 * T + 1 by linarith)
    dsimp only [J]
    rw [Nat.cast_add_one]
    nlinarith
  have hharm : (harmonic J : ℝ) ≤ 3 * L := by
    have hJpos : (0 : ℝ) < J := by dsimp [J]; positivity
    have hlJ : Real.log (J : ℝ) ≤ L := Real.log_le_log hJpos hJ
    linarith only [harmonic_le_one_add_log J, hlJ, hLhalf]
  calc
    ∑ z ∈ Z, w z / ‖z - (t : ℂ) * Complex.I‖
        = ∑ j ∈ Finset.range J, ∑ z ∈ shell j, w z / ‖z - (t : ℂ) * Complex.I‖ :=
      (Finset.sum_fiberwise_of_maps_to hmaps (fun z => w z / ‖z - (t : ℂ) * Complex.I‖)).symm
    _ ≤ ∑ j ∈ Finset.range J, (4 * A * L) * ((j : ℝ) + 1)⁻¹ :=
      Finset.sum_le_sum fun j hj => hbin j (Finset.mem_range.mp hj)
    _ = (4 * A * L) * (harmonic J : ℝ) := by
      rw [← Finset.mul_sum]
      simp [harmonic]
    _ ≤ (4 * A * L) * (3 * L) := mul_le_mul_of_nonneg_left hharm (by positivity)
    _ = (120 / Real.log (23 / 22)) * L ^ 2 := by dsimp only [A]; ring

private theorem shifted_unitPerronKernel_zero_sum {d : ℕ} [NeZero d]
    (ψ : DirichletCharacter ℂ d) (hprim : ψ.IsPrimitive) {x t T : ℝ}
    (hx : 0 < x) (hT : 2 ≤ T) (htT : 2 * |t| ≤ T) (Z : Finset ℂ)
    (hGRH : ∀ z : ℂ, 0 < z.re → z.re < 1 → ψ.LFunction z = 0 → z.re = 1 / 2)
    (hZ : ∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T + 1 ∧ ψ.LFunction z = 0) :
    ‖∑ z ∈ Z, (analyticOrderNatAt ψ.LFunction z : ℂ) *
        unitPerronKernel x (z - (t : ℂ) * Complex.I)‖ ≤
      Real.sqrt (x + 1) * ((120 / Real.log (23 / 22)) * (Real.log (4 * (d : ℝ) * (T + 2))) ^ 2) := by
  have H := shifted_primitive_reciprocal_zero_sum ψ hprim hT htT Z hGRH hZ
  calc
    _ ≤ ∑ z ∈ Z, ‖(analyticOrderNatAt ψ.LFunction z : ℂ) *
          unitPerronKernel x (z - (t : ℂ) * Complex.I)‖ := norm_sum_le _ _
    _ ≤ ∑ z ∈ Z, Real.sqrt (x + 1) *
          ((analyticOrderNatAt ψ.LFunction z : ℝ) / ‖z - (t : ℂ) * Complex.I‖) := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨h₀, h₁, _, hL⟩ := hZ z hz
      have hre : (z - (t : ℂ) * Complex.I).re = 1 / 2 := by
        simp [hGRH z h₀ h₁ hL]
      have h := unitPerronKernel_norm (s := z - (t : ℂ) * Complex.I) hx (by rw [hre]; norm_num)
      rw [hre, ← Real.sqrt_eq_rpow] at h
      rw [norm_mul, Complex.norm_natCast]
      calc
        (analyticOrderNatAt ψ.LFunction z : ℝ) *
            ‖unitPerronKernel x (z - (t : ℂ) * Complex.I)‖
            ≤ (analyticOrderNatAt ψ.LFunction z : ℝ) *
              (Real.sqrt (x + 1) / ‖z - (t : ℂ) * Complex.I‖) :=
          mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
        _ = Real.sqrt (x + 1) *
              ((analyticOrderNatAt ψ.LFunction z : ℝ) / ‖z - (t : ℂ) * Complex.I‖) := by
          ring
    _ = Real.sqrt (x + 1) *
          ∑ z ∈ Z, (analyticOrderNatAt ψ.LFunction z : ℝ) / ‖z - (t : ℂ) * Complex.I‖ :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left H (Real.sqrt_nonneg _)

private theorem inv_sq_integral_Ioi {a : ℝ} (ha : 0 < a) :
    (∫ z : ℝ in Set.Ioi a, ((z ^ 2)⁻¹ : ℝ)) = a⁻¹ := by
  have heq : ∀ z ∈ Set.Ioi a, ((z ^ 2)⁻¹ : ℝ) = z ^ (-2 : ℝ) := by
    intro z hz
    have hz0 : 0 < z := ha.trans hz
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hz0.le, Real.rpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha]
  norm_num
  rw [show (-1 : ℝ) = -(1 : ℝ) by norm_num, Real.rpow_neg ha.le, Real.rpow_one]

private theorem inv_sq_integrable_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun z : ℝ => ((z ^ 2)⁻¹ : ℝ)) (Set.Ioi a) := by
  have heq : ∀ z ∈ Set.Ioi a, ((z ^ 2)⁻¹ : ℝ) = z ^ (-2 : ℝ) := by
    intro z hz
    have hz0 : 0 < z := ha.trans hz
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hz0.le, Real.rpow_natCast]
  exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha).congr_fun
    (fun z hz => (heq z hz).symm) measurableSet_Ioi

private theorem right_tail_bound {d : ℕ} [NeZero d]
    (ψ : DirichletCharacter ℂ d) {N : ℕ} (hN : 1 ≤ N) {t u v T : ℝ}
    (hT : 2 ≤ T) (hu : u ≤ t - T / 2) (hv : t + T / 2 ≤ v)
    (hNT : ((N : ℝ) + 1) ^ 3 ≤ T)
    (hInt : Integrable (fun y : ℝ =>
      -logDeriv ψ.LFunction ((2 : ℂ) + (y : ℂ) * Complex.I) *
        unitPerronKernel (N : ℝ) (((2 : ℂ) + (y : ℂ) * Complex.I) - (t : ℂ) * Complex.I))) :
    let F : ℂ → ℂ := fun s =>
      -logDeriv ψ.LFunction s * unitPerronKernel (N : ℝ) (s - (t : ℂ) * Complex.I)
    ‖(∫ y : ℝ, F ((2 : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ y : ℝ in u..v, F ((2 : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      8 * rightLineBound := by
  intro F
  let g (y : ℝ) : ℂ := F ((2 : ℂ) + (y : ℂ) * Complex.I)
  have huv : u ≤ v := by linarith
  have hsplit : (∫ y : ℝ, g y) - (∫ y : ℝ in u..v, g y) = ∫ y : ℝ in (Set.Ioc u v)ᶜ, g y := by
    rw [intervalIntegral.integral_of_le huv, ← integral_add_compl measurableSet_Ioc hInt]
    ring
  have hcompl : (Set.Ioc u v)ᶜ = Set.Iic u ∪ Set.Ioi v := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
    constructor
    · intro h
      by_cases hy : y ≤ u
      · exact Or.inl hy
      · exact Or.inr (lt_of_not_ge (fun hv' => h ⟨lt_of_not_ge hy, hv'⟩))
    · rintro (hy | hy) ⟨h1, h2⟩ <;> linarith
  have hdisj : Disjoint (Set.Iic u) (Set.Ioi v) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    simp only [Set.mem_Iic, Set.mem_Ioi] at hy1 hy2
    linarith
  have hM : 0 ≤ rightLineBound * (2 * ((N : ℝ) + 1) ^ 3) := by
    have := rightLineBound_nonneg
    positivity
  have hpw (y : ℝ) (hy : y ≠ t) :
      ‖g y‖ ≤ (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (((y - t) ^ 2)⁻¹ : ℝ) := by
    have hre : ((2 : ℂ) + (y : ℂ) * Complex.I).re = 2 := by simp
    have hneg : -logDeriv ψ.LFunction ((2 : ℂ) + (y : ℂ) * Complex.I) =
        negLogL ψ ((2 : ℂ) + (y : ℂ) * Complex.I) := by
      simp [logDeriv_apply, negLogL, neg_div]
    have hL : ‖-logDeriv ψ.LFunction ((2 : ℂ) + (y : ℂ) * Complex.I)‖ ≤ rightLineBound := by
      rw [hneg]
      exact negLogL_bound_right ψ hre
    let s : ℂ := ((2 : ℂ) + (y : ℂ) * Complex.I) - (t : ℂ) * Complex.I
    have hsre : s.re = 2 := by simp [s]
    have hsim : s.im = y - t := by simp [s]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
    have hnum : ‖(((N : ℝ) + 1 : ℝ) : ℂ) ^ (s + 1) - ((N : ℝ) : ℂ) ^ (s + 1)‖ ≤
        2 * ((N : ℝ) + 1) ^ 3 := by
      have h1 : ‖(((N : ℝ) + 1 : ℝ) : ℂ) ^ (s + 1)‖ = ((N : ℝ) + 1) ^ (3 : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hN1pos]
        simp [hsre]
        norm_num
      have h2 : ‖((N : ℝ) : ℂ) ^ (s + 1)‖ = (N : ℝ) ^ (3 : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
        simp [hsre]
        norm_num
      have hle' : (N : ℝ) ^ (3 : ℕ) ≤ ((N : ℝ) + 1) ^ (3 : ℕ) :=
        pow_le_pow_left₀ hNpos.le (by linarith) 3
      calc
        ‖(((N : ℝ) + 1 : ℝ) : ℂ) ^ (s + 1) - ((N : ℝ) : ℂ) ^ (s + 1)‖
            ≤ ‖(((N : ℝ) + 1 : ℝ) : ℂ) ^ (s + 1)‖ + ‖((N : ℝ) : ℂ) ^ (s + 1)‖ :=
          norm_sub_le _ _
        _ = ((N : ℝ) + 1) ^ (3 : ℕ) + (N : ℝ) ^ (3 : ℕ) := by
          rw [h1, h2]
          norm_cast
        _ ≤ 2 * ((N : ℝ) + 1) ^ 3 := by linarith
    have hden : (y - t) ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
      have h1 : |y - t| ≤ ‖s‖ := by simpa [hsim] using Complex.abs_im_le_norm s
      have h2 : |y - t| ≤ ‖s + 1‖ := by
        have him1 : (s + 1).im = y - t := by simp [hsim]
        simpa [him1] using Complex.abs_im_le_norm (s + 1)
      have hsq : |y - t| * |y - t| = (y - t) ^ 2 := by rw [← sq, sq_abs]
      calc
        (y - t) ^ 2 = |y - t| * |y - t| := hsq.symm
        _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
    have hyt : 0 < (y - t) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hy)
    have hker : ‖unitPerronKernel (N : ℝ) s‖ ≤ (2 * ((N : ℝ) + 1) ^ 3) * ((y - t) ^ 2)⁻¹ := by
      rw [unitPerronKernel, norm_div, norm_mul, div_eq_mul_inv]
      exact mul_le_mul hnum (inv_anti₀ hyt hden) (by positivity) (by positivity)
    dsimp only [g, F]
    rw [norm_mul]
    calc
      ‖-logDeriv ψ.LFunction ((2 : ℂ) + (y : ℂ) * Complex.I)‖ * ‖unitPerronKernel (N : ℝ) s‖
          ≤ rightLineBound * ((2 * ((N : ℝ) + 1) ^ 3) * ((y - t) ^ 2)⁻¹) :=
        mul_le_mul hL hker (norm_nonneg _) rightLineBound_nonneg
      _ = (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (((y - t) ^ 2)⁻¹ : ℝ) := by ring
  have hshift_Ioi :
      (∫ y : ℝ in Set.Ioi v, (((y - t) ^ 2)⁻¹ : ℝ)) = (v - t)⁻¹ := by
    have hvpos : 0 < v - t := by linarith
    rw [← integral_indicator measurableSet_Ioi, ← integral_add_right_eq_self _ t]
    have hfun : (fun z : ℝ => (Set.Ioi v).indicator (fun y : ℝ => (((y - t) ^ 2)⁻¹ : ℝ)) (z + t)) =
        (Set.Ioi (v - t)).indicator (fun z : ℝ => ((z ^ 2)⁻¹ : ℝ)) := by
      funext z
      by_cases hz : z ∈ Set.Ioi (v - t)
      · have hz' : z + t ∈ Set.Ioi v := by simp only [Set.mem_Ioi] at hz ⊢; linarith
        simp [Set.indicator_of_mem hz, Set.indicator_of_mem hz']
      · have hz' : z + t ∉ Set.Ioi v := by simp only [Set.mem_Ioi] at hz ⊢; linarith
        simp [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz']
    rw [hfun, integral_indicator measurableSet_Ioi, inv_sq_integral_Ioi hvpos]
  have hInt_Ioi : IntegrableOn (fun y : ℝ => (((y - t) ^ 2)⁻¹ : ℝ)) (Set.Ioi v) := by
    have hvpos : 0 < v - t := by linarith
    rw [← integrable_indicator_iff measurableSet_Ioi]
    have hbase := (integrable_indicator_iff measurableSet_Ioi).mpr (inv_sq_integrable_Ioi hvpos)
    have hcomp := hbase.comp_sub_right t
    refine hcomp.congr (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Set.Ioi v
    · have hy' : y - t ∈ Set.Ioi (v - t) := by simp only [Set.mem_Ioi] at hy ⊢; linarith
      simp [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
    · have hy' : y - t ∉ Set.Ioi (v - t) := by simp only [Set.mem_Ioi] at hy ⊢; linarith
      simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
  have hshift_Iic :
      (∫ y : ℝ in Set.Iic u, (((y - t) ^ 2)⁻¹ : ℝ)) = (t - u)⁻¹ := by
    have hupos : 0 < t - u := by linarith
    rw [← integral_indicator measurableSet_Iic, ← integral_add_right_eq_self _ t,
      ← integral_neg_eq_self]
    have hfun : (fun z : ℝ =>
        (Set.Iic u).indicator (fun y : ℝ => (((y - t) ^ 2)⁻¹ : ℝ)) (-z + t)) =
        (Set.Ici (t - u)).indicator (fun z : ℝ => ((z ^ 2)⁻¹ : ℝ)) := by
      funext z
      by_cases hz : z ∈ Set.Ici (t - u)
      · have hz' : -z + t ∈ Set.Iic u := by simp only [Set.mem_Ici, Set.mem_Iic] at hz ⊢; linarith
        simp [Set.indicator_of_mem hz, Set.indicator_of_mem hz']
      · have hz' : -z + t ∉ Set.Iic u := by simp only [Set.mem_Ici, Set.mem_Iic] at hz ⊢; linarith
        simp [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz']
    rw [hfun, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      inv_sq_integral_Ioi hupos]
  have hInt_Iic : IntegrableOn (fun y : ℝ => (((y - t) ^ 2)⁻¹ : ℝ)) (Set.Iic u) := by
    have hupos : 0 < t - u := by linarith
    rw [← integrable_indicator_iff measurableSet_Iic]
    have hbase0 : IntegrableOn (fun z : ℝ => ((z ^ 2)⁻¹ : ℝ)) (Set.Ici (t - u)) :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr (inv_sq_integrable_Ioi hupos)
    have hbase := (integrable_indicator_iff measurableSet_Ici).mpr hbase0
    have hcomp := (hbase.comp_neg).comp_sub_right t
    refine hcomp.congr (Eventually.of_forall fun y => ?_)
    have hneg : -(y - t) = t - y := by ring
    change (Set.Ici (t - u)).indicator (fun z : ℝ => ((z ^ 2)⁻¹ : ℝ)) (-(y - t)) =
      (Set.Iic u).indicator (fun y : ℝ => (((y - t) ^ 2)⁻¹ : ℝ)) y
    rw [hneg]
    by_cases hy : y ∈ Set.Iic u
    · have hy' : t - y ∈ Set.Ici (t - u) := by simp only [Set.mem_Iic, Set.mem_Ici] at hy ⊢; linarith
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
      ring
    · have hy' : t - y ∉ Set.Ici (t - u) := by simp only [Set.mem_Iic, Set.mem_Ici] at hy ⊢; linarith
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
  have hIoi_le :
      ‖∫ y : ℝ in Set.Ioi v, g y‖ ≤
        (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (2 / T) := by
    calc
      ‖∫ y : ℝ in Set.Ioi v, g y‖
          ≤ ∫ y : ℝ in Set.Ioi v, (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (((y - t) ^ 2)⁻¹ : ℝ) := by
        apply norm_integral_le_of_norm_le (hInt_Ioi.const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        exact hpw y (by simp only [Set.mem_Ioi] at hy; linarith)
      _ = (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (v - t)⁻¹ := by
        rw [integral_const_mul, hshift_Ioi]
      _ ≤ (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (2 / T) := by
        apply mul_le_mul_of_nonneg_left _ hM
        rw [show (2 : ℝ) / T = (T / 2)⁻¹ by field_simp]
        exact inv_anti₀ (by linarith) (by linarith)
  have hIic_le :
      ‖∫ y : ℝ in Set.Iic u, g y‖ ≤
        (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (2 / T) := by
    calc
      ‖∫ y : ℝ in Set.Iic u, g y‖
          ≤ ∫ y : ℝ in Set.Iic u, (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (((y - t) ^ 2)⁻¹ : ℝ) := by
        apply norm_integral_le_of_norm_le (hInt_Iic.const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
        exact hpw y (by simp only [Set.mem_Iic] at hy; linarith)
      _ = (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (t - u)⁻¹ := by
        rw [integral_const_mul, hshift_Iic]
      _ ≤ (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (2 / T) := by
        apply mul_le_mul_of_nonneg_left _ hM
        rw [show (2 : ℝ) / T = (T / 2)⁻¹ by field_simp]
        exact inv_anti₀ (by linarith) (by linarith)
  change ‖(∫ y : ℝ, g y) - (∫ y : ℝ in u..v, g y)‖ ≤ 8 * rightLineBound
  rw [hsplit, hcompl, setIntegral_union hdisj measurableSet_Ioi hInt.integrableOn hInt.integrableOn]
  have hratio : ((N : ℝ) + 1) ^ 3 / T ≤ 1 := (div_le_one (by linarith)).2 hNT
  calc
    ‖(∫ y : ℝ in Set.Iic u, g y) + (∫ y : ℝ in Set.Ioi v, g y)‖
        ≤ ‖∫ y : ℝ in Set.Iic u, g y‖ + ‖∫ y : ℝ in Set.Ioi v, g y‖ := norm_add_le _ _
    _ ≤ (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (2 / T) +
          (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (2 / T) := add_le_add hIic_le hIoi_le
    _ = 8 * rightLineBound * (((N : ℝ) + 1) ^ 3 / T) := by ring
    _ ≤ 8 * rightLineBound * 1 :=
      mul_le_mul_of_nonneg_left hratio (by linarith [rightLineBound_nonneg])
    _ = 8 * rightLineBound := by ring

private noncomputable def primTwistedConst : ℝ :=
  120 / Real.log (23 / 22) + 10 * contourLogDerivBound +
    8 * contourLogDerivBound * (8 + 3 * (10 / Real.log (23 / 22))) +
    32 * rightLineBound + 12

private theorem primTwistedConst_pos : 0 < primTwistedConst := by
  unfold primTwistedConst
  have h1 : 0 < Real.log (23 / 22) := Real.log_pos (by norm_num)
  have h2 : 0 < contourLogDerivBound := contourLogDerivBound_pos
  have h3 : 0 ≤ rightLineBound := rightLineBound_nonneg
  positivity

private theorem shifted_left_edge_bound {d : ℕ} [NeZero d]
    (ψ : DirichletCharacter ℂ d) {N : ℕ} (hN : 1 ≤ N) {t T u v : ℝ}
    (hT : 2 ≤ T) (htT : 2 * |t| ≤ T)
    (hu : u ∈ Set.Icc (-T - 1) (-T)) (hv : v ∈ Set.Icc T (T + 1))
    (hleft_ld : ∀ s : ℂ, s.re = 1 / 4 → s.im ∈ Set.Icc u v →
      ‖logDeriv ψ.LFunction s‖ ≤ contourLogDerivBound * Real.log ((d : ℝ) * (2 + (T + 1)))) :
    let F : ℂ → ℂ := fun s =>
      -logDeriv ψ.LFunction s * unitPerronKernel (N : ℝ) (s - (t : ℂ) * Complex.I)
    let L : ℝ := Real.log (4 * (d : ℝ) * (T + 2))
    ‖∫ y : ℝ in u..v, F (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (10 * contourLogDerivBound) * Real.sqrt ((N : ℝ) + 1) * L ^ 2 := by
  intro F L
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d from d.pos_of_neZero)
  have hL : 0 ≤ L := Real.log_nonneg (by nlinarith)
  have h1t := abs_le.mp (show |t| ≤ T / 2 by linarith)
  have hut : u - t ≤ 0 := by linarith [hu.2, h1t.1]
  have hvt : 0 ≤ v - t := by linarith [hv.1, h1t.2]
  have hY0_le : Real.log ((d : ℝ) * (2 + (T + 1))) ≤ L := by
    apply Real.log_le_log (by positivity)
    have hstep : 2 + (T + 1) ≤ 4 * (T + 2) := by linarith
    calc
      (d : ℝ) * (2 + (T + 1)) ≤ (d : ℝ) * (4 * (T + 2)) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = 4 * (d : ℝ) * (T + 2) := by ring
  have hrootq : ((N : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ Real.sqrt ((N : ℝ) + 1) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hsub_eq :
      (∫ y : ℝ in u..v, F (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ τ : ℝ in (u - t)..(v - t),
          (-logDeriv ψ.LFunction (((1 / 4 : ℂ) + (τ : ℂ) * Complex.I) + (t : ℂ) * Complex.I)) *
            unitPerronKernel (N : ℝ) ((1 / 4 : ℂ) + (τ : ℂ) * Complex.I) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun y : ℝ => F (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) t (a := u - t) (b := v - t)
    simp only [sub_add_cancel] at hcomp
    rw [← hcomp]
    apply intervalIntegral.integral_congr
    intro τ _
    dsimp only [F]
    have h1 : ((1 / 4 : ℝ) : ℂ) + ((τ + t : ℝ) : ℂ) * Complex.I =
        ((1 / 4 : ℂ) + (τ : ℂ) * Complex.I) + (t : ℂ) * Complex.I := by
      push_cast
      ring
    have h2 : (((1 / 4 : ℂ) + (τ : ℂ) * Complex.I) + (t : ℂ) * Complex.I) - (t : ℂ) * Complex.I =
        (1 / 4 : ℂ) + (τ : ℂ) * Complex.I := by ring
    rw [h1, h2]
  rw [hsub_eq]
  have hM_edge : 0 ≤ contourLogDerivBound * L := mul_nonneg contourLogDerivBound_pos.le hL
  have hedge := unit_kernel_left_edge
    (fun s => -logDeriv ψ.LFunction (s + (t : ℂ) * Complex.I)) hNpos hut hvt hM_edge (by
      intro τ hτ
      let s : ℂ := ((1 / 4 : ℂ) + (τ : ℂ) * Complex.I) + (t : ℂ) * Complex.I
      have hre : s.re = 1 / 4 := by simp [s]
      have him : s.im ∈ Set.Icc u v := by
        have him' : s.im = τ + t := by simp [s]
        rw [him']
        exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      rw [norm_neg]
      exact (hleft_ld s hre him).trans
        (mul_le_mul_of_nonneg_left hY0_le contourLogDerivBound_pos.le))
  have hlog_u : Real.log (1 + |u - t|) ≤ L := by
    apply Real.log_le_log (by linarith [abs_nonneg (u - t)])
    have habs : |u - t| ≤ 2 * T + 1 := by
      rw [abs_of_nonpos hut]
      linarith [hu.1, h1t.2]
    nlinarith only [hd1, hT, habs]
  have hlog_v : Real.log (1 + (v - t)) ≤ L := by
    apply Real.log_le_log (by linarith)
    nlinarith only [hd1, hT, hv.2, h1t.1]
  apply hedge.trans
  calc
    (5 * (contourLogDerivBound * L) * ((N : ℝ) + 1) ^ (1 / 4 : ℝ)) *
        (Real.log (1 + |u - t|) + Real.log (1 + (v - t)))
        ≤ (5 * (contourLogDerivBound * L) * Real.sqrt ((N : ℝ) + 1)) * (L + L) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hrootq (by linarith)
      · exact add_le_add hlog_u hlog_v
      · exact add_nonneg (Real.log_nonneg (by linarith [abs_nonneg (u - t)]))
          (Real.log_nonneg (by linarith))
      · positivity [contourLogDerivBound_pos]
    _ = (10 * contourLogDerivBound) * Real.sqrt ((N : ℝ) + 1) * L ^ 2 := by ring

private theorem shifted_horizontal_edge_bound {d : ℕ} [NeZero d]
    (ψ : DirichletCharacter ℂ d) {N : ℕ} (hN : 1 ≤ N) {t T y : ℝ}
    (hT : 2 ≤ T) (hyt : T / 2 ≤ |y - t|) (hNT2 : ((N : ℝ) + 1) ^ 2 ≤ T)
    (hhor : ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 2 → s.im = y →
      ‖logDeriv ψ.LFunction s‖ ≤
        contourLogDerivBound * (1 + 3 * ((10 / Real.log (23 / 22)) *
          Real.log ((d : ℝ) * (2 + (T + 1))) + 1)) *
          Real.log ((d : ℝ) * (2 + (T + 1)))) :
    let F : ℂ → ℂ := fun s =>
      -logDeriv ψ.LFunction s * unitPerronKernel (N : ℝ) (s - (t : ℂ) * Complex.I)
    let L : ℝ := Real.log (4 * (d : ℝ) * (T + 2))
    let D : ℝ := 10 / Real.log (23 / 22)
    ‖∫ σ : ℝ in (1 / 4 : ℝ)..2, F ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (4 * contourLogDerivBound * (8 + 3 * D)) * Real.sqrt ((N : ℝ) + 1) * L ^ 2 := by
  intro F L D
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d from d.pos_of_neZero)
  have hD : 0 < D := div_pos (by norm_num) (Real.log_pos (by norm_num))
  have hLhalf : 1 / 2 ≤ L := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (show 2 ≤ 4 * (d : ℝ) * (T + 2) by nlinarith only [hd1, hT])
    dsimp only [L]
    linarith only [hh, Real.log_two_gt_d9]
  have hL : 0 ≤ L := by linarith only [hLhalf]
  have hroot1 : 1 ≤ Real.sqrt ((N : ℝ) + 1) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((N : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hY0_le : Real.log ((d : ℝ) * (2 + (T + 1))) ≤ L := by
    apply Real.log_le_log (by positivity)
    have hstep : 2 + (T + 1) ≤ 4 * (T + 2) := by linarith
    calc
      (d : ℝ) * (2 + (T + 1)) ≤ (d : ℝ) * (4 * (T + 2)) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = 4 * (d : ℝ) * (T + 2) := by ring
  have hyt_ne : y - t ≠ 0 := by
    intro heq
    rw [heq, abs_zero] at hyt
    linarith
  have hfun :
      (∫ σ : ℝ in (1 / 4 : ℝ)..2, F ((σ : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ σ : ℝ in (1 / 4 : ℝ)..2,
          (-logDeriv ψ.LFunction (((σ : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I) + (t : ℂ) * Complex.I)) *
            unitPerronKernel (N : ℝ) ((σ : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro σ _
    dsimp only [F]
    have h1 : ((σ : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I) + (t : ℂ) * Complex.I =
        (σ : ℂ) + (y : ℂ) * Complex.I := by
      push_cast
      ring
    have h2 : ((σ : ℂ) + (y : ℂ) * Complex.I) - (t : ℂ) * Complex.I =
        (σ : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h1, h2]
  rw [hfun]
  let M_hor : ℝ := contourLogDerivBound * (8 + 3 * D) * L ^ 2
  have hM_hor : 0 ≤ M_hor := by dsimp only [M_hor]; positivity [contourLogDerivBound_pos]
  have hedge := unit_kernel_horizontal_edge
    (fun s => -logDeriv ψ.LFunction (s + (t : ℂ) * Complex.I)) hNpos hyt_ne hM_hor (by
      intro σ hσ
      let s : ℂ := ((σ : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I) + (t : ℂ) * Complex.I
      have hre : s.re = σ := by simp [s]
      have him : s.im = y := by simp [s]
      rw [norm_neg]
      have hb := hhor s (hre ▸ hσ.1) (hre ▸ hσ.2) him
      have hY0_nn : 0 ≤ Real.log ((d : ℝ) * (2 + (T + 1))) :=
        Real.log_nonneg (one_le_mul_of_one_le_of_one_le hd1 (by linarith))
      have hfac : 1 + 3 * (D * Real.log ((d : ℝ) * (2 + (T + 1))) + 1) ≤ (8 + 3 * D) * L := by
        have hmul := mul_le_mul_of_nonneg_left hY0_le hD.le
        linarith only [hLhalf, hmul]
      apply hb.trans
      calc
        contourLogDerivBound * (1 + 3 * (D * Real.log ((d : ℝ) * (2 + (T + 1))) + 1)) *
            Real.log ((d : ℝ) * (2 + (T + 1)))
            ≤ contourLogDerivBound * ((8 + 3 * D) * L) * L := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hfac contourLogDerivBound_pos.le
          · exact hY0_le
          · exact hY0_nn
          · positivity [contourLogDerivBound_pos]
        _ = M_hor := by dsimp only [M_hor]; ring)
  apply hedge.trans
  have hdiv : ((N : ℝ) + 1) ^ 2 / |y - t| ≤ 2 := by
    have h1 : ((N : ℝ) + 1) ^ 2 / |y - t| ≤ ((N : ℝ) + 1) ^ 2 / (T / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hyt
    have h2 : ((N : ℝ) + 1) ^ 2 / (T / 2) = 2 * (((N : ℝ) + 1) ^ 2 / T) := by ring
    have h3 : ((N : ℝ) + 1) ^ 2 / T ≤ 1 := (div_le_one (by linarith)).2 hNT2
    linarith only [h1, h2, h3]
  calc
    2 * M_hor * ((N : ℝ) + 1) ^ 2 / |y - t|
        = 2 * M_hor * (((N : ℝ) + 1) ^ 2 / |y - t|) := by ring
    _ ≤ 2 * M_hor * 2 := mul_le_mul_of_nonneg_left hdiv (by linarith)
    _ = 4 * M_hor * 1 := by ring
    _ ≤ 4 * M_hor * Real.sqrt ((N : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hroot1 (by linarith)
    _ = (4 * contourLogDerivBound * (8 + 3 * D)) * Real.sqrt ((N : ℝ) + 1) * L ^ 2 := by
      dsimp only [M_hor]; ring

private theorem primitive_twisted_vonMangoldt_bound {d : ℕ} [NeZero d]
    (ψ : DirichletCharacter ℂ d) (hprim : ψ.IsPrimitive)
    {N : ℕ} (hN : 1 ≤ N) (t : ℝ)
    (hGRH : ∀ z : ℂ, 0 < z.re → z.re < 1 → ψ.LFunction z = 0 → z.re = 1 / 2) :
    let T : ℝ := 2 * |t| + ((N : ℝ) + 2) ^ 3 + 2
    ‖(∑ n ∈ Finset.range (N + 1),
        ψ (n : ZMod d) * (vonMangoldt n : ℂ) * phase t (n : ℝ)) -
      (if ψ = 1 then mainPhasePrimitive t (N : ℝ) else 0)‖ ≤
      primTwistedConst * Real.sqrt ((N : ℝ) + 1) *
        (Real.log (4 * (d : ℝ) * (T + 2))) ^ 2 := by
  classical
  intro T
  let F : ℂ → ℂ := fun s =>
    -logDeriv ψ.LFunction s * unitPerronKernel (N : ℝ) (s - (t : ℂ) * Complex.I)
  let L : ℝ := Real.log (4 * (d : ℝ) * (T + 2))
  let D : ℝ := 10 / Real.log (23 / 22)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d from d.pos_of_neZero)
  have hT : 2 ≤ T := by
    dsimp only [T]
    have h1 : 0 ≤ 2 * |t| := by positivity
    have h2 : 0 ≤ ((N : ℝ) + 2) ^ 3 := by positivity
    linarith only [h1, h2]
  have htT : 2 * |t| ≤ T := by
    dsimp only [T]
    have h2 : 0 ≤ ((N : ℝ) + 2) ^ 3 := by positivity
    linarith only [h2]
  have hNT3 : ((N : ℝ) + 1) ^ 3 ≤ T := by
    have hle : ((N : ℝ) + 1) ^ 3 ≤ ((N : ℝ) + 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    dsimp only [T]
    linarith only [hle, abs_nonneg t]
  have hNT2 : ((N : ℝ) + 1) ^ 2 ≤ T := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith
    have hsq : ((N : ℝ) + 1) ^ 2 ≤ ((N : ℝ) + 1) ^ 3 := by nlinarith only [h1]
    exact hsq.trans hNT3
  have hLhalf : 1 / 2 ≤ L := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (show 2 ≤ 4 * (d : ℝ) * (T + 2) by nlinarith only [hd1, hT])
    dsimp only [L]
    linarith only [hh, Real.log_two_gt_d9]
  have hroot1 : 1 ≤ Real.sqrt ((N : ℝ) + 1) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((N : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  obtain ⟨hInt, hsharp⟩ := shifted_sharp_eq_right_integral ψ t N (by omega)
  obtain ⟨u, hu, v, hv, hsafe, hhor, hleft_ld⟩ := primitive_good_contour ψ hprim T hT hGRH
  have hu0 : u < 0 := by linarith only [hu.2, hT]
  have hv0 : 0 < v := by linarith only [hv.1, hT]
  have h1t := abs_le.mp (show |t| ≤ T / 2 by linarith only [htT])
  have hut : u ≤ t - T / 2 := by linarith only [hu.2, h1t.1]
  have hvt : t + T / 2 ≤ v := by linarith only [hv.1, h1t.2]
  have hW : ∀ s : ℂ, 0 < s.re →
      AnalyticAt ℂ (fun z => unitPerronKernel (N : ℝ) (z - (t : ℂ) * Complex.I)) s := by
    intro s hs
    have hshift : AnalyticAt ℂ (fun z : ℂ => z - (t : ℂ) * Complex.I) s := by fun_prop
    exact (unitPerronKernel_analyticAt hNpos (by simpa using hs)).comp hshift
  obtain ⟨Z, hZ, hrect⟩ := character_weighted_rectangle_of_GRH ψ
    (fun z => unitPerronKernel (N : ℝ) (z - (t : ℂ) * Complex.I)) hW
    (a := 1 / 4) (b := 2) (by norm_num) (by norm_num) (by norm_num) hu0 hv0 hGRH hsafe
  let W1 : ℂ := unitPerronKernel (N : ℝ) ((1 : ℂ) - (t : ℂ) * Complex.I)
  let S : ℝ := (120 / Real.log (23 / 22)) * Real.sqrt ((N : ℝ) + 1) * L ^ 2
  have hres : ‖rectangleBoundary (1 / 4) 2 u v F / (2 * Real.pi * Complex.I) -
      (if ψ = 1 then (W1 - 1 / 2) + 1 / 2 else 0)‖ ≤ S := by
    have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have hrect' : rectangleBoundary (1 / 4) 2 u v F =
        (2 * Real.pi * Complex.I) *
          ((if ψ = 1 then W1 else 0) -
            ∑ z ∈ Z, (analyticOrderNatAt ψ.LFunction z : ℂ) *
              unitPerronKernel (N : ℝ) (z - (t : ℂ) * Complex.I)) := by
      simpa only [F, W1] using hrect
    rw [hrect', mul_div_cancel_left₀ _ hc, sub_add_cancel, sub_sub_cancel_left, norm_neg]
    have hzs := shifted_unitPerronKernel_zero_sum ψ hprim hNpos hT htT Z hGRH (fun z hz => by
      obtain ⟨h₀, h₁, hlo, hhi, hzero⟩ := (hZ z).1 hz
      exact ⟨h₀, h₁, abs_le.mpr ⟨by linarith only [hu.1, hlo], by linarith only [hv.2, hhi]⟩, hzero⟩)
    apply hzs.trans_eq
    dsimp only [S, L]
    ring
  have htail := right_tail_bound ψ hN hT hut hvt hNT3 hInt
  let A_edge : ℝ := (10 * contourLogDerivBound) * Real.sqrt ((N : ℝ) + 1) * L ^ 2
  have hleft : ‖∫ y : ℝ in u..v, F (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ A_edge :=
    shifted_left_edge_bound ψ hN hT htT hu hv hleft_ld
  let B_edge : ℝ :=
    (4 * contourLogDerivBound * (8 + 3 * D)) * Real.sqrt ((N : ℝ) + 1) * L ^ 2
  have hbot : ‖∫ σ : ℝ in (1 / 4 : ℝ)..2, F ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤ B_edge := by
    have hut_abs : T / 2 ≤ |u - t| := by
      rw [abs_of_nonpos (by linarith only [hut, hT])]
      linarith only [hut]
    exact shifted_horizontal_edge_bound ψ hN hT hut_abs hNT2
      (fun s hs0 hs1 him => hhor s hs0 hs1 (Or.inl him))
  have htop : ‖∫ σ : ℝ in (1 / 4 : ℝ)..2, F ((σ : ℂ) + (v : ℂ) * Complex.I)‖ ≤ B_edge := by
    have hvt_abs : T / 2 ≤ |v - t| := by
      rw [abs_of_nonneg (by linarith only [hvt, hT])]
      linarith only [hvt]
    exact shifted_horizontal_edge_bound ψ hN hT hvt_abs hNT2
      (fun s hs0 hs1 him => hhor s hs0 hs1 (Or.inr him))
  have hmain := sharp_sum_error_of_rectangle F (ψ = 1) (x := W1 - 1 / 2) (a := 1 / 4) (b := 2)
    (u := u) (v := v) (S := S) (R := 8 * rightLineBound) (A := A_edge) (B := B_edge)
    (by simpa only [Complex.ofReal_ofNat] using hsharp) hres
    (by simpa only [Complex.ofReal_ofNat] using htail) hleft hbot htop
  have hW_diff :
      ‖(if ψ = 1 then W1 - 1 / 2 else 0) - (if ψ = 1 then mainPhasePrimitive t (N : ℝ) else 0)‖ ≤
        2 := by
    by_cases h1 : ψ = 1
    · rw [ite_eq_left h1, ite_eq_left h1]
      have hrearr : (W1 - 1 / 2) - mainPhasePrimitive t (N : ℝ) =
          (W1 - mainPhasePrimitive t (N : ℝ)) - 1 / 2 := by ring
      rw [hrearr]
      have h1' := unitPerronKernel_sub_mainPhasePrimitive_le hNpos t
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      have htri := norm_sub_le (W1 - mainPhasePrimitive t (N : ℝ)) (1 / 2 : ℂ)
      linarith only [htri, h1', hhalf]
    · rw [ite_eq_right h1, ite_eq_right h1, sub_self, norm_zero]
      norm_num
  have hcomb :
      ‖(∑ n ∈ Finset.range (N + 1),
          ψ (n : ZMod d) * (vonMangoldt n : ℂ) * phase t (n : ℝ)) -
        (if ψ = 1 then mainPhasePrimitive t (N : ℝ) else 0)‖ ≤
        S + 8 * rightLineBound + A_edge + 2 * B_edge + 3 := by
    have htri := norm_add_le
      ((∑ n ∈ Finset.range (N + 1),
          ψ (n : ZMod d) * (vonMangoldt n : ℂ) * phase t (n : ℝ)) -
        (if ψ = 1 then W1 - 1 / 2 else 0))
      ((if ψ = 1 then W1 - 1 / 2 else 0) -
        (if ψ = 1 then mainPhasePrimitive t (N : ℝ) else 0))
    rw [sub_add_sub_cancel] at htri
    linarith only [htri, hmain, hW_diff]
  have hLsq : 1 / 4 ≤ L ^ 2 := by nlinarith only [hLhalf]
  have h1_le : 1 ≤ 4 * Real.sqrt ((N : ℝ) + 1) * L ^ 2 := by
    have hmul := mul_le_mul hroot1 hLsq (by norm_num) (Real.sqrt_nonneg _)
    linarith only [hmul]
  have hR_le : 8 * rightLineBound ≤ 32 * rightLineBound * Real.sqrt ((N : ℝ) + 1) * L ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h1_le (show 0 ≤ 8 * rightLineBound by
      linarith only [rightLineBound_nonneg])
    linarith only [hmul]
  apply hcomb.trans
  have hsum_eq :
      S + 32 * rightLineBound * Real.sqrt ((N : ℝ) + 1) * L ^ 2 + A_edge + 2 * B_edge +
          12 * Real.sqrt ((N : ℝ) + 1) * L ^ 2 =
        primTwistedConst * Real.sqrt ((N : ℝ) + 1) * L ^ 2 := by
    dsimp only [S, A_edge, B_edge, D, primTwistedConst]
    ring
  linarith only [h1_le, hR_le, hsum_eq]

private theorem continuousOn_phase_div_log (t : ℝ) :
    ContinuousOn (fun y : ℝ => phase t y / (Real.log y : ℂ)) (Set.Ici (2 : ℝ)) := by
  have hlog : ContinuousOn Real.log (Set.Ici (2 : ℝ)) :=
    Real.continuousOn_log.mono (fun y hy => by
      simp only [Set.mem_Ici, Set.mem_compl_iff, Set.mem_singleton_iff] at hy ⊢
      linarith)
  have hnum : ContinuousOn (fun y : ℝ => phase t y) (Set.Ici (2 : ℝ)) := by
    unfold phase
    exact Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hlog)).mul
        continuousOn_const)
  have hden : ContinuousOn (fun y : ℝ => (Real.log y : ℂ)) (Set.Ici (2 : ℝ)) :=
    Complex.continuous_ofReal.comp_continuousOn hlog
  refine hnum.div hden fun y hy => ?_
  have hy1 : (1 : ℝ) < y := by simp only [Set.mem_Ici] at hy; linarith
  exact Complex.ofReal_ne_zero.mpr (Real.log_pos hy1).ne'

private theorem intervalIntegrable_phase_div_log (t : ℝ) {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IntervalIntegrable (fun y : ℝ => phase t y / (Real.log y : ℂ)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  refine (continuousOn_phase_div_log t).mono ?_
  intro y hy
  simp only [Set.mem_Ici]
  exact le_trans (le_min ha hb) hy.1

private theorem norm_integral_phase_div_log_le (t : ℝ) {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ‖∫ y : ℝ in a..b, phase t y / (Real.log y : ℂ)‖ ≤ (b - a) / Real.log 2 := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    ‖∫ y : ℝ in a..b, phase t y / (Real.log y : ℂ)‖
        ≤ (Real.log 2)⁻¹ * |b - a| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro y hy
      rw [Set.uIoc_of_le hab] at hy
      have hy2 : 2 ≤ y := le_trans ha hy.1.le
      have hlogy : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy2
      rw [norm_div, norm_phase, Complex.norm_of_nonneg (hlog2pos.le.trans hlogy), one_div]
      exact inv_anti₀ hlog2pos hlogy
    _ = (b - a) / Real.log 2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hab), div_eq_mul_inv, mul_comm]

private theorem mainPhasePrimitive_sum_sub_integral_le (t : ℝ) {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ‖(∑ n ∈ Finset.Icc (a + 1) b,
        (mainPhasePrimitive t (n : ℝ) - mainPhasePrimitive t ((n - 1 : ℕ) : ℝ)) *
          (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ)) -
      (∫ y : ℝ in (a : ℝ)..(b : ℝ), phase t y / (Real.log y : ℂ))‖ ≤
        (Real.log 2)⁻¹ := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  have hsplit : ∀ m : ℕ,
      (∫ y : ℝ in (a : ℝ)..((a + m : ℕ) : ℝ), phase t y / (Real.log y : ℂ)) =
        ∑ n ∈ Finset.Icc (a + 1) (a + m),
          ∫ y : ℝ in ((n - 1 : ℕ) : ℝ)..(n : ℝ), phase t y / (Real.log y : ℂ) := by
    intro m
    induction m with
    | zero =>
      have hemp : Finset.Icc (a + 1) a = ∅ := Finset.Icc_eq_empty (by omega)
      rw [add_zero, intervalIntegral.integral_same, hemp, Finset.sum_empty]
    | succ m ih =>
      have hIcc : Finset.Icc (a + 1) (a + (m + 1)) =
          insert (a + m + 1) (Finset.Icc (a + 1) (a + m)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : a + m + 1 ∉ Finset.Icc (a + 1) (a + m) := by
        simp only [Finset.mem_Icc]
        omega
      have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      have ham2 : (2 : ℝ) ≤ ((a + m : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ a + m by omega)
      have ham12 : (2 : ℝ) ≤ ((a + (m + 1) : ℕ) : ℝ) := by
        exact_mod_cast (show 2 ≤ a + (m + 1) by omega)
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_phase_div_log t ha2 ham2)
        (intervalIntegrable_phase_div_log t ham2 ham12)
      rw [← hadj, ih, hIcc, Finset.sum_insert hnotmem, add_comm]
      congr 1
  have hterm (n : ℕ) (hn : n ∈ Finset.Icc (a + 1) (a + k)) :
      ‖(mainPhasePrimitive t (n : ℝ) - mainPhasePrimitive t ((n - 1 : ℕ) : ℝ)) *
          (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) -
        (∫ y : ℝ in ((n - 1 : ℕ) : ℝ)..(n : ℝ), phase t y / (Real.log y : ℂ))‖ ≤
          (Real.log ((n - 1 : ℕ) : ℝ))⁻¹ - (Real.log (n : ℝ))⁻¹ := by
    have hnlo : a + 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn1_ge2 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n - 1 by omega)
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by linarith
    have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show n - 1 ≤ n by omega)
    have hstep1 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    have hM := mainPhasePrimitive_sub_eq_integral t hn1_pos hn1_le
    rw [hM, ← intervalIntegral.integral_mul_const]
    have hcont_phase : ContinuousOn (fun y : ℝ => phase t y * (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ))
        (Set.Ici (2 : ℝ)) := by
      have hlog : ContinuousOn Real.log (Set.Ici (2 : ℝ)) :=
        Real.continuousOn_log.mono (fun y hy => by
          simp only [Set.mem_Ici, Set.mem_compl_iff, Set.mem_singleton_iff] at hy ⊢
          linarith)
      have hnum : ContinuousOn (fun y : ℝ => phase t y) (Set.Ici (2 : ℝ)) := by
        unfold phase
        exact Complex.continuous_exp.comp_continuousOn
          ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hlog)).mul
            continuousOn_const)
      exact hnum.mul continuousOn_const
    have hint1 : IntervalIntegrable (fun y : ℝ => phase t y * (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ))
        volume ((n - 1 : ℕ) : ℝ) (n : ℝ) := by
      apply ContinuousOn.intervalIntegrable
      refine hcont_phase.mono ?_
      intro y hy
      simp only [Set.mem_Ici]
      exact le_trans (le_min hn1_ge2 (hn1_ge2.trans hn1_le)) hy.1
    have hint2 : IntervalIntegrable (fun y : ℝ => phase t y / (Real.log y : ℂ))
        volume ((n - 1 : ℕ) : ℝ) (n : ℝ) :=
      intervalIntegrable_phase_div_log t hn1_ge2 (hn1_ge2.trans hn1_le)
    rw [← intervalIntegral.integral_sub hint1 hint2]
    calc
      ‖∫ y : ℝ in ((n - 1 : ℕ) : ℝ)..(n : ℝ),
          (phase t y * (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) - phase t y / (Real.log y : ℂ))‖
          ≤ ((Real.log ((n - 1 : ℕ) : ℝ))⁻¹ - (Real.log (n : ℝ))⁻¹) *
              |(n : ℝ) - ((n - 1 : ℕ) : ℝ)| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro y hy
        rw [Set.uIoc_of_le hn1_le] at hy
        have hy_gt1 : (1 : ℝ) < y := by linarith [hy.1]
        have hlogn1_pos : 0 < Real.log ((n - 1 : ℕ) : ℝ) := Real.log_pos (by linarith)
        have hlogy_pos : 0 < Real.log y := Real.log_pos hy_gt1
        have hlogn1_le_logy : Real.log ((n - 1 : ℕ) : ℝ) ≤ Real.log y :=
          Real.log_le_log hn1_pos hy.1.le
        have hlogy_le_logn : Real.log y ≤ Real.log (n : ℝ) :=
          Real.log_le_log (hn1_pos.trans hy.1) hy.2
        have hinv_le1 : (Real.log (n : ℝ))⁻¹ ≤ (Real.log y)⁻¹ :=
          inv_anti₀ hlogy_pos hlogy_le_logn
        have hinv_le2 : (Real.log y)⁻¹ ≤ (Real.log ((n - 1 : ℕ) : ℝ))⁻¹ :=
          inv_anti₀ hlogn1_pos hlogn1_le_logy
        have hrew :
            phase t y * (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) - phase t y / (Real.log y : ℂ) =
              phase t y * ((((Real.log (n : ℝ))⁻¹ - (Real.log y)⁻¹ : ℝ) : ℂ)) := by
          rw [div_eq_mul_inv, Complex.ofReal_sub, ← Complex.ofReal_inv]
          ring
        rw [hrew, norm_mul, norm_phase, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr hinv_le1)]
        linarith
      _ = (Real.log ((n - 1 : ℕ) : ℝ))⁻¹ - (Real.log (n : ℝ))⁻¹ := by
        rw [hstep1, abs_one, mul_one]
  have htele : ∀ m : ℕ,
      ∑ n ∈ Finset.Icc (a + 1) (a + m),
        ((Real.log ((n - 1 : ℕ) : ℝ))⁻¹ - (Real.log (n : ℝ))⁻¹) =
        (Real.log (a : ℝ))⁻¹ - (Real.log ((a + m : ℕ) : ℝ))⁻¹ := by
    intro m
    induction m with
    | zero =>
      have hemp : Finset.Icc (a + 1) a = ∅ := Finset.Icc_eq_empty (by omega)
      rw [add_zero, hemp, Finset.sum_empty, sub_self]
    | succ m ih =>
      have hIcc : Finset.Icc (a + 1) (a + (m + 1)) =
          insert (a + m + 1) (Finset.Icc (a + 1) (a + m)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : a + m + 1 ∉ Finset.Icc (a + 1) (a + m) := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.sum_insert hnotmem, ih]
      have hsub1 : a + m + 1 - 1 = a + m := by omega
      have hadd1 : a + (m + 1) = a + m + 1 := by omega
      rw [hsub1, hadd1]
      ring
  have hloga_le : (Real.log (a : ℝ))⁻¹ ≤ (Real.log 2)⁻¹ :=
    inv_anti₀ hlog2pos (Real.log_le_log (by norm_num) (by exact_mod_cast ha))
  have hlogak_nn : 0 ≤ (Real.log ((a + k : ℕ) : ℝ))⁻¹ :=
    inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (show 1 ≤ a + k by omega)))
  rw [hsplit k, ← Finset.sum_sub_distrib]
  calc
    ‖∑ n ∈ Finset.Icc (a + 1) (a + k),
        ((mainPhasePrimitive t (n : ℝ) - mainPhasePrimitive t ((n - 1 : ℕ) : ℝ)) *
            (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) -
          (∫ y : ℝ in ((n - 1 : ℕ) : ℝ)..(n : ℝ), phase t y / (Real.log y : ℂ)))‖
        ≤ ∑ n ∈ Finset.Icc (a + 1) (a + k),
            ‖(mainPhasePrimitive t (n : ℝ) - mainPhasePrimitive t ((n - 1 : ℕ) : ℝ)) *
                (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) -
              (∫ y : ℝ in ((n - 1 : ℕ) : ℝ)..(n : ℝ), phase t y / (Real.log y : ℂ))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc (a + 1) (a + k),
          ((Real.log ((n - 1 : ℕ) : ℝ))⁻¹ - (Real.log (n : ℝ))⁻¹) :=
      Finset.sum_le_sum hterm
    _ = (Real.log (a : ℝ))⁻¹ - (Real.log ((a + k : ℕ) : ℝ))⁻¹ := htele k
    _ ≤ (Real.log 2)⁻¹ := by linarith

private theorem integral_floor_sub_integral_le (t : ℝ) {l u : ℝ} (hl : 2 ≤ l) (hlu : l ≤ u) :
    ‖(∫ y : ℝ in (⌊l⌋₊ : ℝ)..(⌊u⌋₊ : ℝ), phase t y / (Real.log y : ℂ)) -
      (∫ y : ℝ in Set.Ioc l u, phase t y / (Real.log y : ℂ))‖ ≤
        2 / Real.log 2 := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfl_ge2 : (2 : ℝ) ≤ (⌊l⌋₊ : ℝ) := by
    exact_mod_cast (Nat.le_floor (show (2 : ℝ) ≤ l by linarith))
  have hfu_ge2 : (2 : ℝ) ≤ (⌊u⌋₊ : ℝ) := by
    exact_mod_cast (Nat.le_floor (show (2 : ℝ) ≤ u by linarith))
  have hfl_le : (⌊l⌋₊ : ℝ) ≤ l := Nat.floor_le (by linarith)
  have hfu_le : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le (by linarith)
  have hl_lt : l < (⌊l⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one l
  have hu_lt : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
  rw [← intervalIntegral.integral_of_le hlu]
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_phase_div_log t hfl_ge2 hl)
    (intervalIntegrable_phase_div_log t hl hfu_ge2)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_phase_div_log t hl hfu_ge2)
    (intervalIntegrable_phase_div_log t hfu_ge2 (hl.trans hlu))
  have hdiff :
      (∫ y : ℝ in (⌊l⌋₊ : ℝ)..(⌊u⌋₊ : ℝ), phase t y / (Real.log y : ℂ)) -
        (∫ y : ℝ in l..u, phase t y / (Real.log y : ℂ)) =
      (∫ y : ℝ in (⌊l⌋₊ : ℝ)..l, phase t y / (Real.log y : ℂ)) -
        (∫ y : ℝ in (⌊u⌋₊ : ℝ)..u, phase t y / (Real.log y : ℂ)) := by
    rw [← h1, ← h2]
    ring
  rw [hdiff]
  have hb1 := norm_integral_phase_div_log_le t hfl_ge2 hfl_le
  have hb2 := norm_integral_phase_div_log_le t hfu_ge2 hfu_le
  have hdiv1 : (l - (⌊l⌋₊ : ℝ)) / Real.log 2 ≤ 1 / Real.log 2 :=
    div_le_div_of_nonneg_right (by linarith) hlog2pos.le
  have hdiv2 : (u - (⌊u⌋₊ : ℝ)) / Real.log 2 ≤ 1 / Real.log 2 :=
    div_le_div_of_nonneg_right (by linarith) hlog2pos.le
  calc
    ‖(∫ y : ℝ in (⌊l⌋₊ : ℝ)..l, phase t y / (Real.log y : ℂ)) -
        (∫ y : ℝ in (⌊u⌋₊ : ℝ)..u, phase t y / (Real.log y : ℂ))‖
        ≤ ‖∫ y : ℝ in (⌊l⌋₊ : ℝ)..l, phase t y / (Real.log y : ℂ)‖ +
          ‖∫ y : ℝ in (⌊u⌋₊ : ℝ)..u, phase t y / (Real.log y : ℂ)‖ := norm_sub_le _ _
    _ ≤ 1 / Real.log 2 + 1 / Real.log 2 := add_le_add (hb1.trans hdiv1) (hb2.trans hdiv2)
    _ = 2 / Real.log 2 := by ring

private theorem character_twisted_vonMangoldt_bound
    (hGRH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1 / 2)
    {X Y t : ℝ} {q m : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hX : 2 ≤ X) (hY : 2 ≤ Y) (hYX : Y ≤ 2 * X) (hqX : (q : ℝ) ≤ X) (ht : |t| ≤ 8 * X ^ 3)
    (hm1 : 1 ≤ m) (hmY : (m : ℝ) ≤ 2 * Y) :
    ‖(∑ n ∈ Finset.range (m + 1),
        χ (n : ZMod q) * (vonMangoldt n : ℂ) * phase t (n : ℝ)) -
      (if χ = 1 then mainPhasePrimitive t (m : ℝ) else 0)‖ ≤
      (200 * primTwistedConst + 2 / Real.log 2) * Real.sqrt Y * (1 + Real.log (2 * X)) ^ 2 := by
  classical
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hXpos : (0 : ℝ) < X := by linarith
  have hsqrtY_ge1 : 1 ≤ Real.sqrt Y := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  let LX : ℝ := 1 + Real.log (2 * X)
  have hlog2X_nn : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hLX_pos : 0 < LX := by dsimp only [LX]; linarith
  have hm_4X : (m : ℝ) ≤ 4 * X := hmY.trans (by linarith)
  let d := χ.conductor
  let ψ := χ.primitiveCharacter
  let : NeZero d := ⟨χ.conductor_ne_zero⟩
  have hd_pos : 0 < d := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hd_le_q : d ≤ q := Nat.le_of_dvd hq_pos χ.conductor_dvd_level
  have hd_le_X : (d : ℝ) ≤ X := (Nat.cast_le.mpr hd_le_q).trans hqX
  have hψ_iff : ψ = 1 ↔ χ = 1 := by
    conv_rhs => rw [← χ.changeLevel_primitiveCharacter]
    exact (DirichletCharacter.changeLevel_eq_one_iff χ.conductor_dvd_level).symm
  have hprim := primitive_twisted_vonMangoldt_bound ψ
    χ.primitiveCharacter_isPrimitive hm1 t (fun z h0 h1 hL => hGRH d ψ z h0 h1 hL)
  have hM_eq :
      (if ψ = 1 then mainPhasePrimitive t (m : ℝ) else 0) =
        (if χ = 1 then mainPhasePrimitive t (m : ℝ) else 0) := by
    by_cases h1 : ψ = 1
    · rw [ite_eq_left h1, ite_eq_left (hψ_iff.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hψ_iff.mpr h))]
  rw [hM_eq] at hprim
  have hsqrt_m : Real.sqrt ((m : ℝ) + 1) ≤ 2 * Real.sqrt Y := by
    have hm4Y : (m : ℝ) + 1 ≤ 4 * Y := by linarith
    calc
      Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt (4 * Y) := Real.sqrt_le_sqrt hm4Y
      _ = Real.sqrt 4 * Real.sqrt Y := Real.sqrt_mul (by norm_num) Y
      _ = 2 * Real.sqrt Y := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlog_arg :
      Real.log (4 * (d : ℝ) * ((2 * |t| + ((m : ℝ) + 2) ^ 3 + 2) + 2)) ≤ 10 * LX := by
    have hm2 : (m : ℝ) + 2 ≤ 5 * X := by linarith
    have hcube : ((m : ℝ) + 2) ^ 3 ≤ 125 * X ^ 3 := by
      have h1 := pow_le_pow_left₀ (by positivity) hm2 3
      linarith [show (5 * X) ^ 3 = 125 * X ^ 3 by ring]
    have h4X3 : (4 : ℝ) ≤ X ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hX 3
      norm_num at this
      linarith
    have hinner : (2 * |t| + ((m : ℝ) + 2) ^ 3 + 2) + 2 ≤ 142 * X ^ 3 := by linarith
    have hX4_le : X ^ 4 ≤ X ^ 10 := by
      have h1 : (1 : ℝ) ≤ X := by linarith
      exact pow_le_pow_right₀ h1 (by norm_num)
    have hprod : 4 * (d : ℝ) * ((2 * |t| + ((m : ℝ) + 2) ^ 3 + 2) + 2) ≤ (2 * X) ^ 10 := by
      calc
        4 * (d : ℝ) * ((2 * |t| + ((m : ℝ) + 2) ^ 3 + 2) + 2)
            ≤ 4 * X * (142 * X ^ 3) := by
          apply mul_le_mul
          · linarith
          · exact hinner
          · positivity
          · positivity
        _ = 568 * X ^ 4 := by ring
        _ ≤ 1024 * X ^ 10 := by nlinarith [pow_nonneg hXpos.le 4]
        _ = (2 * X) ^ 10 := by ring
    have hargpos : 0 < 4 * (d : ℝ) * ((2 * |t| + ((m : ℝ) + 2) ^ 3 + 2) + 2) := by
      have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      positivity
    calc
      Real.log (4 * (d : ℝ) * ((2 * |t| + ((m : ℝ) + 2) ^ 3 + 2) + 2))
          ≤ Real.log ((2 * X) ^ 10) := Real.log_le_log hargpos hprod
      _ = 10 * Real.log (2 * X) := by rw [Real.log_pow]; norm_num
      _ ≤ 10 * LX := by dsimp only [LX]; linarith
  have hlog_nn : 0 ≤ Real.log (4 * (d : ℝ) * ((2 * |t| + ((m : ℝ) + 2) ^ 3 + 2) + 2)) := by
    apply Real.log_nonneg
    have hd1' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    have h0 : 0 ≤ 2 * |t| + ((m : ℝ) + 2) ^ 3 := by positivity
    nlinarith
  have hprim_bound :
      ‖(∑ n ∈ Finset.range (m + 1),
          ψ (n : ZMod d) * (vonMangoldt n : ℂ) * phase t (n : ℝ)) -
        (if χ = 1 then mainPhasePrimitive t (m : ℝ) else 0)‖ ≤
        (200 * primTwistedConst) * Real.sqrt Y * LX ^ 2 := by
    apply hprim.trans
    have hsq :
        (Real.log (4 * (d : ℝ) * ((2 * |t| + ((m : ℝ) + 2) ^ 3 + 2) + 2))) ^ 2 ≤
          (10 * LX) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hlog_arg 2
    calc
      primTwistedConst * Real.sqrt ((m : ℝ) + 1) *
          (Real.log (4 * (d : ℝ) * ((2 * |t| + ((m : ℝ) + 2) ^ 3 + 2) + 2))) ^ 2
          ≤ primTwistedConst * (2 * Real.sqrt Y) * (10 * LX) ^ 2 := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hsqrt_m primTwistedConst_pos.le
        · exact hsq
        · positivity
        · positivity [primTwistedConst_pos]
      _ = (200 * primTwistedConst) * Real.sqrt Y * LX ^ 2 := by ring
  have hchg := changeLevel_phase_twisted_sum_sub_le
    χ.conductor_dvd_level hq_pos ψ t m hm1
  rw [χ.changeLevel_primitiveCharacter] at hchg
  have hlogq : Real.log (q : ℝ) ≤ LX := by
    have h1 : Real.log (q : ℝ) ≤ Real.log (2 * X) :=
      Real.log_le_log (by exact_mod_cast hq_pos) (by linarith)
    dsimp only [LX]
    linarith
  have hlogm : Real.log (m : ℝ) ≤ 2 * LX := by
    have hm_sq : (m : ℝ) ≤ (2 * X) ^ 2 := by nlinarith
    have h1 : Real.log (m : ℝ) ≤ Real.log ((2 * X) ^ 2) :=
      Real.log_le_log (by exact_mod_cast hm1) hm_sq
    rw [Real.log_pow] at h1
    dsimp only [LX]
    norm_num at h1
    linarith
  have hchg_bound :
      (Real.log (q : ℝ) / Real.log 2) * Real.log (m : ℝ) ≤
        (2 / Real.log 2) * Real.sqrt Y * LX ^ 2 := by
    have h1 : (Real.log (q : ℝ) / Real.log 2) * Real.log (m : ℝ) ≤
        (LX / Real.log 2) * (2 * LX) := by
      apply mul_le_mul
      · exact div_le_div_of_nonneg_right hlogq hlog2pos.le
      · exact hlogm
      · exact Real.log_nonneg (by exact_mod_cast hm1)
      · positivity
    calc
      (Real.log (q : ℝ) / Real.log 2) * Real.log (m : ℝ)
          ≤ 1 * ((2 / Real.log 2) * LX ^ 2) := by
        linarith [show (LX / Real.log 2) * (2 * LX) = 1 * ((2 / Real.log 2) * LX ^ 2) by ring]
      _ ≤ Real.sqrt Y * ((2 / Real.log 2) * LX ^ 2) :=
        mul_le_mul_of_nonneg_right hsqrtY_ge1 (by positivity)
      _ = (2 / Real.log 2) * Real.sqrt Y * LX ^ 2 := by ring
  have htri := norm_add_le
    ((∑ n ∈ Finset.range (m + 1),
        χ (n : ZMod q) * (vonMangoldt n : ℂ) * phase t (n : ℝ)) -
      (∑ n ∈ Finset.range (m + 1),
        ψ (n : ZMod d) * (vonMangoldt n : ℂ) * phase t (n : ℝ)))
    ((∑ n ∈ Finset.range (m + 1),
        ψ (n : ZMod d) * (vonMangoldt n : ℂ) * phase t (n : ℝ)) -
      (if χ = 1 then mainPhasePrimitive t (m : ℝ) else 0))
  rw [sub_add_sub_cancel] at htri
  have htot := htri.trans (add_le_add (hchg.trans hchg_bound) hprim_bound)
  apply htot.trans_eq
  dsimp only [LX]
  ring

end StepWindowOwnedAlpogeWangSingleMellin

theorem Conjectures.Goldbach.StepWindowOwnedGrhSingleMellinMainTerm : (by
  classical
  exact
    let phase := fun (t y : ℝ) => Complex.exp (((-t*Real.log y : ℝ) : ℂ)*Complex.I)
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2) →
    ∃ C : ℝ, 0 < C ∧
      ∀ (X Y l u t : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        2 ≤ X → 2 ≤ Y → Y ≤ 2*X → Y ≤ l → l ≤ u → u ≤ 2*Y →
        (q : ℝ) ≤ X → |t| ≤ 8*X^3 →
        let P := (Finset.Ioc ⌊l⌋₊ ⌊u⌋₊).filter Nat.Prime
        let model := if χ = 1 then
          ∫ y in Set.Ioc l u, phase t y / (Real.log y : ℂ)
        else 0
        ‖(∑ p ∈ P, χ (p : ZMod q)*phase t (p : ℝ)) - model‖ ≤
          C * Real.sqrt Y * (1+Real.log (2*X))^3) := by
  classical
  intro phase hGRH
  let K₁ : ℝ := 200 * StepWindowOwnedAlpogeWangSingleMellin.primTwistedConst + 2 / Real.log 2
  let K_tot : ℝ := (2 / Real.log 2) * K₁ + 2 * Real.sqrt 2 / Real.log 2 + 3 / Real.log 2
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK₁ : 0 < K₁ := by
    dsimp only [K₁]
    positivity [StepWindowOwnedAlpogeWangSingleMellin.primTwistedConst_pos]
  have hKtot : 0 < K_tot := by
    dsimp only [K_tot]
    positivity
  refine ⟨K_tot, hKtot, ?_⟩
  intro X Y l u t q _ χ hX hY hYX hYl hlu huY hqX ht P model
  have hl2 : (2 : ℝ) ≤ l := by linarith
  let LX : ℝ := 1 + Real.log (2 * X)
  have hlog2X_nn : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hLX_ge1 : 1 ≤ LX := by dsimp only [LX]; linarith
  have hLX_pos : 0 < LX := by linarith
  have hLX_le_sq : LX ≤ LX ^ 2 := by nlinarith
  have hLX_sq_le_cube : LX ^ 2 ≤ LX ^ 3 := by nlinarith
  have h1_le_LX2 : 1 ≤ LX ^ 2 := by nlinarith
  have hsqrtY_ge1 : 1 ≤ Real.sqrt Y := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrtY_pos : 0 < Real.sqrt Y := by linarith
  have h1_le_rhs : 1 ≤ Real.sqrt Y * LX ^ 2 :=
    one_le_mul_of_one_le_of_one_le hsqrtY_ge1 h1_le_LX2
  have hphase_eq : ∀ y, phase t y = StepWindowOwnedAlpogeWangSingleMellin.phase t y := fun _ => rfl
  let lo : ℕ := ⌊l⌋₊ + 1
  let hi : ℕ := ⌊u⌋₊
  have hfl_ge2 : 2 ≤ ⌊l⌋₊ := Nat.le_floor hl2
  have hfl_le_fu : ⌊l⌋₊ ≤ ⌊u⌋₊ := Nat.floor_mono hlu
  have hP_eq : P = (Finset.Icc lo hi).filter Nat.Prime := by
    dsimp only [P, lo, hi]
    congr 1
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  by_cases hlt : hi < lo
  · have hfl_eq_fu : ⌊l⌋₊ = ⌊u⌋₊ := by omega
    have hemp : P = ∅ := by
      rw [hP_eq, Finset.Icc_eq_empty (by omega), Finset.filter_empty]
    rw [hemp, Finset.sum_empty, zero_sub, norm_neg]
    by_cases hχ : χ = 1
    · have hmod : model = ∫ y in Set.Ioc l u, StepWindowOwnedAlpogeWangSingleMellin.phase t y / (Real.log y : ℂ) := by
        simp [model, hχ, hphase_eq]
      rw [hmod]
      have hfloor := StepWindowOwnedAlpogeWangSingleMellin.integral_floor_sub_integral_le t hl2 hlu
      rw [hfl_eq_fu, intervalIntegral.integral_same, zero_sub, norm_neg] at hfloor
      have h3 : 2 / Real.log 2 ≤ K_tot := by
        dsimp only [K_tot]
        have h1' : 0 ≤ (2 / Real.log 2) * K₁ := by positivity
        have h2' : 0 ≤ 2 * Real.sqrt 2 / Real.log 2 := by positivity
        have h3' : 2 / Real.log 2 ≤ 3 / Real.log 2 :=
          div_le_div_of_nonneg_right (by norm_num) hlog2pos.le
        linarith
      calc
        ‖∫ y in Set.Ioc l u, StepWindowOwnedAlpogeWangSingleMellin.phase t y / (Real.log y : ℂ)‖
            ≤ 2 / Real.log 2 := hfloor
        _ ≤ K_tot := h3
        _ = K_tot * 1 := by ring
        _ ≤ K_tot * (Real.sqrt Y * LX ^ 2) := mul_le_mul_of_nonneg_left h1_le_rhs hKtot.le
        _ = K_tot * Real.sqrt Y * LX ^ 2 := by ring
        _ ≤ K_tot * Real.sqrt Y * LX ^ 3 :=
          mul_le_mul_of_nonneg_left hLX_sq_le_cube (by positivity)
    · simp only [model, ite_eq_right hχ, norm_zero]
      positivity
  have hle : lo ≤ hi := Nat.le_of_not_lt hlt
  have hlo2 : 2 ≤ lo := by omega
  have hhi_pos : 0 < hi := by omega
  have hhi_real : (hi : ℝ) ≤ 2 * Y := (Nat.floor_le (by linarith)).trans huY
  have hhi_4X : (hi : ℝ) ≤ 4 * X := hhi_real.trans (by linarith)
  let c (n : ℕ) : ℂ :=
    χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) *
      StepWindowOwnedAlpogeWangSingleMellin.phase t (n : ℝ)
  let M (m : ℕ) : ℂ :=
    if χ = 1 then StepWindowOwnedAlpogeWangSingleMellin.mainPhasePrimitive t (m : ℝ) else 0
  let S (m : ℕ) : ℂ := (∑ n ∈ Finset.range (m + 1), c n) - M m
  have hB : ∀ m ∈ Finset.Icc (lo - 1) hi, ‖S m‖ ≤ K₁ * Real.sqrt Y * LX ^ 2 := by
    intro m hm
    obtain ⟨hm1, hmhi⟩ := Finset.mem_Icc.mp hm
    have hm_pos : 1 ≤ m := by omega
    have hm_real : (m : ℝ) ≤ 2 * Y := (Nat.cast_le.mpr hmhi).trans hhi_real
    exact StepWindowOwnedAlpogeWangSingleMellin.character_twisted_vonMangoldt_bound hGRH χ
      hX hY hYX hqX ht hm_pos hm_real
  have hAbel := StepWindowOwnedAlpogeWangSingleMellin.abel_summation_inv_log_of_diff S hlo2 hle (by positivity) hB
  have hS_diff : ∀ n ∈ Finset.Icc lo hi,
      S n - S (n - 1) = c n - (M n - M (n - 1)) := by
    intro n hn
    have hn1 : 1 ≤ n := by
      have := (Finset.mem_Icc.mp hn).1
      omega
    have hsub : n - 1 + 1 = n := by omega
    dsimp only [S]
    rw [Finset.sum_range_succ, hsub]
    ring
  have hAbel_split :
      (∑ n ∈ Finset.Icc lo hi, c n * (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ)) -
        (∑ n ∈ Finset.Icc lo hi, (M n - M (n - 1)) * (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ)) =
        ∑ n ∈ Finset.Icc lo hi, (S n - S (n - 1)) * (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    rw [hS_diff n hn]
    ring
  have hAbel_eq :
      ∑ n ∈ Finset.Icc lo hi,
        (χ (n : ZMod q) * StepWindowOwnedAlpogeWangSingleMellin.phase t (n : ℝ)) *
          ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ) =
        ∑ n ∈ Finset.Icc lo hi, c n * (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) := by
    apply Finset.sum_congr rfl
    intro n _
    dsimp only [c]
    rw [Complex.ofReal_div, Complex.ofReal_inv, div_eq_mul_inv]
    ring
  have hPP := StepWindowOwnedAlpogeWangSingleMellin.prime_sum_sub_vonMangoldt_div_log_le
    (fun n => χ (n : ZMod q) * StepWindowOwnedAlpogeWangSingleMellin.phase t (n : ℝ))
    (fun n => by rw [norm_mul, StepWindowOwnedAlpogeWangSingleMellin.norm_phase, mul_one]; exact χ.norm_le_one _)
    hlo2 hle
  have hPP_bound :
      Real.sqrt (hi : ℝ) * (Real.log (hi : ℝ) / Real.log 2) ≤
        (2 * Real.sqrt 2 / Real.log 2) * Real.sqrt Y * LX ^ 2 := by
    have hsqrt_hi : Real.sqrt (hi : ℝ) ≤ Real.sqrt 2 * Real.sqrt Y := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt hhi_real
    have hlog_hi : Real.log (hi : ℝ) ≤ 2 * LX ^ 2 := by
      have hhi_sq : (hi : ℝ) ≤ (2 * X) ^ 2 := by nlinarith only [hhi_4X, hX]
      have hhi_posR : (0 : ℝ) < (hi : ℝ) := Nat.cast_pos.mpr hhi_pos
      have h1 : Real.log (hi : ℝ) ≤ Real.log ((2 * X) ^ 2) :=
        Real.log_le_log hhi_posR hhi_sq
      rw [Real.log_pow] at h1
      norm_num at h1
      have h2 : Real.log (hi : ℝ) ≤ 2 * LX := by dsimp only [LX]; linarith only [h1]
      linarith only [h2, hLX_le_sq]
    have h1 : Real.log (hi : ℝ) / Real.log 2 ≤ 2 * LX ^ 2 / Real.log 2 :=
      div_le_div_of_nonneg_right hlog_hi hlog2pos.le
    calc
      Real.sqrt (hi : ℝ) * (Real.log (hi : ℝ) / Real.log 2)
          ≤ (Real.sqrt 2 * Real.sqrt Y) * (2 * LX ^ 2 / Real.log 2) := by
        apply mul_le_mul hsqrt_hi h1
        · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ hi by omega))) hlog2pos.le
        · positivity
      _ = (2 * Real.sqrt 2 / Real.log 2) * Real.sqrt Y * LX ^ 2 := by ring
  have hModel_diff :
      ‖(∑ n ∈ Finset.Icc lo hi, (M n - M (n - 1)) * (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ)) - model‖ ≤
        (3 / Real.log 2) * Real.sqrt Y * LX ^ 2 := by
    by_cases hχ : χ = 1
    · have hMsum :
          ∑ n ∈ Finset.Icc lo hi, (M n - M (n - 1)) * (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) =
            ∑ n ∈ Finset.Icc (⌊l⌋₊ + 1) ⌊u⌋₊,
              (StepWindowOwnedAlpogeWangSingleMellin.mainPhasePrimitive t (n : ℝ) -
                StepWindowOwnedAlpogeWangSingleMellin.mainPhasePrimitive t ((n - 1 : ℕ) : ℝ)) *
                (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) := by
        dsimp only [M, lo, hi]
        simp only [ite_eq_left hχ]
      have hmod :
          model = ∫ y in Set.Ioc l u, StepWindowOwnedAlpogeWangSingleMellin.phase t y / (Real.log y : ℂ) := by
        simp [model, hχ, hphase_eq]
      rw [hMsum, hmod]
      have hstep1 := StepWindowOwnedAlpogeWangSingleMellin.mainPhasePrimitive_sum_sub_integral_le t hfl_ge2 hfl_le_fu
      have hstep2 := StepWindowOwnedAlpogeWangSingleMellin.integral_floor_sub_integral_le t hl2 hlu
      have htri := norm_add_le
        ((∑ n ∈ Finset.Icc (⌊l⌋₊ + 1) ⌊u⌋₊,
            (StepWindowOwnedAlpogeWangSingleMellin.mainPhasePrimitive t (n : ℝ) -
              StepWindowOwnedAlpogeWangSingleMellin.mainPhasePrimitive t ((n - 1 : ℕ) : ℝ)) *
              (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ)) -
          (∫ y : ℝ in (⌊l⌋₊ : ℝ)..(⌊u⌋₊ : ℝ),
            StepWindowOwnedAlpogeWangSingleMellin.phase t y / (Real.log y : ℂ)))
        ((∫ y : ℝ in (⌊l⌋₊ : ℝ)..(⌊u⌋₊ : ℝ),
            StepWindowOwnedAlpogeWangSingleMellin.phase t y / (Real.log y : ℂ)) -
          (∫ y in Set.Ioc l u, StepWindowOwnedAlpogeWangSingleMellin.phase t y / (Real.log y : ℂ)))
      rw [sub_add_sub_cancel] at htri
      have h3 : (Real.log 2)⁻¹ + 2 / Real.log 2 = 3 / Real.log 2 := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        ring
      calc
        ‖(∑ n ∈ Finset.Icc (⌊l⌋₊ + 1) ⌊u⌋₊,
            (StepWindowOwnedAlpogeWangSingleMellin.mainPhasePrimitive t (n : ℝ) -
              StepWindowOwnedAlpogeWangSingleMellin.mainPhasePrimitive t ((n - 1 : ℕ) : ℝ)) *
              (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ)) -
          (∫ y in Set.Ioc l u, StepWindowOwnedAlpogeWangSingleMellin.phase t y / (Real.log y : ℂ))‖
            ≤ 3 / Real.log 2 := by linarith only [htri, hstep1, hstep2, h3]
        _ = (3 / Real.log 2) * 1 := by ring
        _ ≤ (3 / Real.log 2) * (Real.sqrt Y * LX ^ 2) :=
          mul_le_mul_of_nonneg_left h1_le_rhs (by positivity)
        _ = (3 / Real.log 2) * Real.sqrt Y * LX ^ 2 := by ring
    · have hMzero :
          ∑ n ∈ Finset.Icc lo hi, (M n - M (n - 1)) * (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) = 0 := by
        simp [M, hχ]
      have hmod : model = 0 := by simp [model, hχ]
      rw [hMzero, hmod, sub_self, norm_zero]
      positivity
  have hsum_eq :
      (∑ p ∈ P, χ (p : ZMod q) * phase t (p : ℝ)) =
        ∑ p ∈ (Finset.Icc lo hi).filter Nat.Prime,
          χ (p : ZMod q) * StepWindowOwnedAlpogeWangSingleMellin.phase t (p : ℝ) := by
    rw [hP_eq]
    rfl
  rw [hsum_eq]
  have htri1 := norm_add_le
    ((∑ p ∈ (Finset.Icc lo hi).filter Nat.Prime,
        χ (p : ZMod q) * StepWindowOwnedAlpogeWangSingleMellin.phase t (p : ℝ)) -
      (∑ n ∈ Finset.Icc lo hi, c n * (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ)))
    ((∑ n ∈ Finset.Icc lo hi, c n * (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ)) -
      (∑ n ∈ Finset.Icc lo hi, (M n - M (n - 1)) * (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ)))
  rw [sub_add_sub_cancel] at htri1
  have htri2 := norm_add_le
    ((∑ p ∈ (Finset.Icc lo hi).filter Nat.Prime,
        χ (p : ZMod q) * StepWindowOwnedAlpogeWangSingleMellin.phase t (p : ℝ)) -
      (∑ n ∈ Finset.Icc lo hi, (M n - M (n - 1)) * (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ)))
    ((∑ n ∈ Finset.Icc lo hi, (M n - M (n - 1)) * (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ)) - model)
  rw [sub_add_sub_cancel] at htri2
  have hA12 := hPP.trans hPP_bound
  rw [hAbel_eq] at hA12
  rw [hAbel_split] at htri1
  have hsq_bound :
      ‖(∑ p ∈ (Finset.Icc lo hi).filter Nat.Prime,
          χ (p : ZMod q) * StepWindowOwnedAlpogeWangSingleMellin.phase t (p : ℝ)) - model‖ ≤
        K_tot * Real.sqrt Y * LX ^ 2 := by
    have hsum_K :
        (2 * Real.sqrt 2 / Real.log 2) * Real.sqrt Y * LX ^ 2 +
            (2 / Real.log 2) * (K₁ * Real.sqrt Y * LX ^ 2) +
            (3 / Real.log 2) * Real.sqrt Y * LX ^ 2 =
          K_tot * Real.sqrt Y * LX ^ 2 := by
      dsimp only [K_tot]
      ring
    linarith only [htri1, htri2, hA12, hAbel, hModel_diff, hsum_K]
  calc
    ‖(∑ p ∈ (Finset.Icc lo hi).filter Nat.Prime,
        χ (p : ZMod q) * StepWindowOwnedAlpogeWangSingleMellin.phase t (p : ℝ)) - model‖
        ≤ K_tot * Real.sqrt Y * LX ^ 2 := hsq_bound
    _ ≤ K_tot * Real.sqrt Y * LX ^ 3 :=
      mul_le_mul_of_nonneg_left hLX_sq_le_cube (by positivity)
