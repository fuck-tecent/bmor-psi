import Main
import Conjectures.Goldbach.GmUnsmoothPsiAp
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai06

/-!
Discharges `ModFiveThetaInput` and `PrimeReciprocalInput` unconditionally from
GRH (`Main.LFunction_ne_zero_of_half_lt_re`) and the verified Goldbach modules
`GmUnsmoothPsiAp`, `ExplicitPsiSubTheta`, and `MertensAbelBridge`.
-/

namespace DyadicChowlaOai007
namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

private noncomputable def psiAP5 (x : ℝ) (a : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq 5 n a), ArithmeticFunction.vonMangoldt n

private noncomputable def thetaAP5 (x : ℝ) (a : ℕ) : ℝ :=
  ∑ p ∈ (Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ Nat.ModEq 5 p a), Real.log (p : ℝ)

private noncomputable def chebyshevThetaSum (x : ℝ) : ℝ :=
  ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ)

private lemma log_le_eight_rpow_eighth {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have h1 : Real.log (x ^ (1 / 8 : ℝ)) ≤ x ^ (1 / 8 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 _)
  rw [Real.log_rpow hx0] at h1
  linarith

private lemma psiAP5_error_le {x : ℝ} (hx : 100 ≤ x) {a : ℕ} (ha : Nat.Coprime a 5) :
    |psiAP5 x a - x / 4| ≤ 120 * x ^ (3 / 4 : ℝ) := by
  have hgm := Conjectures.Goldbach.GmUnsmoothPsiAp LFunction_ne_zero_of_half_lt_re
    x 5 a hx (by decide) ha
  have htot : Nat.totient 5 = 4 := by decide
  rw [htot] at hgm
  change |psiAP5 x a - x / ((4 : ℕ) : ℝ)| ≤ _ at hgm
  rw [show ((4 : ℕ) : ℝ) = (4 : ℝ) by norm_num] at hgm
  apply hgm.trans
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog8 : Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := log_le_eight_rpow_eighth hx1
  have hr1 : 1 ≤ x ^ (1 / 4 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hr8_le_4 : x ^ (1 / 8 : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hlog_sq : (Real.log x) ^ 2 ≤ 64 * x ^ (1 / 4 : ℝ) := by
    have hsq : (Real.log x) ^ 2 ≤ (8 * x ^ (1 / 8 : ℝ)) ^ 2 := by
      nlinarith [hlog_nn, hlog8]
    have hpow : (x ^ (1 / 8 : ℝ)) ^ 2 = x ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      congr 1
      norm_num
    nlinarith [hsq, hpow]
  have hlog5 : Real.log ((5 : ℕ) : ℝ) ≤ 5 := by
    have h5 : Real.log (5 : ℝ) ≤ (5 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    norm_num at h5 ⊢
    linarith
  have hlog5_nn : 0 ≤ Real.log ((5 : ℕ) : ℝ) :=
    Real.log_nonneg (by norm_num)
  have hpi1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hterm1 : (Real.log x) ^ 2 / (8 * Real.pi) ≤ 64 * x ^ (1 / 4 : ℝ) := by
    have hdiv : (Real.log x) ^ 2 / (8 * Real.pi) ≤ (Real.log x) ^ 2 / 1 :=
      div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one (by linarith)
    rw [div_one] at hdiv
    exact hdiv.trans hlog_sq
  have hterm2 : Real.log ((5 : ℕ) : ℝ) * Real.log x / (2 * Real.pi) ≤ 40 * x ^ (1 / 4 : ℝ) := by
    have hdiv : Real.log ((5 : ℕ) : ℝ) * Real.log x / (2 * Real.pi) ≤
        Real.log ((5 : ℕ) : ℝ) * Real.log x / 1 :=
      div_le_div_of_nonneg_left (mul_nonneg hlog5_nn hlog_nn) zero_lt_one (by linarith)
    rw [div_one] at hdiv
    have hmul : Real.log ((5 : ℕ) : ℝ) * Real.log x ≤ 5 * (8 * x ^ (1 / 4 : ℝ)) :=
      mul_le_mul hlog5 (hlog8.trans (by linarith)) hlog_nn (by norm_num)
    linarith
  have hterm3 : (3 / 4 : ℝ) * Real.log x ≤ 8 * x ^ (1 / 4 : ℝ) := by
    linarith [hlog8, hr8_le_4]
  have hterm4 : (1 / 2 : ℝ) * Real.log ((5 : ℕ) : ℝ) ≤ 8 * x ^ (1 / 4 : ℝ) := by
    have h4 : (1 / 2 : ℝ) * Real.log ((5 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * 5 :=
      mul_le_mul_of_nonneg_left hlog5 (by norm_num)
    linarith [h4, hr1]
  have hbr : (Real.log x) ^ 2 / (8 * Real.pi) +
      Real.log ((5 : ℕ) : ℝ) * Real.log x / (2 * Real.pi) +
      (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ((5 : ℕ) : ℝ) ≤
      120 * x ^ (1 / 4 : ℝ) := by
    linarith [hterm1, hterm2, hterm3, hterm4]
  calc
    Real.sqrt x * _ ≤ Real.sqrt x * (120 * x ^ (1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hbr (Real.sqrt_nonneg _)
    _ = 120 * (x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ)) := by
      rw [Real.sqrt_eq_rpow]
      ring
    _ = 120 * x ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hx0]
      congr 2
      norm_num

private lemma psiAP5_sub_thetaAP5_le {x : ℝ} (hx : 2 ≤ x) (a : ℕ) :
    0 ≤ psiAP5 x a - thetaAP5 x a ∧ psiAP5 x a - thetaAP5 x a ≤ 20 * x ^ (3 / 4 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have htheta_eq : thetaAP5 x a =
      ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n.Prime ∧ Nat.ModEq 5 n a),
        ArithmeticFunction.vonMangoldt n := by
    unfold thetaAP5
    apply sum_congr rfl
    intro p hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2.1]
  have hsplit : psiAP5 x a - thetaAP5 x a =
      ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬n.Prime ∧ Nat.ModEq 5 n a),
        ArithmeticFunction.vonMangoldt n := by
    rw [psiAP5, htheta_eq]
    have hdisj : Disjoint
        ((Icc 1 ⌊x⌋₊).filter (fun n => n.Prime ∧ Nat.ModEq 5 n a))
        ((Icc 1 ⌊x⌋₊).filter (fun n => ¬n.Prime ∧ Nat.ModEq 5 n a)) := by
      rw [disjoint_left]
      intro n h1 h2
      exact (mem_filter.mp h2).2.1 (mem_filter.mp h1).2.1
    have hunion :
        ((Icc 1 ⌊x⌋₊).filter (fun n => n.Prime ∧ Nat.ModEq 5 n a)) ∪
        ((Icc 1 ⌊x⌋₊).filter (fun n => ¬n.Prime ∧ Nat.ModEq 5 n a)) =
        (Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq 5 n a) := by
      ext n
      simp only [mem_union, mem_filter]
      tauto
    rw [← hunion, sum_union hdisj]
    ring
  have hnonneg : 0 ≤ psiAP5 x a - thetaAP5 x a := by
    rw [hsplit]
    exact sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hfull_theta :
      chebyshevThetaSum x =
      ∑ n ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt n := by
    unfold chebyshevThetaSum
    apply sum_congr rfl
    intro p hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2]
  have hfull_split :
      (∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) - chebyshevThetaSum x =
      ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬n.Prime), ArithmeticFunction.vonMangoldt n := by
    rw [hfull_theta]
    have hdisj : Disjoint ((Icc 1 ⌊x⌋₊).filter Nat.Prime)
        ((Icc 1 ⌊x⌋₊).filter (fun n => ¬n.Prime)) := by
      rw [disjoint_left]
      intro n h1 h2
      exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hunion : ((Icc 1 ⌊x⌋₊).filter Nat.Prime) ∪
        ((Icc 1 ⌊x⌋₊).filter (fun n => ¬n.Prime)) = Icc 1 ⌊x⌋₊ := by
      ext n
      simp only [mem_union, mem_filter]
      tauto
    nth_rw 1 [← hunion]
    rw [sum_union hdisj]
    ring
  have hle_full : psiAP5 x a - thetaAP5 x a ≤
      (∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) - chebyshevThetaSum x := by
    rw [hsplit, hfull_split]
    apply sum_le_sum_of_subset_of_nonneg
    · intro n hn
      exact mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.1⟩
    · intro _ _ _
      exact ArithmeticFunction.vonMangoldt_nonneg
  have hexp := (Conjectures.Goldbach.ExplicitPsiSubTheta x hx).2
  change (∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) - chebyshevThetaSum x ≤ _ at hexp
  have hlog4 : Real.log 4 ≤ 4 := by
    have h4 : Real.log (4 : ℝ) ≤ (4 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hsqrt_le : Real.sqrt x ≤ x ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hlog8 : Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := log_le_eight_rpow_eighth hx1
  have hcube : x ^ (1 / 3 : ℝ) * Real.log x ≤ 8 * x ^ (3 / 4 : ℝ) := by
    calc
      x ^ (1 / 3 : ℝ) * Real.log x ≤ x ^ (1 / 3 : ℝ) * (8 * x ^ (1 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog8 (Real.rpow_nonneg hx0.le _)
      _ = 8 * (x ^ (1 / 3 : ℝ) * x ^ (1 / 8 : ℝ)) := by ring
      _ = 8 * x ^ (11 / 24 : ℝ) := by
        rw [← Real.rpow_add hx0]
        congr 2
        norm_num
      _ ≤ 8 * x ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by norm_num)
  refine ⟨hnonneg, hle_full.trans (hexp.trans ?_)⟩
  have h1 : Real.log 4 * Real.sqrt x ≤ 4 * x ^ (3 / 4 : ℝ) :=
    mul_le_mul hlog4 hsqrt_le (Real.sqrt_nonneg _) (by norm_num)
  linarith

private lemma thetaAP5_error_le {x : ℝ} (hx : 100 ≤ x) {a : ℕ} (ha : Nat.Coprime a 5) :
    |thetaAP5 x a - x / 4| ≤ 140 * x ^ (3 / 4 : ℝ) := by
  have hpsi := psiAP5_error_le hx ha
  have hdiff := psiAP5_sub_thetaAP5_le (x := x) (by linarith) a
  have htri : |thetaAP5 x a - x / 4| ≤ |psiAP5 x a - x / 4| + |psiAP5 x a - thetaAP5 x a| := by
    have heq : thetaAP5 x a - x / 4 = (psiAP5 x a - x / 4) - (psiAP5 x a - thetaAP5 x a) := by ring
    rw [heq]
    exact abs_sub _ _
  rw [abs_of_nonneg hdiff.1] at htri
  linarith

private lemma modFiveTheta_true_eq (x : ℝ) :
    modFiveTheta true x = thetaAP5 x 1 := by
  rw [modFiveTheta_eq_sum]
  unfold modFivePrimesUpTo thetaAP5
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [mem_filter, mem_Icc, ModFivePrime, ite_true]
  simp only [Nat.ModEq]
  constructor
  · rintro ⟨⟨_, hp2⟩, hpr, hmod⟩
    exact ⟨⟨hpr.pos, hp2⟩, hpr, hmod⟩
  · rintro ⟨⟨_, hp2⟩, hpr, hmod⟩
    exact ⟨⟨Nat.zero_le p, hp2⟩, hpr, hmod⟩

private lemma modFiveTheta_false_eq (x : ℝ) :
    modFiveTheta false x =
      thetaAP5 x 2 + thetaAP5 x 3 + thetaAP5 x 4 +
        (if 5 ≤ ⌊x⌋₊ then Real.log (5 : ℝ) else 0) := by
  rw [modFiveTheta_eq_sum]
  let S2 := (Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ Nat.ModEq 5 p 2)
  let S3 := (Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ Nat.ModEq 5 p 3)
  let S4 := (Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ Nat.ModEq 5 p 4)
  let S5 := (Icc 1 ⌊x⌋₊).filter (fun p => p = 5)
  have hpart : modFivePrimesUpTo false x = ((S2 ∪ S3) ∪ S4) ∪ S5 := by
    ext p
    simp only [modFivePrimesUpTo, S2, S3, S4, S5, mem_union, mem_filter, mem_Icc,
      ModFivePrime, Bool.false_eq_true, ite_false]
    simp only [Nat.ModEq]
    constructor
    · rintro ⟨⟨_, hp2⟩, hpr, hne1⟩
      have hpos : 1 ≤ p := hpr.pos
      have hmod5 : p % 5 = 0 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
      rcases hmod5 with h0 | h2 | h3 | h4
      · right
        have hdvd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h0
        have hp5 : p = 5 := ((Nat.prime_dvd_prime_iff_eq (by decide) hpr).mp hdvd).symm
        exact ⟨⟨hpos, hp2⟩, hp5⟩
      · left; left; left; exact ⟨⟨hpos, hp2⟩, hpr, h2⟩
      · left; left; right; exact ⟨⟨hpos, hp2⟩, hpr, h3⟩
      · left; right; exact ⟨⟨hpos, hp2⟩, hpr, h4⟩
    · rintro (((⟨⟨_, hp2⟩, hpr, h2⟩ | ⟨⟨_, hp2⟩, hpr, h3⟩) | ⟨⟨_, hp2⟩, hpr, h4⟩) | ⟨⟨_, hp2⟩, rfl⟩)
      · exact ⟨⟨Nat.zero_le _, hp2⟩, hpr, by omega⟩
      · exact ⟨⟨Nat.zero_le _, hp2⟩, hpr, by omega⟩
      · exact ⟨⟨Nat.zero_le _, hp2⟩, hpr, by omega⟩
      · exact ⟨⟨Nat.zero_le _, hp2⟩, by decide, by decide⟩
  have hd23 : Disjoint S2 S3 := by
    rw [disjoint_left]; intro p h1 h2
    have a1 := (mem_filter.mp h1).2.2; have a2 := (mem_filter.mp h2).2.2
    change p % 5 = 2 at a1; change p % 5 = 3 at a2; omega
  have hd23_4 : Disjoint (S2 ∪ S3) S4 := by
    rw [disjoint_left]; intro p h1 h2
    have a2 := (mem_filter.mp h2).2.2; change p % 5 = 4 at a2
    rcases mem_union.mp h1 with h | h
    · have a1 := (mem_filter.mp h).2.2; change p % 5 = 2 at a1; omega
    · have a1 := (mem_filter.mp h).2.2; change p % 5 = 3 at a1; omega
  have hd234_5 : Disjoint ((S2 ∪ S3) ∪ S4) S5 := by
    rw [disjoint_left]; intro p h1 h2
    have hp5 : p = 5 := (mem_filter.mp h2).2
    subst hp5
    rcases mem_union.mp h1 with h12 | h4
    · rcases mem_union.mp h12 with h2' | h3'
      · exact absurd (mem_filter.mp h2').2.2 (by decide)
      · exact absurd (mem_filter.mp h3').2.2 (by decide)
    · exact absurd (mem_filter.mp h4).2.2 (by decide)
  have hS5 : (∑ p ∈ S5, Real.log (p : ℝ)) = if 5 ≤ ⌊x⌋₊ then Real.log (5 : ℝ) else 0 := by
    by_cases h5 : 5 ≤ ⌊x⌋₊
    · have hS5eq : S5 = {5} := by
        ext p
        simp only [S5, mem_filter, mem_Icc, mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨⟨by omega, h5⟩, rfl⟩
      rw [hS5eq, sum_singleton, ite_eq_left h5]
      norm_num
    · have hS5eq : S5 = ∅ := by
        ext p
        simp only [S5, mem_filter, mem_Icc, notMem_empty, iff_false]
        rintro ⟨⟨_, hp2⟩, rfl⟩
        exact h5 hp2
      rw [hS5eq, sum_empty, ite_eq_right h5]
  rw [hpart, sum_union hd234_5, sum_union hd23_4, sum_union hd23, hS5]
  rfl

private lemma modFiveTheta_rpow_error (one : Bool) {x : ℝ} (hx : 2 ≤ x) :
    |modFiveTheta one x - modFiveDensity one * x| ≤ 10000 * x ^ (3 / 4 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hr1 : 1 ≤ x ^ (3 / 4 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  by_cases h100 : 100 ≤ x
  · cases one
    · rw [modFiveTheta_false_eq]
      have hd : modFiveDensity false * x = x / 4 + x / 4 + x / 4 := by
        simp only [modFiveDensity, Bool.false_eq_true, ite_false]; ring
      rw [hd]
      have h2 := thetaAP5_error_le h100 (a := 2) (by decide)
      have h3 := thetaAP5_error_le h100 (a := 3) (by decide)
      have h4 := thetaAP5_error_le h100 (a := 4) (by decide)
      have h5 : |if 5 ≤ ⌊x⌋₊ then Real.log (5 : ℝ) else 0| ≤ 5 * x ^ (3 / 4 : ℝ) := by
        split_ifs
        · rw [abs_of_nonneg (Real.log_nonneg (by norm_num))]
          have hl5 : Real.log (5 : ℝ) ≤ 5 := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)]
          nlinarith
        · rw [abs_zero]
          positivity
      have heq : (thetaAP5 x 2 + thetaAP5 x 3 + thetaAP5 x 4 +
            (if 5 ≤ ⌊x⌋₊ then Real.log (5 : ℝ) else 0)) - (x / 4 + x / 4 + x / 4) =
          (thetaAP5 x 2 - x / 4) + (thetaAP5 x 3 - x / 4) + (thetaAP5 x 4 - x / 4) +
            (if 5 ≤ ⌊x⌋₊ then Real.log (5 : ℝ) else 0) := by ring
      rw [heq]
      have htri1 := abs_add_le
        ((thetaAP5 x 2 - x / 4) + (thetaAP5 x 3 - x / 4) + (thetaAP5 x 4 - x / 4))
        (if 5 ≤ ⌊x⌋₊ then Real.log (5 : ℝ) else 0)
      have htri2 := abs_add_le
        ((thetaAP5 x 2 - x / 4) + (thetaAP5 x 3 - x / 4))
        (thetaAP5 x 4 - x / 4)
      have htri3 := abs_add_le (thetaAP5 x 2 - x / 4) (thetaAP5 x 3 - x / 4)
      linarith
    · rw [modFiveTheta_true_eq]
      have hd : modFiveDensity true * x = x / 4 := by
        simp only [modFiveDensity, ite_true]; ring
      rw [hd]
      have h1 := thetaAP5_error_le h100 (a := 1) (by decide)
      linarith
  · push Not at h100
    have htheta_nn : 0 ≤ modFiveTheta one x := by
      rw [modFiveTheta_eq_sum]
      exact sum_nonneg fun p hp => Real.log_nonneg (by exact_mod_cast (modFivePrimesUpTo_prime hp).pos)
    have htheta_le : modFiveTheta one x ≤ 10000 := by
      rw [modFiveTheta_eq_sum]
      calc
        ∑ p ∈ modFivePrimesUpTo one x, Real.log (p : ℝ) ≤
            ∑ _p ∈ modFivePrimesUpTo one x, (100 : ℝ) := by
          apply sum_le_sum
          intro p hp
          have hple : (p : ℝ) ≤ x := modFivePrimesUpTo_le hx0.le hp
          have hpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (modFivePrimesUpTo_prime hp).pos
          linarith [Real.log_le_sub_one_of_pos hpos]
        _ = ((modFivePrimesUpTo one x).card : ℝ) * 100 := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ 100 * 100 := by
          have hsub : modFivePrimesUpTo one x ⊆ Icc 1 ⌊x⌋₊ := by
            intro p hp
            exact mem_Icc.mpr ⟨(modFivePrimesUpTo_prime hp).pos,
              (mem_Icc.mp (mem_filter.mp hp).1).2⟩
          have hcard : ((modFivePrimesUpTo one x).card : ℝ) ≤ x := by
            have hc : (modFivePrimesUpTo one x).card ≤ ⌊x⌋₊ := by
              have hle := card_le_card hsub
              rw [Nat.card_Icc] at hle
              omega
            exact (show ((modFivePrimesUpTo one x).card : ℝ) ≤ (⌊x⌋₊ : ℝ) by exact_mod_cast hc).trans
              (Nat.floor_le hx0.le)
          nlinarith
        _ = 10000 := by norm_num
    have hdens_nn : 0 ≤ modFiveDensity one * x := by
      cases one <;> simp only [modFiveDensity, Bool.false_eq_true, ite_true, ite_false] <;> positivity
    have hdens_le : modFiveDensity one * x ≤ 100 := by
      cases one <;> simp only [modFiveDensity, Bool.false_eq_true, ite_true, ite_false] <;> linarith
    have habs : |modFiveTheta one x - modFiveDensity one * x| ≤ 10000 := by
      rw [abs_le]
      constructor <;> linarith
    nlinarith

/-- Discharges `ModFiveThetaInput` from GRH + `GmUnsmoothPsiAp` + `ExplicitPsiSubTheta`. -/
theorem modFiveThetaInput_grh : ModFiveThetaInput := by
  refine ⟨1 / 4, 20000, by norm_num, by norm_num, fun one x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hsqrt : Real.sqrt (Real.log x) ≤ Real.log x + 1 := by
    have hsq := sq_nonneg (Real.sqrt (Real.log x) - 1)
    rw [sub_sq, Real.sq_sqrt hlog_nn] at hsq
    nlinarith [Real.sqrt_nonneg (Real.log x)]
  have hexp_le : Real.exp (-(1 / 4 : ℝ) * Real.log x - 1 / 4) ≤
      Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp_quarter : Real.exp (1 / 4 : ℝ) ≤ 2 := by
    have h1 : Real.exp (1 / 4 : ℝ) ^ 4 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    by_contra hgt
    push Not at hgt
    have hpow : (2 : ℝ) ^ 4 ≤ Real.exp (1 / 4 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hgt.le 4
    norm_num [h1] at hpow
    linarith
  have hrpow_le : x ^ (3 / 4 : ℝ) ≤ 2 * x * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x)) := by
    have hmul : x ^ (3 / 4 : ℝ) = Real.exp (1 / 4 : ℝ) * x * Real.exp (-(1 / 4 : ℝ) * Real.log x - 1 / 4) := by
      have h1 : Real.exp (-(1 / 4 : ℝ) * Real.log x - 1 / 4) =
          x ^ (-(1 / 4 : ℝ)) * Real.exp (-(1 / 4 : ℝ)) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.rpow_def_of_pos hx0]
        congr 2
        ring
      rw [h1]
      have hcancel : Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) = 1 := by
        rw [← Real.exp_add]; simp
      have hpow : x * x ^ (-(1 / 4 : ℝ)) = x ^ (3 / 4 : ℝ) := by
        nth_rw 1 [← Real.rpow_one x]
        rw [← Real.rpow_add hx0]
        congr 1
        norm_num
      calc
        x ^ (3 / 4 : ℝ) = (Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ))) * (x * x ^ (-(1 / 4 : ℝ))) := by
          rw [hcancel, one_mul, hpow]
        _ = Real.exp (1 / 4 : ℝ) * x * (x ^ (-(1 / 4 : ℝ)) * Real.exp (-(1 / 4 : ℝ))) := by ring
    rw [hmul]
    have hnonneg : 0 ≤ Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x)) := (Real.exp_pos _).le
    have hstep1 : Real.exp (1 / 4 : ℝ) * x * Real.exp (-(1 / 4 : ℝ) * Real.log x - 1 / 4) ≤
        Real.exp (1 / 4 : ℝ) * x * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x)) :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have hstep2 : Real.exp (1 / 4 : ℝ) * x * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x)) ≤
        2 * x * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x)) := by
      have hm := mul_le_mul_of_nonneg_right hexp_quarter hx0.le
      exact mul_le_mul_of_nonneg_right hm hnonneg
    exact hstep1.trans hstep2
  have herr := modFiveTheta_rpow_error one hx
  calc
    |modFiveTheta one x - modFiveDensity one * x| ≤ 10000 * x ^ (3 / 4 : ℝ) := herr
    _ ≤ 10000 * (2 * x * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x))) :=
      mul_le_mul_of_nonneg_left hrpow_le (by norm_num)
    _ = 20000 * x * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x)) := by ring

private lemma chebyshevThetaSum_eq_modFive (x : ℝ) :
    chebyshevThetaSum x = modFiveTheta true x + modFiveTheta false x := by
  rw [modFiveTheta_eq_sum, modFiveTheta_eq_sum]
  have hdisj := modFivePrimesUpTo_disjoint x x
  have hunion : modFivePrimesUpTo true x ∪ modFivePrimesUpTo false x =
      (Icc 1 ⌊x⌋₊).filter Nat.Prime := by
    ext p
    simp only [modFivePrimesUpTo, mem_union, mem_filter, mem_Icc, ModFivePrime,
      ite_true, Bool.false_eq_true, ite_false]
    constructor
    · rintro (⟨⟨_, hp2⟩, hpr, _⟩ | ⟨⟨_, hp2⟩, hpr, _⟩)
      · exact ⟨⟨hpr.pos, hp2⟩, hpr⟩
      · exact ⟨⟨hpr.pos, hp2⟩, hpr⟩
    · rintro ⟨⟨_, hp2⟩, hpr⟩
      by_cases h1 : p % 5 = 1
      · left; exact ⟨⟨Nat.zero_le _, hp2⟩, hpr, h1⟩
      · right; exact ⟨⟨Nat.zero_le _, hp2⟩, hpr, h1⟩
  rw [← sum_union hdisj, hunion]
  rfl

private lemma chebyshevThetaSum_error_le {x : ℝ} (hx : 2 ≤ x) :
    |chebyshevThetaSum x - x| ≤ 20000 * x ^ (3 / 4 : ℝ) := by
  rw [chebyshevThetaSum_eq_modFive]
  have h1 := modFiveTheta_rpow_error true hx
  have h2 := modFiveTheta_rpow_error false hx
  have hd : modFiveDensity true * x + modFiveDensity false * x = x := by
    simp only [modFiveDensity, Bool.false_eq_true, ite_true, ite_false]; ring
  have heq : modFiveTheta true x + modFiveTheta false x - x =
      (modFiveTheta true x - modFiveDensity true * x) +
        (modFiveTheta false x - modFiveDensity false * x) := by linarith
  rw [heq]
  exact (abs_add_le _ _).trans (by linarith)

private lemma integral_rpow_neg_five_fourths {y : ℝ} (hy : 2 ≤ y) :
    (∫ t in (2 : ℝ)..y, t ^ (-5 / 4 : ℝ)) ≤ 4 := by
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) y,
      HasDerivAt (fun u : ℝ => -4 * u ^ (-1 / 4 : ℝ)) (t ^ (-5 / 4 : ℝ)) t := by
    intro t ht
    rw [Set.uIcc_of_le hy] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hd := (Real.hasDerivAt_rpow_const (p := (-1 / 4 : ℝ)) (Or.inl ht0)).const_mul (-4 : ℝ)
    convert hd using 1
    have hexp : (-1 / 4 : ℝ) - 1 = -5 / 4 := by norm_num
    rw [hexp]
    ring
  have hint : IntervalIntegrable (fun t : ℝ => t ^ (-5 / 4 : ℝ)) volume 2 y := by
    apply ContinuousOn.intervalIntegrable_of_Icc hy
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact (Real.continuousAt_rpow_const t (-5 / 4 : ℝ) (Or.inl ht0)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hy_nn : 0 ≤ y ^ (-1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
  have h2_le : (2 : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1 / 4 : ℝ) ≤ 0)
  linarith

private lemma sievePrimesUpTo_eq_insert_two {y : ℝ} (hy : 2 ≤ y) :
    sievePrimesUpTo y = insert 2 ((Ioc ⌊(2 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime) := by
  have hfl2 : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  have hfly : 2 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
  ext p
  simp only [sievePrimesUpTo, hfl2, mem_insert, mem_filter, mem_Iic, mem_Ioc]
  constructor
  · rintro ⟨hple, hpr⟩
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    · have hgt : 2 < p := lt_of_le_of_ne hpr.two_le (Ne.symm hp2)
      exact Or.inr ⟨⟨hgt, hple⟩, hpr⟩
  · rintro (rfl | ⟨⟨_, hple⟩, hpr⟩)
    · exact ⟨hfly, by decide⟩
    · exact ⟨hple, hpr⟩

/-- Discharges `PrimeReciprocalInput` from GRH + `MertensAbelBridge`. -/
theorem primeReciprocalInput_grh : PrimeReciprocalInput := by
  refine ⟨560000 + |1 / 2 - Real.log (Real.log 2)|, fun y hy => ?_⟩
  let E : ℝ → ℝ := fun t => 20000 * t ^ (3 / 4 : ℝ)
  have hEcont : ContinuousOn E (Set.Icc 2 y) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact ((Real.continuousAt_rpow_const t (3 / 4 : ℝ) (Or.inl ht0)).const_mul 20000).continuousWithinAt
  have hEbound : ∀ t ∈ Set.Icc (2 : ℝ) y, |chebyshevThetaSum t - t| ≤ E t :=
    fun t ht => chebyshevThetaSum_error_le ht.1
  have hm := Conjectures.Goldbach.MertensAbelBridge 2 y E le_rfl hy hEcont hEbound
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    linarith
  have hlog_ge (t : ℝ) (ht : 2 ≤ t) : (1 / 2 : ℝ) ≤ Real.log t :=
    hlog2.trans (Real.log_le_log (by norm_num) ht)
  have hEnd (t : ℝ) (ht : 2 ≤ t) : E t / (t * Real.log t) ≤ 40000 := by
    have ht0 : 0 < t := by linarith
    have ht1 : 1 ≤ t := by linarith
    have hl : (1 / 2 : ℝ) ≤ Real.log t := hlog_ge t ht
    have hr : t ^ (3 / 4 : ℝ) ≤ t := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num : (3 / 4 : ℝ) ≤ 1)
    have hden : 0 < t * Real.log t := mul_pos ht0 (by linarith)
    rw [div_le_iff₀ hden]
    dsimp only [E]
    nlinarith
  have hInt :
      (∫ t in (2 : ℝ)..y, E t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) ≤ 480000 := by
    have hmaj_int : IntervalIntegrable (fun t : ℝ => 120000 * t ^ (-5 / 4 : ℝ)) volume 2 y := by
      apply ContinuousOn.intervalIntegrable_of_Icc hy
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      exact ((Real.continuousAt_rpow_const t (-5 / 4 : ℝ) (Or.inl ht0)).const_mul 120000).continuousWithinAt
    have hlhs_int : IntervalIntegrable
        (fun t : ℝ => E t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) volume 2 y := by
      apply ContinuousOn.intervalIntegrable_of_Icc hy
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hln : Real.log t ≠ 0 := (by linarith [hlog_ge t ht.1] : 0 < Real.log t).ne'
      have hden : t ^ 2 * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 ht0) (pow_ne_zero 2 hln)
      have hcE : ContinuousAt E t :=
        (Real.continuousAt_rpow_const t (3 / 4 : ℝ) (Or.inl ht0)).const_mul 20000
      have hcL : ContinuousAt Real.log t := Real.continuousAt_log ht0
      exact ((hcE.mul (hcL.add continuousAt_const)).div
        ((continuousAt_id.pow 2).mul (hcL.pow 2)) hden).continuousWithinAt
    have hpt : ∀ t ∈ Set.Icc (2 : ℝ) y,
        E t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2) ≤ 120000 * t ^ (-5 / 4 : ℝ) := by
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hl : (1 / 2 : ℝ) ≤ Real.log t := hlog_ge t ht.1
      have hlp : 0 < Real.log t := by linarith
      have hlog_frac : (Real.log t + 1) / (Real.log t) ^ 2 ≤ 6 := by
        rw [div_le_iff₀ (sq_pos_of_pos hlp)]
        nlinarith [sq_nonneg (Real.log t - 1 / 2)]
      have htpow : t ^ (3 / 4 : ℝ) / t ^ 2 = t ^ (-5 / 4 : ℝ) := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_sub ht0]
        congr 1
        norm_num
      have heq : E t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2) =
          20000 * (t ^ (3 / 4 : ℝ) / t ^ 2) * ((Real.log t + 1) / (Real.log t) ^ 2) := by
        dsimp only [E]; ring
      rw [heq, htpow]
      have htnn : 0 ≤ t ^ (-5 / 4 : ℝ) := Real.rpow_nonneg ht0.le _
      nlinarith
    have hmono := intervalIntegral.integral_mono_on hy hlhs_int hmaj_int hpt
    rw [intervalIntegral.integral_const_mul] at hmono
    have h4 := integral_rpow_neg_five_fourths hy
    linarith
  have hsum_eq :
      (∑ p ∈ sievePrimesUpTo y, 1 / (p : ℝ)) =
        1 / 2 + ∑ p ∈ (Ioc ⌊(2 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    rw [sievePrimesUpTo_eq_insert_two hy, sum_insert]
    · norm_num
    · simp only [mem_filter, mem_Ioc, not_and]
      intro hmem
      have hfl2 : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
      rw [hfl2] at hmem
      omega
  rw [hsum_eq]
  have heq : (1 / 2 + ∑ p ∈ (Ioc ⌊(2 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
      Real.log (Real.log y) =
      ((∑ p ∈ (Ioc ⌊(2 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        (Real.log (Real.log y) - Real.log (Real.log 2))) +
        (1 / 2 - Real.log (Real.log 2)) := by ring
  rw [heq]
  have htri := abs_add_le
    ((∑ p ∈ (Ioc ⌊(2 : ℝ)⌋₊ ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
      (Real.log (Real.log y) - Real.log (Real.log 2)))
    (1 / 2 - Real.log (Real.log 2))
  have hEndY := hEnd y hy
  have hEnd2 := hEnd 2 le_rfl
  linarith

end TwoPointCorrelations
end DyadicChowlaOai007
