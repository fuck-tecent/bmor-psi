import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.NumberTheory.Primorial
import Conjectures.Erdos.P892V2.Part1

namespace Erdos892

open Finset

section ElementaryChebyshev

lemma log_two_bounds : (35 / 52 : ℝ) < Real.log 2 ∧ Real.log 2 < 4 / 5 :=
  ⟨lt_trans (by norm_num) Real.log_two_gt_d9, lt_trans Real.log_two_lt_d9 (by norm_num)⟩

def piFin (x : ℕ) : ℕ := ((Icc 1 x).filter Nat.Prime).card

lemma piFin_le {n : ℕ} (hn : 4 ≤ n) :
    (piFin n : ℝ) ≤ Real.sqrt n + 4 * Real.log 2 / Real.log n * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  let k : ℕ := Nat.sqrt n
  have hk_le : (k : ℝ) ≤ Real.sqrt n := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]; exact_mod_cast Nat.sqrt_le n
  have hk1_gt : Real.sqrt n < ((k + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_lt' (by positivity), sq]
    exact_mod_cast Nat.lt_succ_sqrt n
  let P1 : Finset ℕ := (Icc 1 k).filter Nat.Prime
  let P2 : Finset ℕ := (Icc (k + 1) n).filter Nat.Prime
  have hsplit : piFin n = P1.card + P2.card := by
    have hd' : Disjoint P1 P2 := disjoint_iff_ne.mpr fun a ha b hb ↦ by
      have h1 := (mem_Icc.mp (mem_filter.mp ha).1).2
      have h2 := (mem_Icc.mp (mem_filter.mp hb).1).1
      omega
    have hun : (Icc 1 n).filter Nat.Prime = P1 ∪ P2 := by
      ext p; simp only [P1, P2, mem_union, mem_filter, mem_Icc]
      refine ⟨fun ⟨⟨h1, h2⟩, hp⟩ ↦ ?_, fun h ↦ h.elim
        (fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨h1, h2.trans (Nat.sqrt_le_self n)⟩, hp⟩)
        (fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨by omega, h2⟩, hp⟩)⟩
      by_cases hle : p ≤ k
      · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    unfold piFin; rw [hun, card_union_of_disjoint hd']
  have hP1 : (P1.card : ℝ) ≤ Real.sqrt n := by
    have hnat : P1.card ≤ k := (card_le_card (filter_subset _ _)).trans (by simp)
    exact (Nat.cast_le.mpr hnat).trans hk_le
  have hP2_prod : (Real.sqrt n) ^ P2.card ≤ (4 : ℝ) ^ n := by
    have h1 : (Real.sqrt n) ^ P2.card ≤ ∏ p ∈ P2, (p : ℝ) := by
      calc
        (Real.sqrt n) ^ P2.card = ∏ _p ∈ P2, Real.sqrt n := by rw [prod_const]
        _ ≤ ∏ p ∈ P2, (p : ℝ) := prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg n) fun p hp ↦
            hk1_gt.le.trans (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hp).1).1)
    have h2 : ∏ p ∈ P2, p ≤ 4 ^ n := by
      have hsub : P2 ⊆ (range (n + 1)).filter Nat.Prime := fun p hp ↦ by
        obtain ⟨hpI, hpr⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hpI).2), hpr⟩
      have hle : ∏ p ∈ P2, p ≤ primorial n :=
        prod_le_prod_of_subset_of_one_le' hsub fun q hq _ ↦ (mem_filter.mp hq).2.one_le
      exact hle.trans (primorial_le_four_pow n)
    have h2R : ∏ p ∈ P2, (p : ℝ) ≤ (4 : ℝ) ^ n := by
      rw [← Nat.cast_prod]; exact_mod_cast h2
    exact h1.trans h2R
  have hP2 : (P2.card : ℝ) ≤ 4 * Real.log 2 / Real.log n * (n : ℝ) := by
    have hlog := Real.log_le_log (by positivity) hP2_prod
    rw [Real.log_pow, Real.log_sqrt hn_pos.le, Real.log_pow,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat] at hlog
    rw [div_mul_eq_mul_div, le_div_iff₀ hlogn_pos]
    linarith
  rw [hsplit, Nat.cast_add]
  linarith

lemma piFin_two_mul_ge {m : ℕ} (hm : 2 ≤ m) :
    2 * (m : ℝ) * Real.log 2 / Real.log (2 * (m : ℝ)) - 2 ≤ (piFin (2 * m) : ℝ) := by
  let B : ℕ := (2 * m).choose m
  have hB_pos : 0 < B := Nat.choose_pos (by omega)
  have hlower : 4 ^ m ≤ (2 * m) ^ 2 * B := by
    have hsum : 2 ^ (2 * m) ≤ (2 * m + 1) * B := by
      rw [← Nat.sum_range_choose (2 * m)]
      calc
        ∑ k ∈ range (2 * m + 1), (2 * m).choose k
          ≤ ∑ _k ∈ range (2 * m + 1), B := sum_le_sum fun k _ ↦ by
            simpa [B, Nat.mul_div_cancel_left m (by decide : 0 < 2)] using
              Nat.choose_le_middle k (2 * m)
        _ = (2 * m + 1) * B := by rw [sum_const, card_range, smul_eq_mul]
    have h4 : 4 ^ m = 2 ^ (2 * m) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    have hpoly : 2 * m + 1 ≤ (2 * m) ^ 2 := by nlinarith
    exact (h4 ▸ hsum).trans (Nat.mul_le_mul_right B hpoly)
  have hupper : B ≤ (2 * m) ^ (piFin (2 * m)) := by
    have hfac : B = ∏ p ∈ B.primeFactors, p ^ (B.factorization p) :=
      (Nat.prod_factorization_pow_eq_self hB_pos.ne').symm
    have hsub : B.primeFactors ⊆ (Icc 1 (2 * m)).filter Nat.Prime := fun p hp ↦ by
      obtain ⟨hpr, hpB, _⟩ := Nat.mem_primeFactors.mp hp
      have hle : p ≤ 2 * m := by
        by_contra! hgt
        have h0 : B.factorization p = 0 :=
          Nat.eq_zero_of_le_zero ((Nat.factorization_choose_le_log).trans
            (le_of_eq (Nat.log_of_lt hgt)))
        have hpos := Nat.Prime.factorization_pos_of_dvd hpr hB_pos.ne' hpB
        omega
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.one_le, hle⟩, hpr⟩
    calc
      B = ∏ p ∈ B.primeFactors, p ^ (B.factorization p) := hfac
      _ ≤ ∏ _p ∈ B.primeFactors, (2 * m) := prod_le_prod' fun p hp ↦ by
          have hpr := (Nat.mem_primeFactors.mp hp).1
          calc
            p ^ (B.factorization p) ≤ p ^ (Nat.log p (2 * m)) :=
              Nat.pow_le_pow_right hpr.pos Nat.factorization_choose_le_log
            _ ≤ 2 * m := Nat.pow_log_le_self p (by omega)
      _ = (2 * m) ^ B.primeFactors.card := by rw [prod_const]
      _ ≤ (2 * m) ^ (piFin (2 * m)) :=
          Nat.pow_le_pow_right (by omega) (card_le_card hsub)
  have hcomb : (4 : ℝ) ^ m ≤ (2 * (m : ℝ)) ^ (piFin (2 * m) + 2) := by
    have hnat : 4 ^ m ≤ (2 * m) ^ (piFin (2 * m) + 2) :=
      hlower.trans ((Nat.mul_le_mul_left _ hupper).trans (by rw [pow_add, mul_comm]))
    exact_mod_cast hnat
  have hlog2m_pos : 0 < Real.log (2 * (m : ℝ)) :=
    Real.log_pos (by exact_mod_cast (show 1 < 2 * m by omega))
  have hlog := Real.log_le_log (by positivity) hcomb
  rw [Real.log_pow, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat,
    Real.log_pow, Nat.cast_add, Nat.cast_ofNat] at hlog
  rw [sub_le_iff_le_add, div_le_iff₀ hlog2m_pos]
  linarith

lemma card_primes_Ioc_ge {n : ℕ} (hn : 1024 ≤ n) :
    4 * (n : ℝ) / Real.log (16 * (n : ℝ)) ≤ (((Ioc n (16 * n)).filter Nat.Prime).card : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog16_pos : 0 < Real.log (16 * (n : ℝ)) :=
    Real.log_pos (by exact_mod_cast (show 1 < 16 * n by omega))
  have hdiff_nat : ((Ioc n (16 * n)).filter Nat.Prime).card + piFin n = piFin (16 * n) := by
    have hd : Disjoint ((Ioc n (16 * n)).filter Nat.Prime) ((Icc 1 n).filter Nat.Prime) :=
      disjoint_iff_ne.mpr fun a ha b hb ↦ by
        have h1 := (mem_Ioc.mp (mem_filter.mp ha).1).1
        have h2 := (mem_Icc.mp (mem_filter.mp hb).1).2
        omega
    have hun : ((Ioc n (16 * n)).filter Nat.Prime) ∪ ((Icc 1 n).filter Nat.Prime) =
        (Icc 1 (16 * n)).filter Nat.Prime := by
      ext p; simp only [mem_union, mem_filter, mem_Ioc, mem_Icc]
      refine ⟨fun h ↦ h.elim (fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨by omega, h2⟩, hp⟩)
        (fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨h1, by omega⟩, hp⟩), fun ⟨⟨h1, h2⟩, hp⟩ ↦ ?_⟩
      by_cases hle : p ≤ n
      · exact Or.inr ⟨⟨h1, hle⟩, hp⟩
      · exact Or.inl ⟨⟨by omega, h2⟩, hp⟩
    unfold piFin; rw [← hun, card_union_of_disjoint hd]
  have hlo := piFin_two_mul_ge (m := 8 * n) (by omega)
  rw [show 2 * (8 * n) = 16 * n by omega] at hlo
  have hlo' : 16 * (n : ℝ) * Real.log 2 / Real.log (16 * (n : ℝ)) - 2 ≤ (piFin (16 * n) : ℝ) := by
    have h1 : (2 : ℝ) * ((8 * n : ℕ) : ℝ) = 16 * (n : ℝ) := by push_cast; ring
    have h2 : (2 : ℝ) * ((8 * n : ℕ) : ℝ) * Real.log 2 = 16 * (n : ℝ) * Real.log 2 := by
      push_cast; ring
    simpa only [h1, h2] using hlo
  have hhi := piFin_le (n := n) (by omega)
  have hlog_ratio : Real.log (16 * (n : ℝ)) ≤ (7 / 5 : ℝ) * Real.log (n : ℝ) := by
    have hpow : (16 * (n : ℝ)) ^ (5 : ℕ) ≤ (n : ℝ) ^ (7 : ℕ) := by
      have hn1024 : (1024 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn2 : (16 : ℝ) ^ (5 : ℕ) ≤ (n : ℝ) ^ (2 : ℕ) := by nlinarith
      calc
        (16 * (n : ℝ)) ^ (5 : ℕ) = (16 : ℝ) ^ (5 : ℕ) * (n : ℝ) ^ (5 : ℕ) := mul_pow _ _ _
        _ ≤ (n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (5 : ℕ) :=
          mul_le_mul_of_nonneg_right hn2 (by positivity)
        _ = (n : ℝ) ^ (7 : ℕ) := by ring
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog; linarith
  have hmain_term : 7 * (n : ℝ) / Real.log (16 * (n : ℝ)) ≤
      16 * (n : ℝ) * Real.log 2 / Real.log (16 * (n : ℝ)) -
        4 * Real.log 2 / Real.log (n : ℝ) * (n : ℝ) := by
    have hsub : 4 * Real.log 2 / Real.log (n : ℝ) * (n : ℝ) ≤
        (28 / 5 : ℝ) * (n : ℝ) * Real.log 2 / Real.log (16 * (n : ℝ)) := by
      have hinv : 1 / Real.log (n : ℝ) ≤ (7 / 5 : ℝ) / Real.log (16 * (n : ℝ)) := by
        rw [div_le_div_iff₀ hlogn_pos hlog16_pos]; linarith
      have hmul := mul_le_mul_of_nonneg_left hinv
        (show 0 ≤ 4 * (n : ℝ) * Real.log 2 by
          have hln2 : 0 < Real.log 2 := lt_trans (by norm_num) log_two_bounds.1
          positivity)
      calc
        4 * Real.log 2 / Real.log (n : ℝ) * (n : ℝ)
          = 4 * (n : ℝ) * Real.log 2 * (1 / Real.log (n : ℝ)) := by ring
        _ ≤ 4 * (n : ℝ) * Real.log 2 * ((7 / 5 : ℝ) / Real.log (16 * (n : ℝ))) := hmul
        _ = (28 / 5 : ℝ) * (n : ℝ) * Real.log 2 / Real.log (16 * (n : ℝ)) := by ring
    have hdiff : 7 * (n : ℝ) / Real.log (16 * (n : ℝ)) ≤
        (52 / 5 : ℝ) * (n : ℝ) * Real.log 2 / Real.log (16 * (n : ℝ)) := by
      refine div_le_div_of_nonneg_right ?_ hlog16_pos.le
      nlinarith [log_two_bounds.1, hn_pos]
    have hsplit_eq : (52 / 5 : ℝ) * (n : ℝ) * Real.log 2 / Real.log (16 * (n : ℝ)) =
        16 * (n : ℝ) * Real.log 2 / Real.log (16 * (n : ℝ)) -
          (28 / 5 : ℝ) * (n : ℝ) * Real.log 2 / Real.log (16 * (n : ℝ)) := by ring
    linarith [hdiff, hsub, hsplit_eq]
  have herr_term : 2 + Real.sqrt n ≤ 3 * (n : ℝ) / Real.log (16 * (n : ℝ)) := by
    rw [le_div_iff₀ hlog16_pos]
    let q : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
    have hq4 : q ^ (4 : ℕ) = (n : ℝ) := by
      change ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = (n : ℝ)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    have hq_ge4 : (4 : ℝ) ≤ q := by
      refine le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity) ?_
      rw [hq4]
      exact_mod_cast (show 256 ≤ n by omega)
    have hlog_le : Real.log (16 * (n : ℝ)) ≤ 2 * Real.sqrt n := by
      have ht_pow : (2 * q) ^ (4 : ℕ) = 16 * (n : ℝ) := by
        rw [mul_pow, hq4]; norm_num
      have hlt1 : Real.log (16 * (n : ℝ)) ≤ 8 * q := by
        rw [← ht_pow, Real.log_pow, Nat.cast_ofNat]
        linarith [Real.log_le_sub_one_of_pos (show 0 < 2 * q by linarith)]
      have hq2 : q ^ (2 : ℕ) = Real.sqrt n := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      rw [← hq2]
      nlinarith
    have hsq32 : (32 : ℝ) ≤ Real.sqrt n :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (show 32 ^ 2 ≤ n by omega))
    have h2sq : 2 + Real.sqrt n ≤ (17 / 16 : ℝ) * Real.sqrt n := by linarith
    calc
      (2 + Real.sqrt n) * Real.log (16 * (n : ℝ))
        ≤ ((17 / 16 : ℝ) * Real.sqrt n) * (2 * Real.sqrt n) :=
          mul_le_mul h2sq hlog_le hlog16_pos.le (by positivity)
      _ = (17 / 8 : ℝ) * (Real.sqrt n * Real.sqrt n) := by ring
      _ = (17 / 8 : ℝ) * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
      _ ≤ 3 * (n : ℝ) := by linarith
  have hcast : (((Ioc n (16 * n)).filter Nat.Prime).card : ℝ) =
      (piFin (16 * n) : ℝ) - (piFin n : ℝ) := by
    have : (((Ioc n (16 * n)).filter Nat.Prime).card : ℝ) + (piFin n : ℝ) =
        (piFin (16 * n) : ℝ) := by exact_mod_cast hdiff_nat
    linarith
  have h473 : 4 * (n : ℝ) / Real.log (16 * (n : ℝ)) =
      7 * (n : ℝ) / Real.log (16 * (n : ℝ)) - 3 * (n : ℝ) / Real.log (16 * (n : ℝ)) := by ring
  linarith

end ElementaryChebyshev

section PrimeTagSynthesis

lemma calibration_one : 70 * (1024 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ Real.log 2 := by
  have h1024 : (1024 : ℝ) ^ (3 / 4 : ℝ) = 128 * Real.sqrt 2 := by
    have hexp : ((10 : ℕ) : ℝ) * (3 / 4 : ℝ) = (7 : ℕ) + (1 / 2 : ℝ) := by norm_num
    rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), hexp,
      Real.rpow_add (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    norm_num
  have hsq2 : (7 / 5 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hle : 70 * (1024 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 25 / 64 := by
    rw [Real.rpow_neg (by norm_num), h1024, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  exact hle.trans (le_trans (by norm_num) log_two_bounds.1.le)

lemma calibration_two {w : ℕ} (hw : 1 ≤ w) :
    70 * (w : ℝ) ^ (3 / 4 : ℝ) < 4 * (1024 * (w : ℝ)) / Real.log (16384 * (w : ℝ)) := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (16384 * (w : ℝ)) :=
    Real.log_pos (by exact_mod_cast (show 1 < 16384 * w by omega))
  set q : ℝ := (w : ℝ) ^ (1 / 4 : ℝ)
  have hq1 : (1 : ℝ) ≤ q := Real.one_le_rpow (Nat.one_le_cast.mpr hw) (by norm_num)
  have hq4 : q ^ (4 : ℕ) = (w : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hw_pos.le]; norm_num
  have hlog_lt : Real.log (16384 * (w : ℝ)) < 12 * q := by
    rw [Real.log_mul (by norm_num) hw_pos.ne',
      show (16384 : ℝ) = (2 : ℝ) ^ (14 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat,
      ← hq4, Real.log_pow, Nat.cast_ofNat]
    linarith [log_two_bounds.2, Real.log_le_sub_one_of_pos (show 0 < q by linarith)]
  rw [lt_div_iff₀ hlog_pos]
  have hmul : (w : ℝ) ^ (3 / 4 : ℝ) * q = (w : ℝ) := by
    simp only [q]; rw [← Real.rpow_add hw_pos]; norm_num
  calc
    70 * (w : ℝ) ^ (3 / 4 : ℝ) * Real.log (16384 * (w : ℝ))
      < 70 * (w : ℝ) ^ (3 / 4 : ℝ) * (12 * q) :=
        mul_lt_mul_of_pos_left hlog_lt (by positivity)
    _ = 840 * ((w : ℝ) ^ (3 / 4 : ℝ) * q) := by ring
    _ = 840 * (w : ℝ) := by rw [hmul]
    _ < 4 * (1024 * (w : ℝ)) := by linarith

def encLayerTag : LayerTag → ℕ
  | .unit => Nat.pair 0 0
  | .zero => Nat.pair 1 0
  | .pos r e => Nat.pair 2 (Nat.pair r e)

lemma encLayerTag_injective : Function.Injective encLayerTag := by
  intro a b h
  cases a <;> cases b
  · rfl
  · simp [encLayerTag, Nat.pair_eq_pair] at h
  · simp [encLayerTag, Nat.pair_eq_pair] at h
  · simp [encLayerTag, Nat.pair_eq_pair] at h
  · rfl
  · simp [encLayerTag, Nat.pair_eq_pair] at h
  · simp [encLayerTag, Nat.pair_eq_pair] at h
  · simp [encLayerTag, Nat.pair_eq_pair] at h
  · obtain ⟨hr, he⟩ := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp h).2
    rw [hr, he]

def encI₀ (i : I₀) : ℕ :=
  Nat.pair i.1.1 (Nat.pair i.1.2.1 (encLayerTag i.1.2.2))

lemma encI₀_injective : Function.Injective encI₀ := by
  intro i₁ i₂ h
  simp only [encI₀, Nat.pair_eq_pair] at h
  exact Subtype.ext (Prod.ext h.1 (Prod.ext h.2.1 (encLayerTag_injective h.2.2)))

def encFinset (S : Finset ℕ) : ℕ := ∑ x ∈ S, 2 ^ x

lemma sum_two_pow_lt {S : Finset ℕ} {m : ℕ} (h : ∀ x ∈ S, x < m) :
    ∑ x ∈ S, 2 ^ x < 2 ^ m := by
  have hle : ∑ x ∈ S, 2 ^ x ≤ ∑ x ∈ range m, 2 ^ x :=
    sum_le_sum_of_subset_of_nonneg (fun x hx ↦ mem_range.mpr (h x hx)) fun _ _ _ ↦ Nat.zero_le _
  have hgeom : ∀ n : ℕ, ∑ x ∈ range n, 2 ^ x < 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [sum_range_succ, Nat.pow_succ, mul_two]; omega
  exact lt_of_le_of_lt hle (hgeom m)

lemma encFinset_injective : Function.Injective encFinset := by
  intro S₁ S₂ heq
  by_contra hne
  have hsd : ((S₁ \ S₂) ∪ (S₂ \ S₁)).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, union_eq_empty, sdiff_eq_empty_iff_subset,
      sdiff_eq_empty_iff_subset] at hempty
    exact hne (Subset.antisymm hempty.1 hempty.2)
  let m := ((S₁ \ S₂) ∪ (S₂ \ S₁)).max' hsd
  have hm_mem : m ∈ (S₁ \ S₂) ∪ (S₂ \ S₁) := max'_mem _ hsd
  have hgt (x : ℕ) (hx : m < x) : x ∈ S₁ ↔ x ∈ S₂ := by
    by_contra hiff
    have hx_sd : x ∈ (S₁ \ S₂) ∪ (S₂ \ S₁) := by
      by_cases h1 : x ∈ S₁
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h1, fun h2 ↦ hiff ⟨fun _ ↦ h2, fun _ ↦ h1⟩⟩)
      · have h2 : x ∈ S₂ := by tauto
        exact mem_union_right _ (mem_sdiff.mpr ⟨h2, h1⟩)
    exact Nat.not_lt.mpr (le_max' _ x hx_sd) hx
  have hhi : ∑ x ∈ S₁ with m < x, 2 ^ x = ∑ x ∈ S₂ with m < x, 2 ^ x :=
    sum_congr (by ext x; simp only [mem_filter]; exact and_congr_left fun hx ↦ hgt x hx)
      fun _ _ ↦ rfl
  have hsplit (S : Finset ℕ) : encFinset S =
      (∑ x ∈ S with x < m, 2 ^ x) + (if m ∈ S then 2 ^ m else 0) +
        ∑ x ∈ S with m < x, 2 ^ x := by
    unfold encFinset
    have hpw (x : ℕ) : (2 : ℕ) ^ x =
        (if x < m then 2 ^ x else 0) + (if x = m then 2 ^ x else 0) +
          (if m < x then 2 ^ x else 0) := by
      rcases lt_trichotomy x m with h | rfl | h
      · simp [h, Nat.ne_of_lt h, Nat.not_lt.mpr h.le]
      · simp
      · simp [h, Nat.ne_of_gt h, Nat.not_lt.mpr h.le]
    conv_lhs => arg 2; ext x; rw [hpw x]
    rw [sum_add_distrib, sum_add_distrib, sum_filter, sum_filter]
    congr 1; congr 1
    by_cases hm : m ∈ S
    · rw [if_pos hm]
      exact (sum_eq_single_of_mem m hm (fun b _ hb ↦ if_neg hb)).trans (if_pos rfl)
    · rw [if_neg hm]; exact sum_eq_zero fun b hb ↦ if_neg fun h : b = m ↦ hm (h ▸ hb)
  have hlo1 : ∑ x ∈ S₁ with x < m, 2 ^ x < 2 ^ m :=
    sum_two_pow_lt fun x hx ↦ (mem_filter.mp hx).2
  have hlo2 : ∑ x ∈ S₂ with x < m, 2 ^ x < 2 ^ m :=
    sum_two_pow_lt fun x hx ↦ (mem_filter.mp hx).2
  rw [hsplit S₁, hsplit S₂, hhi] at heq
  rcases mem_union.mp hm_mem with hm1 | hm2
  · obtain ⟨h1, h2⟩ := mem_sdiff.mp hm1; rw [if_pos h1, if_neg h2] at heq; omega
  · obtain ⟨h2, h1⟩ := mem_sdiff.mp hm2; rw [if_neg h1, if_pos h2] at heq; omega

def mkBaseTag (i : I₀) : ℕ := Nat.pair 0 (encI₀ i)

def mkStepTag (i : I₀) (S : Finset ℕ) : ℕ :=
  Nat.pair 1 (Nat.pair (encI₀ i) (encFinset S))

lemma mkBaseTag_inj : Function.Injective mkBaseTag := fun _ _ h ↦
  encI₀_injective ((Nat.pair_eq_pair.mp h).2)

lemma mkStepTag_inj {i₁ i₂ : I₀} {S₁ S₂ : Finset ℕ}
    (h : mkStepTag i₁ S₁ = mkStepTag i₂ S₂) : i₁ = i₂ ∧ S₁ = S₂ := by
  simp only [mkStepTag, Nat.pair_eq_pair, true_and] at h
  exact ⟨encI₀_injective h.1, encFinset_injective h.2⟩

lemma mkBaseTag_ne_mkStepTag (i₁ i₂ : I₀) (S : Finset ℕ) :
    mkBaseTag i₁ ≠ mkStepTag i₂ S := by
  simp [mkBaseTag, mkStepTag, Nat.pair_eq_pair]

def primesWindow (w : ℕ) : Finset ℕ :=
  (Ioc (1024 * w) (16384 * w)).filter Nat.Prime

noncomputable def buildTagSet (w : ℕ)
    (Tprev : ℕ → Finset ℕ) (qprev : ℕ → ℕ) : Finset ℕ :=
  open scoped Classical in
  let Tlt : Finset ℕ := (Icc 1 (w - 1)).biUnion Tprev
  let bases : Finset ℕ := (fiberI₀ w).image mkBaseTag
  let steps : Finset ℕ := (Tlt.powerset.filter Finset.Nonempty).biUnion fun S ↦
    let d : ℕ := ∏ γ ∈ S, qprev γ
    if 1 ≤ d ∧ d ∣ w then (fiberI₀ (w / d)).image fun i ↦ mkStepTag i S else ∅
  bases ∪ steps

lemma mem_buildTagSet {w : ℕ} (_hw : 1 ≤ w) {Tprev : ℕ → Finset ℕ} {qprev : ℕ → ℕ}
    (hq_pos : ∀ γ ∈ (Icc 1 (w - 1)).biUnion Tprev, 1 ≤ qprev γ) {τ : ℕ} :
    τ ∈ buildTagSet w Tprev qprev ↔
      (∃ i : I₀, W₀ i = w ∧ τ = mkBaseTag i) ∨
      (∃ i : I₀, ∃ S : Finset ℕ, S ⊆ (Icc 1 (w - 1)).biUnion Tprev ∧ S.Nonempty ∧
        W₀ i * (∏ γ ∈ S, qprev γ) = w ∧ τ = mkStepTag i S) := by
  classical
  simp only [buildTagSet, mem_union, mem_image, mem_fiberI₀, mem_biUnion, mem_filter,
    mem_powerset]
  refine or_congr ⟨fun ⟨i, hi, hτ⟩ ↦ ⟨i, hi, hτ.symm⟩, fun ⟨i, hi, hτ⟩ ↦ ⟨i, hi, hτ.symm⟩⟩ ?_
  constructor
  · rintro ⟨S, ⟨hSsub, hSne⟩, hmem⟩
    set d : ℕ := ∏ γ ∈ S, qprev γ
    by_cases hd : 1 ≤ d ∧ d ∣ w
    · rw [if_pos hd] at hmem
      obtain ⟨i, hi, hτ⟩ := mem_image.mp hmem
      rw [mem_fiberI₀] at hi
      exact ⟨i, S, hSsub, hSne, by rw [hi, Nat.div_mul_cancel hd.2], hτ.symm⟩
    · rw [if_neg hd] at hmem; simp at hmem
  · rintro ⟨i, S, hSsub, hSne, hmul, rfl⟩
    refine ⟨S, ⟨hSsub, hSne⟩, ?_⟩
    have hd1 : 1 ≤ ∏ γ ∈ S, qprev γ :=
      Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun γ hγ ↦
        Nat.ne_of_gt (hq_pos γ (hSsub hγ)))
    have hdd : (∏ γ ∈ S, qprev γ) ∣ w := ⟨W₀ i, by rw [← hmul, mul_comm]⟩
    rw [if_pos ⟨hd1, hdd⟩]
    exact mem_image.mpr ⟨i, mem_fiberI₀.mpr (by rw [← hmul, Nat.mul_div_cancel _ hd1]), rfl⟩

noncomputable def lookupPrime (w : ℕ)
    (prev : (u : ℕ) → u < w → Finset ℕ × (ℕ → ℕ)) (γ : ℕ) : ℕ :=
  open scoped Classical in
  if h : ∃ u : Fin w, 1 ≤ u.1 ∧ γ ∈ (prev u.1 u.2).1 then
    let u := Classical.choose h
    (prev u.1 u.2).2 γ
  else 0

noncomputable def choosePrimeInj (Tw avail : Finset ℕ) : ℕ → ℕ :=
  open scoped Classical in
  if hcard : Tw.card ≤ avail.card then
    have hne : Nonempty (Tw ↪ avail) := by
      rw [← Fintype.card_coe Tw, ← Fintype.card_coe avail] at hcard
      exact Function.Embedding.nonempty_of_card_le hcard
    let emb : Tw ↪ avail := Classical.choice hne
    fun τ ↦ if hτ : τ ∈ Tw then (emb ⟨τ, hτ⟩).1 else 0
  else fun _ ↦ 0

lemma choosePrimeInj_spec {Tw avail : Finset ℕ} (hcard : Tw.card ≤ avail.card) :
    (∀ τ ∈ Tw, choosePrimeInj Tw avail τ ∈ avail) ∧
    Set.InjOn (choosePrimeInj Tw avail) (Tw : Set ℕ) := by
  classical
  have hne : Nonempty (Tw ↪ avail) := by
    rw [← Fintype.card_coe Tw, ← Fintype.card_coe avail] at hcard
    exact Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun τ hτ ↦ ?_, fun τ₁ h1 τ₂ h2 heq ↦ ?_⟩
  · simp only [choosePrimeInj, dif_pos hcard, dif_pos hτ]
    exact Subtype.coe_prop _
  · have h1' : τ₁ ∈ Tw := mem_coe.mp h1
    have h2' : τ₂ ∈ Tw := mem_coe.mp h2
    simp only [choosePrimeInj, dif_pos hcard, dif_pos h1', dif_pos h2'] at heq
    exact congr_arg Subtype.val ((Classical.choice hne).injective (Subtype.ext heq))

noncomputable def tagStep (w : ℕ)
    (prev : (u : ℕ) → u < w → Finset ℕ × (ℕ → ℕ)) : Finset ℕ × (ℕ → ℕ) :=
  if w = 0 then (∅, fun _ ↦ 0)
  else
    let Tprev : ℕ → Finset ℕ := fun u ↦ if hu : u < w then (prev u hu).1 else ∅
    let qprev : ℕ → ℕ := lookupPrime w prev
    let Tw : Finset ℕ := buildTagSet w Tprev qprev
    let Tlt : Finset ℕ := (Icc 1 (w - 1)).biUnion Tprev
    let avail : Finset ℕ := primesWindow w \ Tlt.image qprev
    (Tw, choosePrimeInj Tw avail)

noncomputable def tagLevel : ℕ → Finset ℕ × (ℕ → ℕ) :=
  Nat.strongRec tagStep

noncomputable def Tset (w : ℕ) : Finset ℕ := (tagLevel w).1
noncomputable def qLevel (w : ℕ) : ℕ → ℕ := (tagLevel w).2

lemma tagLevel_unfold {w : ℕ} (hw : 1 ≤ w) :
    let Tprev : ℕ → Finset ℕ := fun u ↦ if u < w then Tset u else ∅
    let qprev : ℕ → ℕ := lookupPrime w (fun u _ ↦ tagLevel u)
    let Tw : Finset ℕ := buildTagSet w Tprev qprev
    let Tlt : Finset ℕ := (Icc 1 (w - 1)).biUnion Tprev
    let avail : Finset ℕ := primesWindow w \ Tlt.image qprev
    tagLevel w = (Tw, choosePrimeInj Tw avail) := by
  intro Tprev qprev Tw Tlt avail
  have hw0 : w ≠ 0 := by omega
  have h1 : tagLevel w = tagStep w (fun u _ ↦ tagLevel u) := by
    conv_lhs => unfold tagLevel; rw [Nat.strongRec]
    rfl
  rw [h1]
  unfold tagStep
  rw [if_neg hw0]
  dsimp only
  simp only [dite_eq_ite]
  rfl

lemma Tset_eq {w : ℕ} (hw : 1 ≤ w) :
    Tset w = buildTagSet w (fun u ↦ if u < w then Tset u else ∅)
      (lookupPrime w (fun u _ ↦ tagLevel u)) :=
  congr_arg Prod.fst (tagLevel_unfold hw)

lemma tagLevel_eq_pos {w : ℕ} (hw : 1 ≤ w)
    (hcard : (Tset w).card ≤
      (primesWindow w \ ((Icc 1 (w - 1)).biUnion Tset).image
        (lookupPrime w (fun u _ ↦ tagLevel u))).card) :
    let avail := primesWindow w \ ((Icc 1 (w - 1)).biUnion Tset).image
      (lookupPrime w (fun u _ ↦ tagLevel u))
    (∀ τ ∈ Tset w, qLevel w τ ∈ avail) ∧ Set.InjOn (qLevel w) (Tset w : Set ℕ) := by
  have hbiU : (Icc 1 (w - 1)).biUnion (fun u ↦ if u < w then Tset u else ∅) =
      (Icc 1 (w - 1)).biUnion Tset :=
    biUnion_congr rfl fun u hu ↦ if_pos (by have := (mem_Icc.mp hu).2; omega)
  have hq : qLevel w = choosePrimeInj (Tset w)
      (primesWindow w \ ((Icc 1 (w - 1)).biUnion Tset).image
        (lookupPrime w (fun u _ ↦ tagLevel u))) := by
    have h2 := congr_arg Prod.snd (tagLevel_unfold hw)
    dsimp only at h2
    rw [← Tset_eq hw, hbiU] at h2
    exact h2
  intro avail
  rw [hq]
  exact choosePrimeInj_spec hcard

lemma decode_tag_eq {u : ℕ} (hu : 1 ≤ u) {Tprev : ℕ → Finset ℕ} {qprev : ℕ → ℕ}
    (hq_pos : ∀ γ ∈ (Icc 1 (u - 1)).biUnion Tprev, 1 ≤ qprev γ)
    {τ : ℕ} (hτ : τ ∈ buildTagSet u Tprev qprev) :
    ∃ i : I₀, ∃ S : Finset ℕ,
      S ⊆ (Icc 1 (u - 1)).biUnion Tprev ∧
      W₀ i * (∏ γ ∈ S, qprev γ) = u ∧
      ((S = ∅ ∧ τ = mkBaseTag i) ∨ (S.Nonempty ∧ τ = mkStepTag i S)) := by
  rcases (mem_buildTagSet hu hq_pos).mp hτ with ⟨i, hi, rfl⟩ | ⟨i, S, hSsub, hSne, hmul, rfl⟩
  · exact ⟨i, ∅, empty_subset _, by simp [hi], Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨i, S, hSsub, hmul, Or.inr ⟨hSne, rfl⟩⟩

lemma tagLevel_invariant :
    ∀ w : ℕ,
      (∑ u ∈ Icc 1 w, (Tset u).card * (u : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 70) ∧
      (∀ u₁ u₂, 1 ≤ u₁ → u₁ < u₂ → u₂ ≤ w → Disjoint (Tset u₁) (Tset u₂)) ∧
      (∀ u, 1 ≤ u → u ≤ w →
        (∀ τ ∈ Tset u, qLevel u τ ∈ primesWindow u) ∧
        Set.InjOn (qLevel u) (Tset u : Set ℕ) ∧
        (∀ v, 1 ≤ v → v < u → ∀ γ ∈ Tset v, ∀ τ ∈ Tset u, qLevel u τ ≠ qLevel v γ)) := by
  classical
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · refine ⟨by simp, fun u₁ u₂ h1 hlt h2 ↦ by omega, fun u h1 h2 ↦ by omega⟩
    · obtain ⟨hS_prev, hdisj_prev, hq_prev⟩ := ih (w - 1) (by omega)
      let Tprev (m : ℕ) : ℕ → Finset ℕ := fun u ↦ if u < m then Tset u else ∅
      let qprev (m : ℕ) : ℕ → ℕ := lookupPrime m (fun u _ ↦ tagLevel u)
      have hbiU_eq {m : ℕ} (hm : 1 ≤ m) :
          (Icc 1 (m - 1)).biUnion (Tprev m) = (Icc 1 (m - 1)).biUnion Tset :=
        biUnion_congr rfl fun u hu ↦ if_pos (by have := (mem_Icc.mp hu).2; omega)
      have hlookup_eq {m u : ℕ} (hm : m ≤ w) (hu1 : 1 ≤ u) (hum : u < m)
          {γ : ℕ} (hγ : γ ∈ Tset u) : qprev m γ = qLevel u γ := by
        have hex : ∃ u' : Fin m, 1 ≤ u'.1 ∧ γ ∈ (tagLevel u'.1).1 := ⟨⟨u, hum⟩, hu1, hγ⟩
        simp only [qprev, lookupPrime, dif_pos hex]
        set u' := Classical.choose hex
        obtain ⟨hu'1, hγ'⟩ : 1 ≤ u'.1 ∧ γ ∈ Tset u'.1 := Classical.choose_spec hex
        have heq_u : u'.1 = u := by
          rcases lt_trichotomy u'.1 u with hlt | heq | hgt
          · exact (disjoint_left.mp (hdisj_prev u'.1 u hu'1 hlt (by omega)) hγ' hγ).elim
          · exact heq
          · exact (disjoint_left.mp (hdisj_prev u u'.1 hu1 hgt (by omega)) hγ hγ').elim
        rw [heq_u]; rfl
      have hqprev_pos {m : ℕ} (hm1 : 1 ≤ m) (hmw : m ≤ w) :
          ∀ γ ∈ (Icc 1 (m - 1)).biUnion (Tprev m), 1 ≤ qprev m γ := by
        rw [hbiU_eq hm1]
        intro γ hγ
        obtain ⟨v, hv, hγv⟩ := mem_biUnion.mp hγ
        obtain ⟨hv1, hvm⟩ := mem_Icc.mp hv
        rw [hlookup_eq hmw hv1 (by omega) hγv]
        exact (mem_filter.mp ((hq_prev v hv1 (by omega)).1 γ hγv)).2.one_le

      let Tlt : Finset ℕ := (Icc 1 (w - 1)).biUnion Tset
      have hdecode_u {u : ℕ} (hu1 : 1 ≤ u) (huw : u ≤ w) {τ : ℕ} (hτ : τ ∈ Tset u) :
          ∃ i : I₀, ∃ S : Finset ℕ,
            S ⊆ Tlt ∧ W₀ i * (∏ γ ∈ S, qprev w γ) = u ∧
            ((S = ∅ ∧ τ = mkBaseTag i) ∨ (S.Nonempty ∧ τ = mkStepTag i S)) := by
        rw [Tset_eq hu1] at hτ
        obtain ⟨i, S, hSsub, hmul, hform⟩ := decode_tag_eq hu1 (hqprev_pos hu1 huw) hτ
        rw [hbiU_eq hu1] at hSsub
        have hSsub_w : S ⊆ Tlt := fun γ hγ ↦ by
          obtain ⟨v, hv, hγv⟩ := mem_biUnion.mp (hSsub hγ)
          exact mem_biUnion.mpr ⟨v, Icc_subset_Icc_right (by omega) hv, hγv⟩
        have hprod_eq : ∏ γ ∈ S, qprev u γ = ∏ γ ∈ S, qprev w γ := by
          refine prod_congr rfl fun γ hγ ↦ ?_
          obtain ⟨v, hv, hγv⟩ := mem_biUnion.mp (hSsub hγ)
          obtain ⟨hv1, hvu⟩ := mem_Icc.mp hv
          rw [hlookup_eq huw hv1 (by omega) hγv, hlookup_eq le_rfl hv1 (by omega) hγv]
        exact ⟨i, S, hSsub_w, hprod_eq ▸ hmul, hform⟩

      have hdisj_w : ∀ u₁ u₂, 1 ≤ u₁ → u₁ < u₂ → u₂ ≤ w → Disjoint (Tset u₁) (Tset u₂) := by
        intro u₁ u₂ hu₁ hlt hu₂
        refine disjoint_left.mpr fun τ hτ₁ hτ₂ ↦ ?_
        obtain ⟨i₁, S₁, _, hm₁, hf₁⟩ := hdecode_u hu₁ (by omega) hτ₁
        obtain ⟨i₂, S₂, _, hm₂, hf₂⟩ := hdecode_u (by omega) hu₂ hτ₂
        have heq_iS : i₁ = i₂ ∧ S₁ = S₂ := by
          rcases hf₁ with ⟨rfl, h1⟩ | ⟨_, h1⟩ <;> rcases hf₂ with ⟨rfl, h2⟩ | ⟨_, h2⟩
          · exact ⟨mkBaseTag_inj (h1.symm.trans h2), rfl⟩
          · exact (mkBaseTag_ne_mkStepTag i₁ i₂ S₂ (h1.symm.trans h2)).elim
          · exact (mkBaseTag_ne_mkStepTag i₂ i₁ S₁ (h2.symm.trans h1)).elim
          · exact mkStepTag_inj (h1.symm.trans h2)
        rcases heq_iS with ⟨rfl, rfl⟩
        omega

      have hS_w : ∑ u ∈ Icc 1 w, (Tset u).card * (u : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 70 := by
        let Allw : Finset ℕ := (Icc 1 w).biUnion Tset
        have hpair_disj : (Icc 1 w : Set ℕ).PairwiseDisjoint Tset := fun u₁ h1 u₂ h2 hne ↦ by
          rcases lt_trichotomy u₁ u₂ with h | h | h
          · exact hdisj_w u₁ u₂ (mem_Icc.mp h1).1 h (mem_Icc.mp h2).2
          · exact (hne h).elim
          · exact (hdisj_w u₂ u₁ (mem_Icc.mp h2).1 h (mem_Icc.mp h1).2).symm
        have hex_dec (τ : Allw) : ∃ p : I₀ × Finset ℕ,
            p.2 ⊆ Tlt ∧
            ((p.2 = ∅ ∧ τ.1 = mkBaseTag p.1) ∨ (p.2.Nonempty ∧ τ.1 = mkStepTag p.1 p.2)) := by
          obtain ⟨u, hu, hτu⟩ := mem_biUnion.mp τ.2
          obtain ⟨i, S, hSsub, _, hform⟩ := hdecode_u (mem_Icc.mp hu).1 (mem_Icc.mp hu).2 hτu
          exact ⟨(i, S), hSsub, hform⟩
        let dec : Allw → I₀ × Finset ℕ := fun τ ↦ Classical.choose (hex_dec τ)
        have hdec_spec (τ : Allw) := Classical.choose_spec (hex_dec τ)
        have hdec_inj : Function.Injective dec := by
          intro τ₁ τ₂ heq
          have hs1 : (dec τ₁).2 = ∅ ∧ τ₁.1 = mkBaseTag (dec τ₁).1 ∨
              (dec τ₁).2.Nonempty ∧ τ₁.1 = mkStepTag (dec τ₁).1 (dec τ₁).2 := (hdec_spec τ₁).2
          have hs2 : (dec τ₂).2 = ∅ ∧ τ₂.1 = mkBaseTag (dec τ₂).1 ∨
              (dec τ₂).2.Nonempty ∧ τ₂.1 = mkStepTag (dec τ₂).1 (dec τ₂).2 := (hdec_spec τ₂).2
          rw [heq] at hs1
          apply Subtype.ext
          rcases hs1 with ⟨he, h1⟩ | ⟨hne, h1⟩ <;> rcases hs2 with ⟨he', h2⟩ | ⟨hne', h2⟩
          · rw [h1, h2]
          · rw [he] at hne'; exact (not_nonempty_empty hne').elim
          · rw [he'] at hne; exact (not_nonempty_empty hne).elim
          · rw [h1, h2]
        have hdec_wt {u : ℕ} (hu1 : 1 ≤ u) (huw : u ≤ w) {τ : ℕ} (hτ : τ ∈ Tset u)
            (hτA : τ ∈ Allw) :
            W₀ (dec ⟨τ, hτA⟩).1 * (∏ γ ∈ (dec ⟨τ, hτA⟩).2, qprev w γ) = u := by
          obtain ⟨i, S, _, hmul, hform⟩ := hdecode_u hu1 huw hτ
          have hs := (hdec_spec ⟨τ, hτA⟩).2
          have heq : (dec ⟨τ, hτA⟩).1 = i ∧ (dec ⟨τ, hτA⟩).2 = S := by
            rcases hs with ⟨he, h1⟩ | ⟨_, h1⟩ <;> rcases hform with ⟨rfl, h2⟩ | ⟨_, h2⟩
            · exact ⟨mkBaseTag_inj (h1.symm.trans h2), he⟩
            · exact (mkBaseTag_ne_mkStepTag _ _ _ (h1.symm.trans h2)).elim
            · exact (mkBaseTag_ne_mkStepTag _ _ _ (h2.symm.trans h1)).elim
            · exact mkStepTag_inj (h1.symm.trans h2)
          rw [heq.1, heq.2, hmul]
        let wtPair : I₀ × Finset ℕ → ℝ := fun p ↦
          (W₀ p.1 : ℝ) ^ (-(3 / 4 : ℝ)) * ∏ γ ∈ p.2, (qprev w γ : ℝ) ^ (-(3 / 4 : ℝ))
        have hqprev_rpos {γ : ℕ} (hγ : γ ∈ Tlt) : (0 : ℝ) < (qprev w γ : ℝ) := by
          have := hqprev_pos hw le_rfl γ (by rwa [hbiU_eq hw])
          exact Nat.cast_pos.mpr this
        have hS_rewrite : ∑ u ∈ Icc 1 w, (Tset u).card * (u : ℝ) ^ (-(3 / 4 : ℝ)) =
            ∑ p ∈ univ.image dec, wtPair p := by
          rw [sum_image fun a _ b _ h ↦ hdec_inj h]
          let gAll (τ : ℕ) : ℝ := if hA : τ ∈ Allw then wtPair (dec ⟨τ, hA⟩) else 0
          have h1 : ∑ u ∈ Icc 1 w, (Tset u).card * (u : ℝ) ^ (-(3 / 4 : ℝ)) =
              ∑ u ∈ Icc 1 w, ∑ τ ∈ Tset u, gAll τ := by
            refine sum_congr rfl fun u hu ↦ ?_
            have hterm_u : ∀ τ ∈ Tset u, gAll τ = (u : ℝ) ^ (-(3 / 4 : ℝ)) := by
              intro τ hτ
              have hA : τ ∈ Allw := mem_biUnion.mpr ⟨u, hu, hτ⟩
              simp only [gAll, dif_pos hA]
              have hmul := hdec_wt (mem_Icc.mp hu).1 (mem_Icc.mp hu).2 hτ hA
              have hprod_rpow : ∀ (A : Finset ℕ), (∀ γ ∈ A, 0 ≤ (qprev w γ : ℝ)) →
                  (∏ γ ∈ A, (qprev w γ : ℝ)) ^ (-(3 / 4 : ℝ)) =
                    ∏ γ ∈ A, (qprev w γ : ℝ) ^ (-(3 / 4 : ℝ)) := by
                intro A
                induction A using Finset.induction_on with
                | empty => intro _; simp
                | @insert a s has ihA =>
                  intro hnn
                  rw [prod_insert has, prod_insert has,
                    Real.mul_rpow (hnn a (mem_insert_self a s))
                      (prod_nonneg fun γ hγ ↦ hnn γ (mem_insert_of_mem hγ)),
                    ihA fun γ hγ ↦ hnn γ (mem_insert_of_mem hγ)]
              rw [← hmul, Nat.cast_mul, Nat.cast_prod,
                Real.mul_rpow (Nat.cast_nonneg _)
                  (prod_nonneg fun γ _ ↦ Nat.cast_nonneg _),
                hprod_rpow _ fun γ _ ↦ Nat.cast_nonneg _]
            rw [sum_congr rfl hterm_u, sum_const, nsmul_eq_mul]
          have h2 : ∑ u ∈ Icc 1 w, ∑ τ ∈ Tset u, gAll τ = ∑ τ ∈ Allw, gAll τ :=
            (sum_biUnion hpair_disj).symm
          have hlhs : ∑ τ : Allw, wtPair (dec τ) = ∑ τ ∈ Allw, gAll τ := by
            rw [univ_eq_attach, ← sum_attach Allw gAll]
            exact sum_congr rfl fun τ _ ↦ by simp only [gAll, dif_pos τ.2]
          rw [h1, h2, ← hlhs]
        let Fw : Finset I₀ := univ.image fun τ : Allw ↦ (dec τ).1
        have hbox : ∑ p ∈ univ.image dec, wtPair p ≤
            (∑ i ∈ Fw, (W₀ i : ℝ) ^ (-(3 / 4 : ℝ))) *
              ∏ γ ∈ Tlt, (1 + (qprev w γ : ℝ) ^ (-(3 / 4 : ℝ))) := by
          have hsub : univ.image dec ⊆ Fw ×ˢ Tlt.powerset := by
            intro p hp
            obtain ⟨τ, _, rfl⟩ := mem_image.mp hp
            exact mem_product.mpr ⟨mem_image_of_mem _ (mem_univ τ),
              mem_powerset.mpr (hdec_spec τ).1⟩
          calc
            ∑ p ∈ univ.image dec, wtPair p
              ≤ ∑ p ∈ Fw ×ˢ Tlt.powerset, wtPair p :=
                sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ by
                  simp only [wtPair]
                  exact mul_nonneg (by positivity) (prod_nonneg fun _ _ ↦
                    Real.rpow_nonneg (Nat.cast_nonneg _) _)
            _ = (∑ i ∈ Fw, (W₀ i : ℝ) ^ (-(3 / 4 : ℝ))) *
                  ∑ S ∈ Tlt.powerset, ∏ γ ∈ S, (qprev w γ : ℝ) ^ (-(3 / 4 : ℝ)) := by
                simp only [wtPair, sum_product, ← mul_sum, ← sum_mul]
            _ = (∑ i ∈ Fw, (W₀ i : ℝ) ^ (-(3 / 4 : ℝ))) *
                  ∏ γ ∈ Tlt, (1 + (qprev w γ : ℝ) ^ (-(3 / 4 : ℝ))) := by
                rw [prod_one_add]
        have hprod_le2 : ∏ γ ∈ Tlt, (1 + (qprev w γ : ℝ) ^ (-(3 / 4 : ℝ))) ≤ 2 := by
          have hexp1 : ∏ γ ∈ Tlt, (1 + (qprev w γ : ℝ) ^ (-(3 / 4 : ℝ))) ≤
              Real.exp (∑ γ ∈ Tlt, (qprev w γ : ℝ) ^ (-(3 / 4 : ℝ))) := by
            rw [Real.exp_sum]
            refine prod_le_prod₀ (fun γ _ ↦ by positivity) fun γ _ ↦ ?_
            linarith [Real.add_one_le_exp ((qprev w γ : ℝ) ^ (-(3 / 4 : ℝ)))]
          have hpair_lt : (Icc 1 (w - 1) : Set ℕ).PairwiseDisjoint Tset :=
            hpair_disj.subset (coe_subset.mpr (Icc_subset_Icc_right (by omega)))
          have hsum_lt : ∑ γ ∈ Tlt, (qprev w γ : ℝ) ^ (-(3 / 4 : ℝ)) ≤
              (1024 : ℝ) ^ (-(3 / 4 : ℝ)) *
                ∑ u ∈ Icc 1 (w - 1), (Tset u).card * (u : ℝ) ^ (-(3 / 4 : ℝ)) := by
            rw [show Tlt = (Icc 1 (w - 1)).biUnion Tset from rfl, sum_biUnion hpair_lt, mul_sum]
            refine sum_le_sum fun u hu ↦ ?_
            obtain ⟨hu1, huw1⟩ := mem_Icc.mp hu
            calc
              ∑ γ ∈ Tset u, (qprev w γ : ℝ) ^ (-(3 / 4 : ℝ))
                ≤ ∑ _γ ∈ Tset u, (1024 * (u : ℝ)) ^ (-(3 / 4 : ℝ)) := by
                  refine sum_le_sum fun γ hγ ↦ ?_
                  rw [hlookup_eq le_rfl hu1 (by omega) hγ]
                  have hgt := (mem_Ioc.mp (mem_filter.mp
                    ((hq_prev u hu1 huw1).1 γ hγ)).1).1
                  have hgtR : 1024 * (u : ℝ) ≤ (qLevel u γ : ℝ) := by
                    exact_mod_cast hgt.le
                  exact Real.rpow_le_rpow_of_nonpos (by positivity) hgtR (by norm_num)
              _ = (1024 : ℝ) ^ (-(3 / 4 : ℝ)) * ((Tset u).card * (u : ℝ) ^ (-(3 / 4 : ℝ))) := by
                  rw [sum_const, nsmul_eq_mul,
                    Real.mul_rpow (by norm_num) (Nat.cast_nonneg u)]; ring
          have hexp_arg : ∑ γ ∈ Tlt, (qprev w γ : ℝ) ^ (-(3 / 4 : ℝ)) ≤ Real.log 2 := by
            calc
              ∑ γ ∈ Tlt, (qprev w γ : ℝ) ^ (-(3 / 4 : ℝ))
                ≤ (1024 : ℝ) ^ (-(3 / 4 : ℝ)) * 70 :=
                  hsum_lt.trans (mul_le_mul_of_nonneg_left hS_prev (by positivity))
              _ = 70 * (1024 : ℝ) ^ (-(3 / 4 : ℝ)) := mul_comm _ _
              _ ≤ Real.log 2 := calibration_one
          calc
            ∏ γ ∈ Tlt, (1 + (qprev w γ : ℝ) ^ (-(3 / 4 : ℝ)))
              ≤ Real.exp (Real.log 2) := hexp1.trans (Real.exp_le_exp.mpr hexp_arg)
            _ = 2 := Real.exp_log (by norm_num)
        rw [hS_rewrite]
        calc
          ∑ p ∈ univ.image dec, wtPair p
            ≤ 35 * 2 := hbox.trans (mul_le_mul (sum_W₀_rpow_le Fw) hprod_le2
                (prod_nonneg fun _ _ ↦ by positivity) (by norm_num))
          _ = 70 := by norm_num

      let avail : Finset ℕ := primesWindow w \ (Tlt.image (qprev w))
      have hcard_avail : (Tset w).card ≤ avail.card := by
        have htot_R : ((Tlt.card + (Tset w).card : ℕ) : ℝ) ≤ 70 * (w : ℝ) ^ (3 / 4 : ℝ) := by
          have hpair_lt : (Icc 1 (w - 1) : Set ℕ).PairwiseDisjoint Tset :=
            fun u₁ h1 u₂ h2 hne ↦ by
              rcases lt_trichotomy u₁ u₂ with h | h | h
              · exact hdisj_w u₁ u₂ (mem_Icc.mp h1).1 h (by have := (mem_Icc.mp h2).2; omega)
              · exact (hne h).elim
              · exact (hdisj_w u₂ u₁ (mem_Icc.mp h2).1 h (by have := (mem_Icc.mp h1).2; omega)).symm
          have hsp : Icc 1 w = insert w (Icc 1 (w - 1)) := by
            ext u; simp only [mem_Icc, mem_insert]; omega
          have hnot : w ∉ Icc 1 (w - 1) := by simp; omega
          have hsum_cards : Tlt.card + (Tset w).card = ∑ u ∈ Icc 1 w, (Tset u).card := by
            rw [hsp, sum_insert hnot, show Tlt = (Icc 1 (w - 1)).biUnion Tset from rfl,
              card_biUnion hpair_lt, add_comm]
          rw [hsum_cards, Nat.cast_sum]
          calc
            ∑ u ∈ Icc 1 w, ((Tset u).card : ℝ)
              ≤ ∑ u ∈ Icc 1 w, (w : ℝ) ^ (3 / 4 : ℝ) *
                  ((Tset u).card * (u : ℝ) ^ (-(3 / 4 : ℝ))) := by
                refine sum_le_sum fun u hu ↦ ?_
                obtain ⟨hu1, huw⟩ := mem_Icc.mp hu
                have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu1
                have h1 : (1 : ℝ) ≤ (w : ℝ) ^ (3 / 4 : ℝ) * (u : ℝ) ^ (-(3 / 4 : ℝ)) := by
                  have hle : (w : ℝ) ^ (-(3 / 4 : ℝ)) ≤ (u : ℝ) ^ (-(3 / 4 : ℝ)) :=
                    Real.rpow_le_rpow_of_nonpos hu_pos (Nat.cast_le.mpr huw) (by norm_num)
                  calc
                    (1 : ℝ) = (w : ℝ) ^ (3 / 4 : ℝ) * (w : ℝ) ^ (-(3 / 4 : ℝ)) := by
                      rw [← Real.rpow_add (by positivity)]; simp
                    _ ≤ (w : ℝ) ^ (3 / 4 : ℝ) * (u : ℝ) ^ (-(3 / 4 : ℝ)) :=
                      mul_le_mul_of_nonneg_left hle (by positivity)
                calc
                  ((Tset u).card : ℝ) = ((Tset u).card : ℝ) * 1 := (mul_one _).symm
                  _ ≤ ((Tset u).card : ℝ) * ((w : ℝ) ^ (3 / 4 : ℝ) * (u : ℝ) ^ (-(3 / 4 : ℝ))) :=
                    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
                  _ = _ := by ring
            _ = (w : ℝ) ^ (3 / 4 : ℝ) *
                  ∑ u ∈ Icc 1 w, (Tset u).card * (u : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [← mul_sum]
            _ ≤ (w : ℝ) ^ (3 / 4 : ℝ) * 70 :=
                mul_le_mul_of_nonneg_left hS_w (by positivity)
            _ = 70 * (w : ℝ) ^ (3 / 4 : ℝ) := mul_comm _ _
        have hcheb : 4 * (1024 * (w : ℝ)) / Real.log (16384 * (w : ℝ)) ≤
            ((primesWindow w).card : ℝ) := by
          have hc := card_primes_Ioc_ge (n := 1024 * w) (by omega)
          have h16 : 16 * (1024 * w) = 16384 * w := by omega
          have h1 : ((1024 * w : ℕ) : ℝ) = 1024 * (w : ℝ) := by push_cast; ring
          have h2 : (16 : ℝ) * (1024 * (w : ℝ)) = 16384 * (w : ℝ) := by ring
          rw [h16] at hc; rw [h1, h2] at hc
          exact hc
        have hlt_nat : Tlt.card + (Tset w).card < (primesWindow w).card := by
          exact_mod_cast (lt_of_le_of_lt htot_R (lt_of_lt_of_le (calibration_two hw) hcheb))
        have hused_le : (Tlt.image (qprev w)).card ≤ Tlt.card := card_image_le
        have hsdiff_ge : (primesWindow w).card - (Tlt.image (qprev w)).card ≤ avail.card :=
          le_card_sdiff _ _
        omega
      have hspec_w := tagLevel_eq_pos hw hcard_avail
      refine ⟨hS_w, hdisj_w, fun u hu1 huw ↦ ?_⟩
      rcases lt_or_eq_of_le huw with hlt | rfl
      · exact hq_prev u hu1 (by omega)
      · refine ⟨fun τ hτ ↦ (mem_sdiff.mp (hspec_w.1 τ hτ)).1, hspec_w.2,
          fun v hv1 hvw γ hγ τ hτ heq ↦ ?_⟩
        have hnot := (mem_sdiff.mp (hspec_w.1 τ hτ)).2
        have hγ_lt : γ ∈ Tlt := mem_biUnion.mpr ⟨v, mem_Icc.mpr ⟨hv1, by omega⟩, hγ⟩
        have hqeq : qprev u γ = qLevel v γ := hlookup_eq le_rfl hv1 hvw hγ
        exact hnot (mem_image.mpr ⟨γ, hγ_lt, hqeq.trans heq.symm⟩)

def ValidTag (τ : ℕ) : Prop := ∃ w : ℕ, 1 ≤ w ∧ τ ∈ Tset w

lemma validTag_unique {τ w₁ w₂ : ℕ} (h1 : 1 ≤ w₁) (hm1 : τ ∈ Tset w₁)
    (h2 : 1 ≤ w₂) (hm2 : τ ∈ Tset w₂) : w₁ = w₂ := by
  rcases lt_trichotomy w₁ w₂ with hlt | heq | hgt
  · exact (disjoint_left.mp ((tagLevel_invariant w₂).2.1 w₁ w₂ h1 hlt le_rfl) hm1 hm2).elim
  · exact heq
  · exact (disjoint_left.mp ((tagLevel_invariant w₁).2.1 w₂ w₁ h2 hgt le_rfl) hm2 hm1).elim

noncomputable def tagWt (τ : ℕ) : ℕ :=
  open scoped Classical in
  if h : ValidTag τ then Classical.choose h else 0

lemma tagWt_eq {τ w : ℕ} (hw : 1 ≤ w) (hm : τ ∈ Tset w) : tagWt τ = w := by
  have hex : ValidTag τ := ⟨w, hw, hm⟩
  simp only [tagWt, dif_pos hex]
  obtain ⟨hw', hm'⟩ := Classical.choose_spec hex
  exact validTag_unique hw' hm' hw hm

noncomputable def tagPrime (τ : ℕ) : ℕ := qLevel (tagWt τ) τ

lemma tagPrime_spec {τ : ℕ} (hτ : ValidTag τ) :
    1 ≤ tagWt τ ∧ (tagPrime τ).Prime ∧
    1024 * tagWt τ < tagPrime τ ∧ tagPrime τ ≤ 16384 * tagWt τ := by
  obtain ⟨w, hw, hm⟩ := hτ
  have hweq := tagWt_eq hw hm
  have hwin := ((tagLevel_invariant w).2.2 w hw le_rfl).1 τ hm
  obtain ⟨hI, hpr⟩ := mem_filter.mp hwin
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hI
  simp only [tagPrime, hweq]
  exact ⟨hw, hpr, hlo, hhi⟩

lemma tagPrime_inj {τ₁ τ₂ : ℕ} (h1 : ValidTag τ₁) (h2 : ValidTag τ₂)
    (heq : tagPrime τ₁ = tagPrime τ₂) : τ₁ = τ₂ := by
  obtain ⟨w₁, hw₁, hm₁⟩ := h1
  obtain ⟨w₂, hw₂, hm₂⟩ := h2
  simp only [tagPrime, tagWt_eq hw₁ hm₁, tagWt_eq hw₂ hm₂] at heq
  rcases lt_trichotomy w₁ w₂ with hlt | rfl | hgt
  · exact (((tagLevel_invariant w₂).2.2 w₂ hw₂ le_rfl).2.2 w₁ hw₁ hlt τ₁ hm₁ τ₂ hm₂ heq.symm).elim
  · exact ((tagLevel_invariant w₁).2.2 w₁ hw₁ le_rfl).2.1 (mem_coe.mpr hm₁) (mem_coe.mpr hm₂) heq
  · exact (((tagLevel_invariant w₁).2.2 w₁ hw₁ le_rfl).2.2 w₂ hw₂ hgt τ₂ hm₂ τ₁ hm₁ heq).elim

lemma validTag_base (i : I₀) :
    ValidTag (mkBaseTag i) ∧ tagWt (mkBaseTag i) = W₀ i := by
  set w := W₀ i
  have hw : 1 ≤ w := W₀_pos i
  have hpos : ∀ γ ∈ (Icc 1 (w - 1)).biUnion (fun u ↦ if u < w then Tset u else ∅),
      1 ≤ lookupPrime w (fun u _ ↦ tagLevel u) γ := by
    intro γ hγ
    obtain ⟨u, hu, hγu⟩ := mem_biUnion.mp hγ
    obtain ⟨hu1, huw1⟩ := mem_Icc.mp hu
    have hult : u < w := by omega
    rw [if_pos hult] at hγu
    have hex : ∃ u' : Fin w, 1 ≤ u'.1 ∧ γ ∈ (tagLevel u'.1).1 := ⟨⟨u, hult⟩, hu1, hγu⟩
    simp only [lookupPrime, dif_pos hex]
    set u' := Classical.choose hex
    obtain ⟨hu'1, hγ'⟩ : 1 ≤ u'.1 ∧ γ ∈ Tset u'.1 := Classical.choose_spec hex
    exact (mem_filter.mp (((tagLevel_invariant w).2.2 u' hu'1 (by omega)).1 γ hγ')).2.one_le
  have hmem : mkBaseTag i ∈ Tset w := by
    rw [Tset_eq hw, mem_buildTagSet hw hpos]
    exact Or.inl ⟨i, rfl, rfl⟩
  exact ⟨⟨w, hw, hmem⟩, tagWt_eq hw hmem⟩

lemma validTag_step (i : I₀) {S : Finset ℕ} (hSne : S.Nonempty)
    (hSval : ∀ γ ∈ S, ValidTag γ) :
    let w := W₀ i * ∏ γ ∈ S, tagPrime γ
    ValidTag (mkStepTag i S) ∧ tagWt (mkStepTag i S) = w := by
  set d : ℕ := ∏ γ ∈ S, tagPrime γ
  set w : ℕ := W₀ i * d
  have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr
    (prod_ne_zero_iff.mpr fun γ hγ ↦ (tagPrime_spec (hSval γ hγ)).2.1.ne_zero)
  have hw : 1 ≤ w := Nat.mul_pos (W₀_pos i) hd_pos
  have hpos : ∀ γ ∈ (Icc 1 (w - 1)).biUnion (fun u ↦ if u < w then Tset u else ∅),
      1 ≤ lookupPrime w (fun u _ ↦ tagLevel u) γ := by
    intro γ hγ
    obtain ⟨u, hu, hγu⟩ := mem_biUnion.mp hγ
    obtain ⟨hu1, huw1⟩ := mem_Icc.mp hu
    have hult : u < w := by omega
    rw [if_pos hult] at hγu
    have hex : ∃ u' : Fin w, 1 ≤ u'.1 ∧ γ ∈ (tagLevel u'.1).1 := ⟨⟨u, hult⟩, hu1, hγu⟩
    simp only [lookupPrime, dif_pos hex]
    set u' := Classical.choose hex
    obtain ⟨hu'1, hγ'⟩ : 1 ≤ u'.1 ∧ γ ∈ Tset u'.1 := Classical.choose_spec hex
    exact (mem_filter.mp (((tagLevel_invariant w).2.2 u' hu'1 (by omega)).1 γ hγ')).2.one_le
  have hγ_lt {γ : ℕ} (hγ : γ ∈ S) : tagWt γ < w := by
    have hsp := tagPrime_spec (hSval γ hγ)
    have hle_d : tagPrime γ ≤ d := Nat.le_of_dvd hd_pos (dvd_prod_of_mem _ hγ)
    have hd_w : d ≤ w := Nat.le_mul_of_pos_left d (W₀_pos i)
    omega
  have hSsub : S ⊆ (Icc 1 (w - 1)).biUnion (fun u ↦ if u < w then Tset u else ∅) := by
    intro γ hγ
    obtain ⟨u, hu, hγu⟩ := hSval γ hγ
    have hu_eq : tagWt γ = u := tagWt_eq hu hγu
    have hult : u < w := hu_eq ▸ hγ_lt hγ
    exact mem_biUnion.mpr ⟨u, mem_Icc.mpr ⟨hu, by omega⟩, by rwa [if_pos hult]⟩
  have hprod_eq : ∏ γ ∈ S, lookupPrime w (fun u _ ↦ tagLevel u) γ = d := by
    refine prod_congr rfl fun γ hγ ↦ ?_
    obtain ⟨u, hu, hγu⟩ := hSval γ hγ
    have hu_eq : tagWt γ = u := tagWt_eq hu hγu
    have hult : u < w := hu_eq ▸ hγ_lt hγ
    have hex : ∃ u' : Fin w, 1 ≤ u'.1 ∧ γ ∈ (tagLevel u'.1).1 := ⟨⟨u, hult⟩, hu, hγu⟩
    simp only [lookupPrime, dif_pos hex, tagPrime, hu_eq]
    set u' := Classical.choose hex
    obtain ⟨hu'1, hγ'⟩ : 1 ≤ u'.1 ∧ γ ∈ Tset u'.1 := Classical.choose_spec hex
    have heq_u : u'.1 = u := validTag_unique hu'1 hγ' hu hγu
    change qLevel u'.1 γ = qLevel u γ
    rw [heq_u]
  have hmem : mkStepTag i S ∈ Tset w := by
    rw [Tset_eq hw, mem_buildTagSet hw hpos]
    exact Or.inr ⟨i, S, hSsub, hSne, by rw [hprod_eq], rfl⟩
  exact ⟨⟨w, hw, hmem⟩, tagWt_eq hw hmem⟩

lemma prod_distinct_primes_dvd {S : Finset ℕ} {f : ℕ → ℕ} {m : ℕ}
    (hpr : ∀ τ ∈ S, (f τ).Prime) (hinj : Set.InjOn f (S : Set ℕ))
    (hdvd : ∀ τ ∈ S, f τ ∣ m) : (∏ τ ∈ S, f τ) ∣ m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [prod_insert has]
    have ha_pr := hpr a (mem_insert_self a s)
    have hs_pr : ∀ τ ∈ s, (f τ).Prime := fun τ hτ ↦ hpr τ (mem_insert_of_mem hτ)
    have hcop : Nat.Coprime (f a) (∏ τ ∈ s, f τ) :=
      nat_coprime_prod_right fun τ hτ ↦ (ha_pr.coprime_iff_not_dvd).mpr fun hd ↦ by
        have heq := ((hs_pr τ hτ).dvd_iff_eq ha_pr.ne_one).mp hd
        have := hinj (mem_coe.mpr (mem_insert_self a s))
          (mem_coe.mpr (mem_insert_of_mem hτ)) heq.symm
        exact has (this ▸ hτ)
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (mem_insert_self a s))
      (ih hs_pr (hinj.mono (coe_subset.mpr (subset_insert a s)))
        fun τ hτ ↦ hdvd τ (mem_insert_of_mem hτ))

lemma prime_tag_synthesis (M : I₀ → Set ℕ)
    (hM_sqf : ∀ i : I₀, ∀ m ∈ M i, 1 ≤ m ∧ Squarefree m)
    (hM_prim : ∀ i : I₀, ∀ m₁ ∈ M i, ∀ m₂ ∈ M i, m₁ ≠ m₂ → ¬ m₁ ∣ m₂) :
    ∃ Φ : (Σ i : I₀, M i) → ℕ,
      (∀ x : Σ i : I₀, M i, 2 ≤ Φ x ∧ Φ x ≤ 16384 * W₀ x.1 * (x.2 : ℕ)) ∧
      ∀ x y : Σ i : I₀, M i, Φ x ∣ Φ y → x = y := by
  classical
  let Sm (m : ℕ) : Finset ℕ :=
    m.primeFactors.biUnion fun p ↦
      if h : ∃ τ : ℕ, ValidTag τ ∧ tagPrime τ = p then {Classical.choose h} else ∅
  have hmem_Sm {m : ℕ} (hm0 : m ≠ 0) (τ : ℕ) :
      τ ∈ Sm m ↔ ValidTag τ ∧ tagPrime τ ∣ m := by
    simp only [Sm, mem_biUnion]
    constructor
    · rintro ⟨p, hpf, hmem⟩
      by_cases h : ∃ τ' : ℕ, ValidTag τ' ∧ tagPrime τ' = p
      · rw [dif_pos h, mem_singleton] at hmem
        obtain ⟨hv, hpeq⟩ := Classical.choose_spec h
        subst hmem
        exact ⟨hv, hpeq.symm ▸ (Nat.mem_primeFactors.mp hpf).2.1⟩
      · rw [dif_neg h] at hmem; simp at hmem
    · rintro ⟨hv, hdvd⟩
      have hpr := (tagPrime_spec hv).2.1
      have hex : ∃ τ' : ℕ, ValidTag τ' ∧ tagPrime τ' = tagPrime τ := ⟨τ, hv, rfl⟩
      refine ⟨tagPrime τ, Nat.mem_primeFactors.mpr ⟨hpr, hdvd, hm0⟩, ?_⟩
      rw [dif_pos hex, mem_singleton]
      obtain ⟨hv', heq⟩ := Classical.choose_spec hex
      exact tagPrime_inj hv hv' heq.symm
  let Dm (m : ℕ) : ℕ := ∏ τ ∈ Sm m, tagPrime τ
  have hDm_dvd {m : ℕ} (hm : 1 ≤ m) : Dm m ∣ m ∧ 1 ≤ Dm m := by
    have hm0 : m ≠ 0 := by omega
    refine ⟨prod_distinct_primes_dvd
      (fun τ hτ ↦ (tagPrime_spec ((hmem_Sm hm0 τ).mp hτ).1).2.1)
      (fun τ₁ h1 τ₂ h2 heq ↦ tagPrime_inj ((hmem_Sm hm0 τ₁).mp (mem_coe.mp h1)).1
        ((hmem_Sm hm0 τ₂).mp (mem_coe.mp h2)).1 heq)
      (fun τ hτ ↦ ((hmem_Sm hm0 τ).mp hτ).2),
      Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun τ hτ ↦
        (tagPrime_spec ((hmem_Sm hm0 τ).mp hτ).1).2.1.ne_zero)⟩
  have hm1_free {m : ℕ} (hm : 1 ≤ m) (hsq : Squarefree m) {σ : ℕ} (hσ : ValidTag σ) :
      ¬ tagPrime σ ∣ m / Dm m := by
    intro hdvd
    have hD := (hDm_dvd hm).1
    have hmul : Dm m * (m / Dm m) = m := Nat.mul_div_cancel' hD
    have hσm : tagPrime σ ∣ m := hmul ▸ dvd_mul_of_dvd_right hdvd (Dm m)
    have hσS : σ ∈ Sm m := (hmem_Sm (by omega) σ).mpr ⟨hσ, hσm⟩
    have hσD : tagPrime σ ∣ Dm m := dvd_prod_of_mem _ hσS
    have hsq_dvd : tagPrime σ * tagPrime σ ∣ m := hmul ▸ mul_dvd_mul hσD hdvd
    exact (tagPrime_spec hσ).2.1.not_isUnit (hsq (tagPrime σ) hsq_dvd)
  let τFn (i : I₀) (m : ℕ) : ℕ :=
    if (Sm m).Nonempty then mkStepTag i (Sm m) else mkBaseTag i
  have hτFn_spec (i : I₀) {m : ℕ} (hm : 1 ≤ m) :
      ValidTag (τFn i m) ∧ tagWt (τFn i m) = W₀ i * Dm m := by
    by_cases hne : (Sm m).Nonempty
    · simp only [τFn, if_pos hne]
      exact validTag_step i hne fun γ hγ ↦ ((hmem_Sm (by omega) γ).mp hγ).1
    · have hempty : Sm m = ∅ := not_nonempty_iff_eq_empty.mp hne
      simp only [τFn, if_neg hne, Dm, hempty, prod_empty, mul_one]
      exact validTag_base i
  let Φ : (Σ i : I₀, M i) → ℕ := fun x ↦
    tagPrime (τFn x.1 x.2.1) * (x.2.1 / Dm x.2.1)
  refine ⟨Φ, fun x ↦ ?_, fun x y hdvd ↦ ?_⟩
  · obtain ⟨hm1, _⟩ := hM_sqf x.1 x.2.1 x.2.2
    obtain ⟨hD_dvd, hD_pos⟩ := hDm_dvd hm1
    have hmul : Dm x.2.1 * (x.2.1 / Dm x.2.1) = x.2.1 := Nat.mul_div_cancel' hD_dvd
    have hm1_pos : 1 ≤ x.2.1 / Dm x.2.1 := by
      rcases Nat.eq_zero_or_pos (x.2.1 / Dm x.2.1) with h0 | hp
      · rw [h0, mul_zero] at hmul; omega
      · exact hp
    obtain ⟨hv, hwt⟩ := hτFn_spec x.1 hm1
    obtain ⟨hwt1, _, hlo, hhi⟩ := tagPrime_spec hv
    refine ⟨?_, ?_⟩
    · have hq2 : 2 ≤ tagPrime (τFn x.1 x.2.1) := by omega
      exact le_trans hq2 (Nat.le_mul_of_pos_right _ hm1_pos)
    · calc
        tagPrime (τFn x.1 x.2.1) * (x.2.1 / Dm x.2.1)
          ≤ (16384 * (W₀ x.1 * Dm x.2.1)) * (x.2.1 / Dm x.2.1) :=
            Nat.mul_le_mul_right _ (hwt ▸ hhi)
        _ = 16384 * W₀ x.1 * (Dm x.2.1 * (x.2.1 / Dm x.2.1)) := by ring
        _ = 16384 * W₀ x.1 * x.2.1 := by rw [hmul]
  · rcases x with ⟨i, m, hmM⟩
    rcases y with ⟨i', m', hm'M⟩
    obtain ⟨hm1, _⟩ := hM_sqf i m hmM
    obtain ⟨hm'1, hm'sq⟩ := hM_sqf i' m' hm'M
    obtain ⟨hvx, _⟩ := hτFn_spec i hm1
    obtain ⟨hvy, _⟩ := hτFn_spec i' hm'1
    have hpx := (tagPrime_spec hvx).2.1
    have hpy := (tagPrime_spec hvy).2.1
    have hpdvd : tagPrime (τFn i m) ∣ tagPrime (τFn i' m') * (m' / Dm m') :=
      (dvd_mul_right _ _).trans hdvd
    have hpeq : tagPrime (τFn i m) = tagPrime (τFn i' m') := by
      rcases hpx.dvd_mul.mp hpdvd with h1 | h2
      · exact ((hpy.dvd_iff_eq hpx.ne_one).mp h1).symm
      · exact (hm1_free hm'1 hm'sq hvx h2).elim
    have hτeq : τFn i m = τFn i' m' := tagPrime_inj hvx hvy hpeq
    have hiS : i = i' ∧ Sm m = Sm m' := by
      simp only [τFn] at hτeq
      by_cases h1 : (Sm m).Nonempty <;> by_cases h2 : (Sm m').Nonempty <;>
        simp only [h1, h2, ↓reduceIte] at hτeq
      · exact mkStepTag_inj hτeq
      · exact (mkBaseTag_ne_mkStepTag _ _ _ hτeq.symm).elim
      · exact (mkBaseTag_ne_mkStepTag _ _ _ hτeq).elim
      · exact ⟨mkBaseTag_inj hτeq,
          (not_nonempty_iff_eq_empty.mp h1).trans (not_nonempty_iff_eq_empty.mp h2).symm⟩
    rcases hiS with ⟨rfl, hSeq⟩
    have hDeq : Dm m = Dm m' := congr_arg (fun S ↦ ∏ τ ∈ S, tagPrime τ) hSeq
    have hm1_dvd : m / Dm m ∣ m' / Dm m' := by
      dsimp only [Φ] at hdvd
      rw [← hpeq] at hdvd
      exact (Nat.mul_dvd_mul_iff_left hpx.pos).mp hdvd
    have hm_dvd : m ∣ m' := by
      have h1 := Nat.mul_dvd_mul_left (Dm m) hm1_dvd
      rwa [Nat.mul_div_cancel' (hDm_dvd hm1).1, hDeq, Nat.mul_div_cancel' (hDm_dvd hm'1).1] at h1
    have hmeq : m = m' := by
      by_contra hne
      exact hM_prim i m hmM m' hm'M hne hm_dvd
    subst hmeq; rfl

lemma finite_meet_free_to_primitive (B : Finset ℕ) (hpos : ∀ b ∈ B, 1 ≤ b)
    (hgcd : ∀ x ∈ B, ∀ y ∈ B, ¬ x ∣ y → ¬ y ∣ x → Nat.gcd x y ∉ B) :
    ∃ φ : B → ℕ,
      (∀ b : B, 2 ≤ φ b ∧ φ b ≤ 16384 * b.1) ∧
      ∀ b₁ b₂ : B, φ b₁ ∣ φ b₂ → b₁ = b₂ := by
  obtain ⟨M, ψ, hψ_inj, hM_sqf, hM_prim, hψ_le⟩ := compress_meet_free B hpos hgcd
  obtain ⟨Φ, hΦ_bd, hΦ_prim⟩ := prime_tag_synthesis M hM_sqf hM_prim
  refine ⟨fun b ↦ Φ (ψ b), fun b ↦ ?_, fun b₁ b₂ hd ↦ hψ_inj (hΦ_prim _ _ hd)⟩
  obtain ⟨h2, hle⟩ := hΦ_bd (ψ b)
  exact ⟨h2, hle.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 16384 (hψ_le b))⟩

end PrimeTagSynthesis

end Erdos892
