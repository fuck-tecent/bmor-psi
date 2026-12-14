import Mathlib
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Interface
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PrepLemmas
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PrepLemmas2
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Separation
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SiegelWalfiszGrh
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.BrunTypeI




















namespace Conjectures.Goldbach.Maynard11over21

open Finset Filter
open scoped BigOperators Classical

noncomputable section





def internalEps (ε : ℝ) : ℝ := min (ε / 100) ((1 : ℝ) / 10000)


def z1Param (x ε : ℝ) : ℝ := x ^ ((1 : ℝ) / 7 + 5 * internalEps ε)


def y1Param (x ε Q₁ Q₂ : ℝ) : ℝ :=
  x ^ (1 - 20 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8)

lemma internalEps_props {ε : ℝ} (hε : 0 < ε) :
    0 < internalEps ε ∧ internalEps ε ≤ (1 : ℝ) / 10000 ∧ 100 * internalEps ε ≤ ε := by
  dsimp [internalEps]
  refine ⟨lt_min (by linarith) (by norm_num), min_le_right _ _, ?_⟩
  have h := min_le_left (ε / 100) ((1 : ℝ) / 10000)
  linarith



private lemma rpow_weighted_mul_lt {x Q₁ Q₂ a₁ b₁ c₁ a₂ b₂ c₂ w₁ w₂ : ℝ}
    (hxPos : 0 < x) (hQ1 : 0 < Q₁) (hQ2 : 0 < Q₂)
    (hw1 : 0 < w₁) (hw2 : 0 < w₂)
    (h1 : Q₁ ^ a₁ * Q₂ ^ b₁ < x ^ c₁)
    (h2 : Q₁ ^ a₂ * Q₂ ^ b₂ < x ^ c₂) :
    Q₁ ^ (a₁ * w₁ + a₂ * w₂) * Q₂ ^ (b₁ * w₁ + b₂ * w₂) < x ^ (c₁ * w₁ + c₂ * w₂) := by
  have h1p : (Q₁ ^ a₁ * Q₂ ^ b₁) ^ w₁ < (x ^ c₁) ^ w₁ :=
    Real.rpow_lt_rpow (by positivity) h1 hw1
  have h2p : (Q₁ ^ a₂ * Q₂ ^ b₂) ^ w₂ < (x ^ c₂) ^ w₂ :=
    Real.rpow_lt_rpow (by positivity) h2 hw2
  have hProd := mul_lt_mul'' h1p h2p (by positivity) (by positivity)
  have hL : (Q₁ ^ a₁ * Q₂ ^ b₁) ^ w₁ * (Q₁ ^ a₂ * Q₂ ^ b₂) ^ w₂ =
      Q₁ ^ (a₁ * w₁ + a₂ * w₂) * Q₂ ^ (b₁ * w₁ + b₂ * w₂) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hQ1.le, ← Real.rpow_mul hQ2.le,
      ← Real.rpow_mul hQ1.le, ← Real.rpow_mul hQ2.le]
    calc
      Q₁ ^ (a₁ * w₁) * Q₂ ^ (b₁ * w₁) * (Q₁ ^ (a₂ * w₂) * Q₂ ^ (b₂ * w₂))
          = (Q₁ ^ (a₁ * w₁) * Q₁ ^ (a₂ * w₂)) * (Q₂ ^ (b₁ * w₁) * Q₂ ^ (b₂ * w₂)) := by ring
      _ = Q₁ ^ (a₁ * w₁ + a₂ * w₂) * Q₂ ^ (b₁ * w₁ + b₂ * w₂) := by
        rw [← Real.rpow_add hQ1, ← Real.rpow_add hQ2]
  have hR : (x ^ c₁) ^ w₁ * (x ^ c₂) ^ w₂ = x ^ (c₁ * w₁ + c₂ * w₂) := by
    rw [← Real.rpow_mul hxPos.le, ← Real.rpow_mul hxPos.le, ← Real.rpow_add hxPos]
  rwa [hL, hR] at hProd


lemma maynardModuliRegion_smallTypeII_bounds {x ε Q₁ Q₂ : ℝ}
    (hx16 : 16 ≤ x) (hReg : MaynardModuliRegion x ε Q₁ Q₂) :
    Q₁ * Q₂ < x ^ ((11 : ℝ) / 21 - (200 / 21) * ε) ∧
    Q₁ ^ 23 * Q₂ ^ 31 < x ^ ((271 : ℝ) / 17 - (22600 / 17) * ε) ∧
    Q₁ ^ 3 * Q₂ ^ 2 < x ^ ((19 : ℝ) / 17 - (700 / 17) * ε) ∧
    Q₁ ^ 3 * Q₂ ^ 4 < x ^ ((35 : ℝ) / 17 - (2900 / 17) * ε) ∧
    Q₁ ^ 7 * Q₂ ^ 4 < x ^ ((7 : ℝ) / 3 - (175 / 3) * ε) := by
  obtain ⟨hQ1, hQ2, hC1, hC2, hC3⟩ := hReg
  have hxPos : 0 < x := by linarith
  have hQ1Pos : 0 < Q₁ := by linarith
  have hQ2Pos : 0 < Q₂ := by linarith
  have hC1' : Q₁ ^ (1 : ℝ) * Q₂ ^ (2 : ℝ) < x ^ (1 - 100 * ε) := by
    simpa [Real.rpow_one, Real.rpow_two] using hC1
  have hC2' : Q₁ ^ (12 : ℝ) * Q₂ ^ (7 : ℝ) < x ^ (4 - 100 * ε) := by
    simpa only [← Real.rpow_natCast, Nat.cast_ofNat] using hC2
  have hC3' : Q₁ ^ (20 : ℝ) * Q₂ ^ (19 : ℝ) < x ^ (10 - 100 * ε) := by
    simpa only [← Real.rpow_natCast, Nat.cast_ofNat] using hC3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    have h := rpow_weighted_mul_lt hxPos hQ1Pos hQ2Pos
      (by norm_num : (0 : ℝ) < 1 / 21) (by norm_num : (0 : ℝ) < 1 / 21) hC1' hC3'
    convert h using 1
    · rw [show (1 : ℝ) * (1 / 21) + 20 * (1 / 21) = 1 by norm_num,
        show (2 : ℝ) * (1 / 21) + 19 * (1 / 21) = 1 by norm_num, Real.rpow_one, Real.rpow_one]
    · congr 1; ring
  ·
    have h := rpow_weighted_mul_lt hxPos hQ1Pos hQ2Pos
      (by norm_num : (0 : ℝ) < 15 / 17) (by norm_num : (0 : ℝ) < 211 / 17) hC2' hC1'
    convert h using 1
    · rw [show (12 : ℝ) * (15 / 17) + 1 * (211 / 17) = ((23 : ℕ) : ℝ) by norm_num,
        show (7 : ℝ) * (15 / 17) + 2 * (211 / 17) = ((31 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast]
    · congr 1; ring
  ·
    have h := rpow_weighted_mul_lt hxPos hQ1Pos hQ2Pos
      (by norm_num : (0 : ℝ) < 4 / 17) (by norm_num : (0 : ℝ) < 3 / 17) hC2' hC1'
    convert h using 1
    · rw [show (12 : ℝ) * (4 / 17) + 1 * (3 / 17) = ((3 : ℕ) : ℝ) by norm_num,
        show (7 : ℝ) * (4 / 17) + 2 * (3 / 17) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast]
    · congr 1; ring
  ·
    have h := rpow_weighted_mul_lt hxPos hQ1Pos hQ2Pos
      (by norm_num : (0 : ℝ) < 2 / 17) (by norm_num : (0 : ℝ) < 27 / 17) hC2' hC1'
    convert h using 1
    · rw [show (12 : ℝ) * (2 / 17) + 1 * (27 / 17) = ((3 : ℕ) : ℝ) by norm_num,
        show (7 : ℝ) * (2 / 17) + 2 * (27 / 17) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast]
    · congr 1; ring
  ·
    have hPow := Real.rpow_lt_rpow (by positivity) hC2' (by norm_num : (0 : ℝ) < 7 / 12)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hQ1Pos.le,
      ← Real.rpow_mul hQ2Pos.le, ← Real.rpow_mul hxPos.le] at hPow
    have hE1 : (12 : ℝ) * ((7 : ℝ) / 12) = ((7 : ℕ) : ℝ) := by norm_num
    have hE2 : (7 : ℝ) * ((7 : ℝ) / 12) = (49 : ℝ) / 12 := by norm_num
    have hE3 : (4 - 100 * ε) * ((7 : ℝ) / 12) = (7 : ℝ) / 3 - (175 / 3) * ε := by ring
    rw [hE1, hE2, hE3, Real.rpow_natCast] at hPow
    have hQ2le : Q₂ ^ (4 : ℕ) ≤ Q₂ ^ ((49 : ℝ) / 12) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hQ2 (by norm_num)
    exact (mul_le_mul_of_nonneg_left hQ2le (by positivity)).trans_lt hPow


lemma dyadicIoc_half_eq_singleton : dyadicIoc ((1 : ℝ) / 2) = {1} := by
  dsimp [dyadicIoc]
  have h1 : ⌊(1 : ℝ) / 2⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  have h2 : ⌊2 * ((1 : ℝ) / 2)⌋₊ = 1 := by norm_num
  rw [h1, h2]
  ext n; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega


lemma bilinearDisc_eq_sum_restrictedConv {a : ℤ} {q X : ℕ} {M N : ℝ} {α β : ℕ → ℂ}
    (_hM : 0 ≤ M) (_hN : 0 ≤ N) (hX : ⌊2 * M⌋₊ * ⌊2 * N⌋₊ ≤ X) :
    bilinearDisc a q M N α β =
      ∑ r ∈ Finset.Icc 1 X, restrictedConv (dyadicIoc M) (dyadicIoc N) β α r * apWeightC a q r := by
  dsimp [bilinearDisc, restrictedConv]
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  symm
  rw [Finset.sum_comm]
  have hSw : (∑ m ∈ dyadicIoc M, ∑ r ∈ Finset.Icc 1 X, ∑ n ∈ dyadicIoc N,
        if m * n = r then β m * α n * apWeightC a q r else 0) =
      ∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N, ∑ r ∈ Finset.Icc 1 X,
        if m * n = r then β m * α n * apWeightC a q r else 0 :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hSw]
  refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
  have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
  have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
  have hmHi : m ≤ ⌊2 * M⌋₊ := (Finset.mem_Ioc.mp hm).2
  have hnHi : n ≤ ⌊2 * N⌋₊ := (Finset.mem_Ioc.mp hn).2
  have hMem : m * n ∈ Finset.Icc 1 X :=
    Finset.mem_Icc.mpr ⟨by nlinarith, (Nat.mul_le_mul hmHi hnHi).trans hX⟩
  simp only [Finset.sum_ite_eq, hMem, ↓reduceIte]
  ring




end
end Conjectures.Goldbach.Maynard11over21
