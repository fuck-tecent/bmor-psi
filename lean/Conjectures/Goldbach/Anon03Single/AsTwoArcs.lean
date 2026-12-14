import Conjectures.Goldbach.Anon03Single.AsInner
import Conjectures.Goldbach.Anon03Single.AsSub
import Conjectures.Goldbach.Anon03Single.AsMajor
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuMinor

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, ChowlaLiouvilleUniformShifts.CuTypicalCore.
The choice of arc parameters is uniform over the admissible subpools.
-/

open Finset Filter ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace ASingle.TI

lemma arcs_two {ε B A_pos C_beta : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hB : 0 < B)
    (hApos : 1 ≤ A_pos) (hCb : 0 ≤ C_beta) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ A0 : ℝ, ∀ᶠ H : ℕ in atTop,
    ∀ X h : ℕ, Valid B H X h →
    let W₀ := ⌈(X : ℝ) ^ (1 / 50 : ℝ)⌉₊
    h ≤ W₀ → h ≤ X →
    ∀ (P : GoldbachQuasiRh.PrimePoolData k) (lam : Fin k → ℝ),
      (∀ i : Fin k, ∀ p ∈ P.pool i,
        p.Coprime h ∧ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧
          (p : ℝ) ≤ Real.exp ((Real.log (H : ℝ)) ^ (1 / 2 - ε / 8))) →
      (∀ i : Fin k, (Real.log (H : ℝ)) ^ (ε / 8) ≤ lam i) →
      (∀ i1 i2 : Fin k, i1 < i2 → 8 * lam i1 ≤ lam i2) →
      (∀ i : Fin k, ((P.pool i).card : ℝ) ≤ Real.exp (2 * lam i)) →
      (∀ i : Fin k, ∀ p ∈ P.pool i, Real.exp (lam i) ≤ (p : ℝ)) →
    (∀ Q, SubPool Q P →
      let L : ℝ := Real.log (H : ℝ)
      ∀ (M N : ℕ) (β : ℕ → ℂ) (j : ℤ),
        W₀ ≤ M → W₀ ≤ N → M * N ≤ X →
        (X : ℝ) / L ^ (A_pos + 5) ≤ ((M * N : ℕ) : ℝ) →
        (∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ L ^ C_beta) →
        (∀ n ∈ Ioc N (2 * N), β n ≠ 0 → n.Coprime h) →
        j ∈ Icc (-1 : ℤ) ((⌊2 * L⌋₊ + 1 : ℕ) : ℤ) →
        ‖ChowlaMajor.majSum Q h M N (Zed ε H) j A0 L β‖ ≤ (X : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos)) ∧
    (∀ Q, SubPool Q P →
      let L : ℝ := Real.log (H : ℝ)
      let α : ℕ → ℂ := fun m =>
        (if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 (Zed ε H) m
      ∀ (M N : ℕ) (β : ℕ → ℂ) (j : ℤ),
        W₀ ≤ M → W₀ ≤ N → M * N ≤ X →
        (X : ℝ) / L ^ (A_pos + 5) ≤ ((M * N : ℕ) : ℝ) →
        (∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ L ^ C_beta) →
        (∀ n ∈ Ioc N (2 * N), β n ≠ 0 → n.Coprime h) →
        j ∈ Icc (-1 : ℤ) ((⌊2 * L⌋₊ + 1 : ℕ) : ℤ) →
        ‖ChowlaMinor.minorSum Q h M N α β j A0 L‖ ≤ ((M * N : ℕ) : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos)) := by
  have hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ) := fun q _ χ z _ hpos hlt hzero =>
    (New.zeros_on_line New.grh q χ z hpos hlt hzero).le
  obtain ⟨k,hk,A0,hA0,H₁,_,hmin⟩ := CU.minor_arc_chowla_bound
    hε0 hε1 (zero_lt_one.trans_le hApos) zero_le_one hCb
  obtain ⟨H₂,_,hmaj⟩ := ASingle.major_arc_short hGRH hε0 hε1 hA0 hCb hApos hk B hB
  refine ⟨k,hk,A0,?_⟩
  filter_upwards [eventually_ge_atTop H₁, eventually_ge_atTop H₂] with H hH₁ hH₂
  intro X h hvalid W₀ hhW hhX P lam hpool hlo hsep hcard hlam
  obtain ⟨hh,hdiv,hhB,hX,hXH⟩ := hvalid
  have hW : (X : ℝ) ^ (1 / 50 : ℝ) ≤ (W₀ : ℝ) := Nat.le_ceil _
  have hWpos : 1 ≤ W₀ := hh.trans hhW
  constructor
  · intro Q hQ L M N β j hM hN hMN hlarge hβ hcβ _
    have hmn : h ≤ M * N := (hhW.trans hM).trans
      (Nat.le_mul_of_pos_right M (hWpos.trans hN))
    exact hmaj H X h M N Q β j hH₂ hdiv hh hhX hXH hX
      (hWpos.trans hM) (hWpos.trans hN) hMN hlarge hmn
      (hW.trans (Nat.cast_le.mpr hM)) (hW.trans (Nat.cast_le.mpr hN))
      hhB hQ.val (fun i => (hQ.bd i).1) (fun i p hp => hpool i p (hQ.sub i hp)) hβ hcβ
  · intro Q hQ L α M N β j hM hN hMN hlarge hβ hcβ _
    refine hmin H X h M N Q lam α β j hH₁ hh hhX hXH hX
      (hWpos.trans hM) (hWpos.trans hN) hlarge (by omega)
      (hW.trans (Nat.cast_le.mpr hM)) (hW.trans (Nat.cast_le.mpr hN))
      hQ.val hQ.bd (fun i p hp => hpool i p (hQ.sub i hp)) hlo hsep
      (fun i => (Nat.cast_le.mpr (card_le_card (hQ.sub i))).trans (hcard i))
      (fun i p hp => hlam i p (hQ.sub i hp)) ?_ ?_ hβ hcβ
    · intro m _
      dsimp only [α]
      rw [norm_mul, norm_mul]
      have hm : ‖((moebius m : ℤ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
      unfold GoldbachQuasiRh.q25
      split_ifs <;> simp only [norm_zero, norm_one, zero_mul, mul_zero, one_mul, mul_one] <;>
        first | exact hm | exact zero_le_one
    · intro m _ hm
      dsimp only [α] at hm
      constructor
      · by_contra hnc
        simp [hnc] at hm
      · change ∀ p ∈ m.primeFactors, Zed ε H < p
        by_contra hrough
        rw [GoldbachQuasiRh.q25, ite_eq_right hrough, mul_zero] at hm
        exact hm rfl

end ASingle.TI
