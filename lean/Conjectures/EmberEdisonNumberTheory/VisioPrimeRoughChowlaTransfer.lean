import Mathlib
import Main
import Conjectures.EmberEdisonNumberTheory.VisioPrimeRoughChowlaTransfer.PrimeRoughReflectedChowla

/-
SPDX-License-Identifier: Apache-2.0
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/ZArith/PrimeRoughReflectedChowla.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.VisioPrimeRoughChowlaTransfer :
    ((by
  classical
  exact ∀ (ε : ℝ) (k : ℕ),
      0 < ε → ε < 1 → 1 ≤ k →
      ((∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
          let L := Real.log (H : ℝ)
          let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
          let z := Real.exp (L ^ ((3 : ℝ) / 4))
          let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
          let hit := fun j n : ℕ =>
            ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
              Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
              (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
              p ∣ n
          let typ := fun n : ℕ => 3 * k ≤ ((Finset.range B).filter (fun j => hit j n)).card
          ∀ M₂ : ℕ, W ^ 2 ≤ M₂ → 4 * M₂ * W ^ 2 ≤ H →
            ((((Finset.Ioc M₂ (2 * M₂)).filter Nat.Prime ×ˢ
                (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ))).filter
                  (fun pm => pm.2 * pm.1 < H ∧ ¬ typ (H - pm.2 * pm.1))).card : ℝ) ≤
              C * (H : ℝ) / L ^ (9 / 4 - ε)) ∧
       (∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
          let L := Real.log (H : ℝ)
          let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
          let z := Real.exp (L ^ ((3 : ℝ) / 4))
          let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
          let hit := fun j n : ℕ =>
            ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
              Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
              (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
              p ∣ n
          let typ := fun n : ℕ => 3 * k ≤ ((Finset.range B).filter (fun j => hit j n)).card
          ∀ M₂ : ℕ, W ^ 2 ≤ M₂ → 4 * M₂ * W ^ 2 ≤ H →
            ((((Finset.Ioc M₂ (2 * M₂)).filter (fun r => r = 1 ∨ z < (r.minFac : ℝ)) ×ˢ
                (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ))).filter
                  (fun rm => rm.2 * rm.1 < H ∧ ¬ typ (H - rm.2 * rm.1))).card : ℝ) ≤
              C * (H : ℝ) / L ^ (2 - ε)))) ∧
((by
    classical
    exact ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ C_β A : ℝ, 0 < C_β → 0 < A →
      ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
        let L := Real.log (H : ℝ)
        let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
        let z := Real.exp (L ^ ((3 : ℝ) / 4))
        let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
        let hit := fun j n : ℕ =>
          ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
            Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
            p ∣ n
        let pat := fun (J : Finset ℕ) (n : ℕ) =>
          let S := (Finset.range B).filter (fun j => hit j n)
          S.filter (fun j => (S.filter (· < j)).card < 3 * k) = J
        ∀ J ∈ (Finset.range B).powersetCard (3 * k),
        ∀ b : ℕ → ℝ, (∀ r, |b r| ≤ L ^ C_β) →
        ∀ isLiouville : Bool,
          |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
            ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ pat J (H - m * r)),
              (ArithmeticFunction.moebius m : ℝ) * b r *
                (if isLiouville then (ArithmeticFunction.liouville (H - m * r) : ℝ)
                 else (ArithmeticFunction.moebius (H - m * r) : ℝ))| ≤
            C * (H : ℝ) / L ^ A) →
  ((∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
        let L := Real.log (H : ℝ)
        let z := Real.exp (L ^ ((3 : ℝ) / 4))
        let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
        ∀ M₂ : ℕ, W ^ 2 ≤ M₂ → 4 * M₂ * W ^ 2 ≤ H →
        ∀ isLiouville : Bool,
          |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
            ∑ p ∈ ((Finset.Ioc M₂ (2 * M₂)).filter Nat.Prime).filter (fun p => m * p < H),
              (ArithmeticFunction.moebius m : ℝ) *
                (if isLiouville then (ArithmeticFunction.liouville (H - m * p) : ℝ)
                 else (ArithmeticFunction.moebius (H - m * p) : ℝ))| ≤
            C * (H : ℝ) / L ^ (9 / 4 - ε)) ∧
   (∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
        let L := Real.log (H : ℝ)
        let z := Real.exp (L ^ ((3 : ℝ) / 4))
        let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
        ∀ M₂ : ℕ, W ^ 2 ≤ M₂ → 4 * M₂ * W ^ 2 ≤ H →
        ∀ isLiouville : Bool,
          |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
            ∑ r ∈ ((Finset.Ioc M₂ (2 * M₂)).filter (fun r => r = 1 ∨ z < (r.minFac : ℝ))).filter (fun r => m * r < H),
              (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
                (if isLiouville then (ArithmeticFunction.liouville (H - m * r) : ℝ)
                 else (ArithmeticFunction.moebius (H - m * r) : ℝ))| ≤
            C * (H : ℝ) / L ^ (2 - ε))))) := by
  classical
  constructor
  · intro ε k hε0 hε1 hk
    exact ⟨ZArith.prime_rough_exceptional_bound ε hε0 hε1 k hk,
      ZArith.rough_rough_exceptional_bound ε hε0 hε1 k hk⟩
  · intro h
    exact ⟨ZArith.prime_rough_reflected_chowla_of_type_ii h,
      ZArith.rough_rough_reflected_chowla_of_type_ii h⟩
