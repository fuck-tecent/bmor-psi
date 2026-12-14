import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.LargeSieve.DyadicPrefixMaximal

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.AnalyticNumberTheory.Vaughan.VaughanPrefixReduction (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset
open scoped BigOperators ArithmeticFunction

noncomputable section

def vaughanTypeI (n u v : ℕ) : ℝ :=
  Sieve.vaughanFirst n u - Sieve.vaughanMiddle n u v

def vaughanTypeII (n u v : ℕ) : ℝ :=
  Sieve.vaughanThird n u v

def vaughanSmall (n v : ℕ) : ℝ :=
  if n ≤ v then ArithmeticFunction.vonMangoldt n else 0

theorem vaughanIdentity_typeI_typeII_small (n u v : ℕ) :
    ArithmeticFunction.vonMangoldt n =
      vaughanTypeI n u v + vaughanTypeII n u v + vaughanSmall n v := by
  have hsplit :
      (∑ d ∈ n.divisors,
          ∑ e ∈ (n / d).divisors.filter (fun e => e ≤ v),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
              ArithmeticFunction.vonMangoldt e) =
        Sieve.vaughanSecond n u v + Sieve.vaughanMiddle n u v := by
    unfold Sieve.vaughanSecond Sieve.vaughanMiddle
    rw [← Finset.sum_filter_add_sum_filter_not
      (s := n.divisors) (p := fun d => u < d)]
    simp only [not_lt]
  have hsecond : Sieve.vaughanSecond n u v =
      vaughanSmall n v - Sieve.vaughanMiddle n u v := by
    have hfull := Sieve.vaughanFullSecondSum n v
    rw [hsplit] at hfull
    have hsum : Sieve.vaughanSecond n u v + Sieve.vaughanMiddle n u v =
        vaughanSmall n v := by
      simpa [vaughanSmall] using hfull
    linarith
  rw [Sieve.vaughanIdentity, hsecond]
  simp only [vaughanTypeI, vaughanTypeII]
  ring

def vaughanLambdaCoeff (b : ℤ → ℂ) (n : ℤ) : ℂ :=
  b n * (ArithmeticFunction.vonMangoldt n.toNat : ℂ)

def vaughanTypeICoeff (b : ℤ → ℂ) (u v : ℕ) (n : ℤ) : ℂ :=
  b n * (vaughanTypeI n.toNat u v : ℂ)

def vaughanTypeIICoeff (b : ℤ → ℂ) (u v : ℕ) (n : ℤ) : ℂ :=
  b n * (vaughanTypeII n.toNat u v : ℂ)

def vaughanSmallCoeff (b : ℤ → ℂ) (v : ℕ) (n : ℤ) : ℂ :=
  b n * (vaughanSmall n.toNat v : ℂ)

theorem vaughanLambdaCoeff_eq (b : ℤ → ℂ) (u v : ℕ) (n : ℤ) :
    vaughanLambdaCoeff b n =
      vaughanTypeICoeff b u v n + vaughanTypeIICoeff b u v n +
        vaughanSmallCoeff b v n := by
  rw [vaughanLambdaCoeff, vaughanTypeICoeff, vaughanTypeIICoeff,
    vaughanSmallCoeff, vaughanIdentity_typeI_typeII_small]
  push_cast
  ring

private theorem norm_add_add_sq_le_three (x y z : ℂ) :
    ‖x + y + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have hnorm : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
    calc
      ‖x + y + z‖ ≤ ‖x + y‖ + ‖z‖ := norm_add_le _ _
      _ ≤ (‖x‖ + ‖y‖) + ‖z‖ := by gcongr; exact norm_add_le _ _
  have hsq : ‖x + y + z‖ ^ 2 ≤ (‖x‖ + ‖y‖ + ‖z‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hcauchy : (‖x‖ + ‖y‖ + ‖z‖) ^ 2 ≤
      3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖x‖ - ‖z‖),
      sq_nonneg (‖y‖ - ‖z‖)]
  exact hsq.trans hcauchy

theorem primitiveCharacterPrefixMaxSquare_le_three
    (b bI bII bSmall : ℤ → ℂ) (N q : ℕ) (χ : PrimitiveCharacter q)
    (hdecomp : ∀ n ∈ Finset.Icc (1 : ℤ) N,
      b n = bI n + bII n + bSmall n) :
    primitiveCharacterPrefixMaxSquare b 0 N q χ ≤
      3 * (primitiveCharacterPrefixMaxSquare bI 0 N q χ +
        primitiveCharacterPrefixMaxSquare bII 0 N q χ +
        primitiveCharacterPrefixMaxSquare bSmall 0 N q χ) := by
  unfold primitiveCharacterPrefixMaxSquare
  apply Finset.max'_le
  intro s hs
  rcases Finset.mem_image.mp hs with ⟨y, hy, rfl⟩
  have hyN : y ≤ N := by simpa [Finset.mem_range] using hy
  let xI := ∑ n ∈ Finset.Icc (1 : ℤ) y, bI n * χ.1 (n : ZMod q)
  let xII := ∑ n ∈ Finset.Icc (1 : ℤ) y, bII n * χ.1 (n : ZMod q)
  let xSmall := ∑ n ∈ Finset.Icc (1 : ℤ) y, bSmall n * χ.1 (n : ZMod q)
  have hsum :
      (∑ n ∈ Finset.Icc (1 : ℤ) y, b n * χ.1 (n : ZMod q)) =
        xI + xII + xSmall := by
    simp only [xI, xII, xSmall, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    rw [hdecomp n]
    · ring
    · rw [Finset.mem_Icc] at hn ⊢
      exact ⟨hn.1, hn.2.trans (by exact_mod_cast hyN)⟩
  simp only [primitiveCharacterPrefixSquare, zero_add]
  change ‖∑ n ∈ Finset.Icc (1 : ℤ) (y : ℤ),
      b n * χ.1 (n : ZMod q)‖ ^ 2 ≤ _
  rw [hsum]
  have hI := primitiveCharacterPrefixSquare_le_max bI 0 hyN χ
  have hII := primitiveCharacterPrefixSquare_le_max bII 0 hyN χ
  have hSmall := primitiveCharacterPrefixSquare_le_max bSmall 0 hyN χ
  dsimp [primitiveCharacterPrefixSquare] at hI hII hSmall
  simp only [zero_add] at hI hII hSmall
  refine (norm_add_add_sq_le_three xI xII xSmall).trans ?_
  gcongr
  · simpa [xI, primitiveCharacterPrefixMaxSquare,
      primitiveCharacterPrefixSquare] using hI
  · simpa [xII, primitiveCharacterPrefixMaxSquare,
      primitiveCharacterPrefixSquare] using hII
  · simpa [xSmall, primitiveCharacterPrefixMaxSquare,
      primitiveCharacterPrefixSquare] using hSmall

end

end AnalyticNumberTheory.LargeSieve
