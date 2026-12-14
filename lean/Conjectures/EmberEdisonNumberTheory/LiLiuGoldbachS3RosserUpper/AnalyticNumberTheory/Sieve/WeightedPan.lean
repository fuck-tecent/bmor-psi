import Mathlib.Algebra.Order.Antidiag.Nat
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic.Ring
import Conjectures.EmberEdisonNumberTheory.LiLiuGoldbachS3RosserUpper.AnalyticNumberTheory.Sieve.BombieriVinogradov

/-
SPDX-License-Identifier: Apache-2.0
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source AnalyticNumberTheory.Sieve.WeightedPan (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace AnalyticNumberTheory.Sieve

open Finset Real

open scoped Classical
open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.omega

theorem lcmPairCount (d : ℕ) (hsq : Squarefree d) :
    ((d.divisors ×ˢ d.divisors).filter (fun x : ℕ × ℕ => Nat.lcm x.1 x.2 = d)).card =
      3 ^ d.primeFactors.card := by
  have hω : d.primeFactors.card = ArithmeticFunction.cardDistinctFactors d := by
    rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset,
      Nat.toFinset_factors]
  rw [hω, ← Nat.card_pair_lcm_eq hsq]

private theorem lcm_dvd_of_squarefree {Q d₁ d₂ : ℕ} (_hQ : Squarefree Q)
    (h₁ : d₁ ∣ Q) (h₂ : d₂ ∣ Q) : Nat.lcm d₁ d₂ ∣ Q := by
  exact Nat.lcm_dvd h₁ h₂

theorem lcmPairWeightedSum (Q : ℕ) (hQ : Squarefree Q) (f : ℕ → ℝ) :
    ∑ d ∈ Q.divisors, (3 : ℝ) ^ d.primeFactors.card * f d =
      ∑ d₁ ∈ Q.divisors, ∑ d₂ ∈ Q.divisors, f (Nat.lcm d₁ d₂) := by
  have hQ0 : Q ≠ 0 := hQ.ne_zero
  have hQpos : 0 < Q := Nat.pos_of_ne_zero hQ0
  calc
    ∑ d ∈ Q.divisors, (3 : ℝ) ^ d.primeFactors.card * f d
        = ∑ d ∈ Q.divisors,
            ∑ x ∈ (d.divisors ×ˢ d.divisors).filter
                (fun x : ℕ × ℕ => Nat.lcm x.1 x.2 = d),
              f (Nat.lcm x.1 x.2) := by
            apply Finset.sum_congr rfl
            intro d hd
            have hdvd : d ∣ Q := (Nat.mem_divisors.mp hd).1
            have hd0 : d ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hdvd hQpos)
            have hsqd : Squarefree d := Squarefree.squarefree_of_dvd hdvd hQ
            calc
              (3 : ℝ) ^ d.primeFactors.card * f d
                  = ((d.divisors ×ˢ d.divisors).filter
                        (fun x : ℕ × ℕ => Nat.lcm x.1 x.2 = d)).card * f d := by
                  rw [lcmPairCount d hsqd, Nat.cast_pow]
                  norm_num
              _ = ∑ x ∈ (d.divisors ×ˢ d.divisors).filter
                      (fun x : ℕ × ℕ => Nat.lcm x.1 x.2 = d),
                    f d := by
                  simp [Finset.sum_const, nsmul_eq_mul]
              _ = ∑ x ∈ (d.divisors ×ˢ d.divisors).filter
                      (fun x : ℕ × ℕ => Nat.lcm x.1 x.2 = d),
                    f (Nat.lcm x.1 x.2) := by
                  apply Finset.sum_congr rfl
                  intro x hx
                  rw [(Finset.mem_filter.mp hx).2]
    _ = ∑ x ∈ Q.divisors.sigma
            (fun d => (d.divisors ×ˢ d.divisors).filter
              (fun x : ℕ × ℕ => Nat.lcm x.1 x.2 = d)),
          f (Nat.lcm x.2.1 x.2.2) := by
          rw [Finset.sum_sigma]
    _ = ∑ x ∈ Q.divisors ×ˢ Q.divisors, f (Nat.lcm x.1 x.2) := by
          apply Finset.sum_nbij (fun x : (Σ d : ℕ, ℕ × ℕ) => x.2)
          · intro x hx
            rcases Finset.mem_sigma.mp hx with ⟨hxd, hx2⟩
            have hx2' : x.2 ∈ x.1.divisors ×ˢ x.1.divisors ∧
                Nat.lcm x.2.1 x.2.2 = x.1 := Finset.mem_filter.mp hx2
            have hprod : x.2 ∈ x.1.divisors ×ˢ x.1.divisors := hx2'.1
            have hx1dvd : x.1 ∣ Q := (Nat.mem_divisors.mp hxd).1
            have hdvd₁ : x.2.1 ∣ Q :=
              ((Nat.mem_divisors.mp (Finset.mem_product.mp hprod).1).1).trans hx1dvd
            have hdvd₂ : x.2.2 ∣ Q :=
              ((Nat.mem_divisors.mp (Finset.mem_product.mp hprod).2).1).trans hx1dvd
            exact Finset.mem_product.mpr
              ⟨Nat.mem_divisors.mpr ⟨hdvd₁, hQ0⟩, Nat.mem_divisors.mpr ⟨hdvd₂, hQ0⟩⟩
          · intro a₁ ha₁ a₂ ha₂ hpair
            rcases Finset.mem_sigma.mp ha₁ with ⟨_, ha₁₂⟩
            rcases Finset.mem_sigma.mp ha₂ with ⟨_, ha₂₂⟩
            have hlcm₁ : Nat.lcm a₁.2.1 a₁.2.2 = a₁.1 := (Finset.mem_filter.mp ha₁₂).2
            have hlcm₂ : Nat.lcm a₂.2.1 a₂.2.2 = a₂.1 := (Finset.mem_filter.mp ha₂₂).2
            cases a₁ with
            | mk d₁ x₁ =>
              cases a₂ with
            | mk d₂ x₂ =>
                have hx : x₁ = x₂ := by simpa using hpair
                subst x₂
                have hd₁ : d₁ = Nat.lcm x₁.1 x₁.2 := by simpa using hlcm₁.symm
                have hd₂ : d₂ = Nat.lcm x₁.1 x₁.2 := by simpa using hlcm₂.symm
                rw [hd₁, hd₂]
          · intro y hy
            rcases Finset.mem_product.mp hy with ⟨hy₁, hy₂⟩
            have hdvd₁ : y.1 ∣ Q := (Nat.mem_divisors.mp hy₁).1
            have hdvd₂ : y.2 ∣ Q := (Nat.mem_divisors.mp hy₂).1
            have hd₁0 : y.1 ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hdvd₁ hQpos)
            have hd₂0 : y.2 ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hdvd₂ hQpos)
            have hlcm0 : Nat.lcm y.1 y.2 ≠ 0 := Nat.lcm_ne_zero hd₁0 hd₂0
            refine ⟨⟨Nat.lcm y.1 y.2, y⟩, ?_, rfl⟩
            change ⟨Nat.lcm y.1 y.2, y⟩ ∈
              Q.divisors.sigma (fun d => (d.divisors ×ˢ d.divisors).filter
                (fun x : ℕ × ℕ => Nat.lcm x.1 x.2 = d))
            rw [Finset.mem_sigma]
            constructor
            · exact Nat.mem_divisors.mpr ⟨lcm_dvd_of_squarefree hQ hdvd₁ hdvd₂, hQ0⟩
            · rw [Finset.mem_filter]
              constructor
              · rw [Finset.mem_product]
                constructor
                · exact Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_left y.1 y.2, hlcm0⟩
                · exact Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_right y.1 y.2, hlcm0⟩
              · rfl
          · intro x hx
            rfl
    _ = ∑ d₁ ∈ Q.divisors, ∑ d₂ ∈ Q.divisors, f (Nat.lcm d₁ d₂) := by
          rw [Finset.sum_product]

def primesInAPBelow (y a q l : ℕ) : ℕ :=
  ((range (y + 1)).filter (fun p => p.Prime ∧ a * p ≤ y ∧ a * p ≡ l [MOD q])).card

def unitResidues (q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (fun l => l.Coprime q)

@[simp] theorem unitResidues_zero : unitResidues 0 = ∅ := by
  simp [unitResidues]

end AnalyticNumberTheory.Sieve
