import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source AnalyticNumberTheory.Sieve.VaughanIdentity (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace AnalyticNumberTheory.Sieve

open Finset
open scoped ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.zeta

noncomputable section

noncomputable def vaughanFirst (n u : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d => d ≤ u), ((μ d : ℤ) : ℝ) * Real.log ((n / d : ℕ) : ℝ)

noncomputable def vaughanSecond (n u v : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d => u < d),
    ∑ e ∈ (n / d).divisors.filter (fun e => e ≤ v), ((μ d : ℤ) : ℝ) * Λ e

noncomputable def vaughanThird (n u v : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d => u < d),
    ∑ e ∈ (n / d).divisors.filter (fun e => v < e), ((μ d : ℤ) : ℝ) * Λ e

noncomputable def vaughanMiddle (n u v : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d => d ≤ u),
    ∑ e ∈ (n / d).divisors.filter (fun e => e ≤ v), ((μ d : ℤ) : ℝ) * Λ e

theorem vaughanIdentity (n u v : ℕ) :
    Λ n = vaughanFirst n u + vaughanSecond n u v + vaughanThird n u v := by
  unfold vaughanFirst vaughanSecond vaughanThird
  have hΛ : Λ n = ∑ d ∈ n.divisors, ((μ d : ℤ) : ℝ) * Real.log ((n / d : ℕ) : ℝ) := by
    rw [← ArithmeticFunction.moebius_mul_log_eq_vonMangoldt]
    rw [ArithmeticFunction.mul_apply]
    rw [Nat.sum_divisorsAntidiagonal
      (f := fun i j => ((μ : ArithmeticFunction ℝ) i) * ArithmeticFunction.log j)]
    simp only [ArithmeticFunction.intCoe_apply, ArithmeticFunction.log_apply]
  rw [hΛ]
  rw [← Finset.sum_filter_add_sum_filter_not (s := n.divisors) (p := fun d => d ≤ u)]
  simp only [not_le]

  have hlog : (∑ d ∈ n.divisors.filter (fun d => u < d),
        ((μ d : ℤ) : ℝ) * Real.log ((n / d : ℕ) : ℝ)) =
      ∑ d ∈ n.divisors.filter (fun d => u < d),
        ((μ d : ℤ) : ℝ) * (∑ e ∈ (n / d).divisors, Λ e) := by
    congr 1 with d
    rw [← ArithmeticFunction.vonMangoldt_sum (n := n / d)]
  rw [hlog]

  have hsplitE : (∑ d ∈ n.divisors.filter (fun d => u < d),
        ((μ d : ℤ) : ℝ) * (∑ e ∈ (n / d).divisors, Λ e)) =
      (∑ d ∈ n.divisors.filter (fun d => u < d),
          ∑ e ∈ (n / d).divisors.filter (fun e => e ≤ v), ((μ d : ℤ) : ℝ) * Λ e) +
        (∑ d ∈ n.divisors.filter (fun d => u < d),
          ∑ e ∈ (n / d).divisors.filter (fun e => v < e), ((μ d : ℤ) : ℝ) * Λ e) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not (s := (n / d).divisors) (p := fun e => e ≤ v)]
    simp only [not_le]
  rw [hsplitE]
  abel

theorem moebiusDivisorSum_eq_ite (m : ℕ) :
    (∑ d ∈ m.divisors, ((μ d : ℤ) : ℝ)) = if m = 1 then 1 else 0 := by
  simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply] using
    congrArg (fun f : ArithmeticFunction ℝ => f m)
      (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))

private theorem div_eq_one_iff_eq {n e : ℕ} (he : e ∣ n) (hn : n ≠ 0) :
    n / e = 1 ↔ e = n := by
  constructor
  · exact Nat.eq_of_dvd_of_div_eq_one he
  · intro rfl
    exact Nat.div_self (Nat.pos_of_ne_zero hn)

theorem vaughanDoubleSum_swap (n v : ℕ) :
    (∑ d ∈ n.divisors, ∑ e ∈ (n / d).divisors.filter (fun e => e ≤ v),
        ((μ d : ℤ) : ℝ) * Λ e) =
      ∑ e ∈ n.divisors.filter (fun e => e ≤ v),
        Λ e * (∑ d ∈ (n / e).divisors, ((μ d : ℤ) : ℝ)) := by
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sigma (s := n.divisors) (t := fun d => (n / d).divisors.filter (fun e => e ≤ v))
    (f := fun x => ((μ x.1 : ℤ) : ℝ) * Λ x.2)]
  rw [← Finset.sum_sigma (s := n.divisors.filter (fun e => e ≤ v)) (t := fun e => (n / e).divisors)
    (f := fun x => Λ x.1 * ((μ x.2 : ℤ) : ℝ))]
  apply Finset.sum_bij (i := fun x _ => ⟨x.2, x.1⟩)
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hd, he⟩
    rcases Finset.mem_filter.mp he with ⟨hem, hev⟩
    have hdn : x.1 ∣ n := (Nat.mem_divisors.mp hd).1
    have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hd).2
    have hden : x.2 ∣ n / x.1 := (Nat.mem_divisors.mp hem).1
    have hen : x.2 ∣ n := dvd_trans hden (Nat.div_dvd_of_dvd hdn)
    rw [Finset.mem_sigma]
    constructor
    · rw [Finset.mem_filter]
      constructor
      · rw [Nat.mem_divisors]
        exact ⟨hen, hn0⟩
      · exact hev
    · rw [Nat.mem_divisors]
      constructor
      · exact (Nat.dvd_div_iff_mul_dvd hen).2
          (by simpa [Nat.mul_comm] using (Nat.dvd_div_iff_mul_dvd hdn).1 hden)
      · exact Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hen)
          (Nat.pos_of_dvd_of_pos hen (Nat.pos_of_ne_zero hn0)))
  · intro a ha b hb h
    cases a with
    | mk d₁ e₁ =>
      cases b with
      | mk d₂ e₂ =>
          apply Sigma.ext
          · exact congrArg Sigma.snd h
          · exact heq_of_eq (congrArg Sigma.fst h)
  · intro b hb
    rcases Finset.mem_sigma.mp hb with ⟨he, hd⟩
    rcases Finset.mem_filter.mp he with ⟨hem, hev⟩
    have hen : b.1 ∣ n := (Nat.mem_divisors.mp hem).1
    have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hem).2
    have hden : b.2 ∣ n / b.1 := (Nat.mem_divisors.mp hd).1
    have hdn : b.2 ∣ n := dvd_trans hden (Nat.div_dvd_of_dvd hen)
    refine ⟨⟨b.2, b.1⟩, ?_, rfl⟩
    rw [Finset.mem_sigma]
    constructor
    · rw [Nat.mem_divisors]
      exact ⟨hdn, hn0⟩
    · rw [Finset.mem_filter]
      constructor
      · rw [Nat.mem_divisors]
        constructor
        · exact (Nat.dvd_div_iff_mul_dvd hdn).2
            (by simpa [Nat.mul_comm] using (Nat.dvd_div_iff_mul_dvd hen).1 hden)
        · exact Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdn)
            (Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn0)))
      · exact hev
  · intro x hx
    rw [mul_comm]

theorem vaughanFullSecondSum (n v : ℕ) :
    (∑ d ∈ n.divisors, ∑ e ∈ (n / d).divisors.filter (fun e => e ≤ v),
        ((μ d : ℤ) : ℝ) * Λ e) = if n ≤ v then Λ n else 0 := by
  rw [vaughanDoubleSum_swap]
  rw [Finset.sum_congr rfl (by
    intro e he
    rw [moebiusDivisorSum_eq_ite, mul_ite, mul_one, mul_zero])]
  rw [← Finset.sum_filter (s := n.divisors.filter (fun e => e ≤ v))
    (p := fun e => n / e = 1)]
  have hfilt : (n.divisors.filter (fun e => e ≤ v)).filter (fun e => n / e = 1) =
      n.divisors.filter (fun e => e = n ∧ n ≤ v) := by
    ext e
    by_cases hn0 : n = 0
    · subst n
      simp
    · simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨⟨hed, hn0'⟩, hev⟩, hdiv⟩
        have heeq : e = n := (div_eq_one_iff_eq hed hn0').1 hdiv
        subst e
        simp [hn0', hev]
      · rintro ⟨⟨hed, hn0'⟩, ⟨heq, hnv⟩⟩
        subst e
        simp [hn0', hnv, Nat.div_self (Nat.pos_of_ne_zero hn0')]
  rw [hfilt]
  by_cases hn0 : n = 0
  · subst n
    simp
  · by_cases hnv : n ≤ v <;>
      simp [Finset.sum_filter, Nat.mem_divisors, hn0, hnv]

end

end AnalyticNumberTheory.Sieve
