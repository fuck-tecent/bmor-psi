import Mathlib.NumberTheory.SelbergSieve
import Conjectures.EmberEdisonNumberTheory.OaiTotientMain.PrimeNumberTheoremAnd.Mathlib.NumberTheory.Sieve_AuxResults

/-
SPDX-License-Identifier: Apache-2.0
Adapted from AlexKontorovich/PrimeNumberTheoremAnd at c39a751132c88b6e8080b74c74023fd95b3d8be0.
https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Source PrimeNumberTheoremAnd.Mathlib.NumberTheory.Sieve.Basic
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean4 3 source module sieve

-/

noncomputable section

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius

open Nat hiding add_le_add
open Finset Real Aux BoundingSieve

namespace SelbergSieve

variable (s : BoundingSieve)

def selbergTerms : ArithmeticFunction ℝ :=
  s.nu.pmul (.prodPrimeFactors fun p =>  1 / (1 - (BoundingSieve.nu (self := s)) p))

theorem selbergTerms_apply (d : ℕ) :
    (SelbergSieve.selbergTerms s) d = (BoundingSieve.nu (self := s)) d * ∏ p ∈ d.primeFactors, 1/(1 - (BoundingSieve.nu (self := s)) p) := by
  unfold selbergTerms
  by_cases h : d=0
  · rw [h]; simp
  rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.prodPrimeFactors_apply h]

section UpperBoundSieve

structure UpperBoundSieve where mk ::
  μPlus : ℕ → ℝ
  hμPlus : IsUpperMoebius μPlus

instance ubToμPlus : CoeFun UpperBoundSieve fun _ => ℕ → ℝ where coe ub := ub.μPlus

def IsLowerMoebius (μMinus : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∑ d ∈ n.divisors, μMinus d ≤ (if n=1 then 1 else 0)

structure LowerBoundSieve where mk ::
  μMinus : ℕ → ℝ
  hμMinus : IsLowerMoebius μMinus

instance lbToμMinus : CoeFun LowerBoundSieve fun _ => ℕ → ℝ where coe lb := lb.μMinus

end UpperBoundSieve

section SieveLemmas

theorem nu_ne_zero_of_mem_divisors_prodPrimes {d : ℕ} (hd : d ∈ divisors (BoundingSieve.prodPrimes (self := s))) : (BoundingSieve.nu (self := s)) d ≠ 0 := by
  apply ne_of_gt
  rw [mem_divisors] at hd
  apply nu_pos_of_dvd_prodPrimes hd.left

def delta (n : ℕ) : ℝ := if n=1 then 1 else 0

theorem siftedSum_as_delta : siftedSum (s := s) = ∑ d ∈ s.support, (BoundingSieve.weights (self := s)) d * (delta) (Nat.gcd (BoundingSieve.prodPrimes (self := s)) d) :=
  by
  rw [siftedSum_eq_sum_support_mul_ite]
  simp only [delta]

theorem nu_lt_self_of_dvd_prodPrimes (d : ℕ) (hdP : d ∣ (BoundingSieve.prodPrimes (self := s))) (hd_ne_one : d ≠ 1) : (BoundingSieve.nu (self := s)) d < 1 :=
  nu_lt_one_of_dvd_prodPrimes hdP hd_ne_one

theorem selbergTerms_pos (l : ℕ) (hl : l ∣ (BoundingSieve.prodPrimes (self := s))) : 0 < (SelbergSieve.selbergTerms s) l := by
  rw [selbergTerms_apply]
  apply mul_pos
  · exact nu_pos_of_dvd_prodPrimes hl
  apply prod_pos
  intro p hp
  rw [one_div_pos]
  have hp_prime : p.Prime := prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ (BoundingSieve.prodPrimes (self := s)) := (Nat.dvd_of_mem_primeFactors hp).trans hl
  linarith only [s.nu_lt_one_of_prime p hp_prime hp_dvd]

theorem selbergTerms_mult : ArithmeticFunction.IsMultiplicative (SelbergSieve.selbergTerms s) := by
  unfold selbergTerms
  arith_mult

theorem one_div_selbergTerms_eq_conv_moebius_nu (l : ℕ) (hl : Squarefree l)
    (hnu_nonzero : (BoundingSieve.nu (self := s)) l ≠ 0) : 1 / (SelbergSieve.selbergTerms s) l = ∑ d ∈ l.divisors, (μ <| l / d) * ((BoundingSieve.nu (self := s)) d)⁻¹ :=
  by
  rw [selbergTerms_apply]
  simp only [one_div, prod_inv_distrib, mul_inv, inv_inv]
  rw [(s.nu_mult).prodPrimeFactors_one_sub _ hl.ne_zero]
  rw [mul_sum]
  apply symm
  rw [← Nat.sum_divisorsAntidiagonal' fun d e : ℕ => ↑(μ d) * ((BoundingSieve.nu (self := s)) e)⁻¹]
  rw [Nat.sum_divisorsAntidiagonal fun d e : ℕ => ↑(μ d) * ((BoundingSieve.nu (self := s)) e)⁻¹]
  apply sum_congr rfl; intro d hd
  have hd_dvd : d ∣ l := dvd_of_mem_divisors hd
  rw [←div_mult_of_dvd_squarefree (BoundingSieve.nu (self := s)) s.nu_mult l d (dvd_of_mem_divisors hd) hl, inv_div]
  · ring
  exact fun hz => hnu_nonzero (multiplicative_zero_of_zero_dvd (BoundingSieve.nu (self := s)) s.nu_mult hl hd_dvd hz)

theorem nu_eq_conv_one_div_selbergTerms (d : ℕ) (hdP : d ∣ (BoundingSieve.prodPrimes (self := s))) :
    ((BoundingSieve.nu (self := s)) d)⁻¹ = ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)), if l ∣ d then 1 / (SelbergSieve.selbergTerms s) l else 0 := by
  apply symm
  rw [←sum_filter, Nat.divisors_filter_dvd_of_dvd prodPrimes_ne_zero hdP]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero <| ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP
  revert hdP; revert d
  apply (@ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on ℝ _
    (fun l => 1 / (SelbergSieve.selbergTerms s) l) (fun l => ((BoundingSieve.nu (self := s)) l)⁻¹)
    {l | l ∣ (BoundingSieve.prodPrimes (self := s))} (fun _ _ hdiv hmem => Nat.dvd_trans hdiv hmem)).mpr
  intro l _ hlP
  rw [sum_divisorsAntidiagonal' (f:=fun x y => (μ <| x) * ((BoundingSieve.nu (self := s)) y)⁻¹) (n:=l)]
  apply symm
  exact one_div_selbergTerms_eq_conv_moebius_nu _ l
    (Squarefree.squarefree_of_dvd hlP s.prodPrimes_squarefree)
    (ne_of_gt <| nu_pos_of_dvd_prodPrimes hlP)

theorem conv_selbergTerms_eq_selbergTerms_mul_nu {d : ℕ} (hd : d ∣ (BoundingSieve.prodPrimes (self := s))) :
    (∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)), if l ∣ d then (SelbergSieve.selbergTerms s) l else 0) = (SelbergSieve.selbergTerms s) d * ((BoundingSieve.nu (self := s)) d)⁻¹ := by
  calc
    (∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)), if l ∣ d then (SelbergSieve.selbergTerms s) l else 0) =
        ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)), if l ∣ d then (SelbergSieve.selbergTerms s) (d / l) else 0 := by
      rw [← sum_over_dvd_ite prodPrimes_ne_zero hd,
        ← Nat.sum_divisorsAntidiagonal fun x _ => (SelbergSieve.selbergTerms s) x,
        Nat.sum_divisorsAntidiagonal' fun x _ => (SelbergSieve.selbergTerms s) x, sum_over_dvd_ite prodPrimes_ne_zero hd]
    _ = (SelbergSieve.selbergTerms s) d * ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)), if l ∣ d then 1 / (SelbergSieve.selbergTerms s) l else 0 := by
      rw [mul_sum]; apply sum_congr rfl; intro l hl
      rw [mul_ite_zero]; apply if_ctx_congr Iff.rfl _ (fun _ => rfl); intro h
      rw [← div_mult_of_dvd_squarefree (SelbergSieve.selbergTerms s) (selbergTerms_mult s) d l h]
      · ring
      · apply Squarefree.squarefree_of_dvd hd s.prodPrimes_squarefree
      · apply ne_of_gt; rw [mem_divisors] at hl; apply selbergTerms_pos; exact hl.left
    _ = (SelbergSieve.selbergTerms s) d * ((BoundingSieve.nu (self := s)) d)⁻¹ := by rw [← nu_eq_conv_one_div_selbergTerms s d hd]

theorem upper_bound_of_UpperBoundSieve (μPlus : UpperBoundSieve) :
    siftedSum (s := s) ≤ ∑ d ∈ divisors (BoundingSieve.prodPrimes (self := s)), μPlus d * multSum (s := s) d :=
  siftedSum_le_sum_of_upperMoebius _ μPlus.hμPlus

theorem siftedSum_le_mainSum_errSum_of_UpperBoundSieve (μPlus : UpperBoundSieve) :
    siftedSum (s := s) ≤ (BoundingSieve.totalMass (self := s)) * mainSum (s := s) μPlus + errSum (s := s) μPlus := by
  apply siftedSum_le_mainSum_errSum_of_upperMoebius _ μPlus.hμPlus

end SieveLemmas

section LambdaSquared

def lambdaSquared (weights : ℕ → ℝ) : ℕ → ℝ := fun d =>
  ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
    if d = Nat.lcm d1 d2 then weights d1 * weights d2 else 0

private theorem lambdaSquared_eq_zero_of_support_wlog {w : ℕ → ℝ} {y : ℝ}
    (hw : ∀ (d : ℕ), ¬d ^ 2 ≤ y → w d = 0)
    {d : ℕ} (hd : ¬↑d ≤ y) (d1 : ℕ) (d2 : ℕ) (h : d = Nat.lcm d1 d2) (hle : d1 ≤ d2) :
    w d1 * w d2 = 0 := by
  rw [hw d2, mul_zero]
  by_contra hyp; apply hd
  apply le_trans _ hyp
  norm_cast
  calc _ ≤ (d1.lcm d2) := by rw [h]
      _ ≤ (d1*d2) := Nat.div_le_self _ _
      _ ≤ _       := ?_
  · rw [sq]; gcongr

theorem lambdaSquared_eq_zero_of_support (w : ℕ → ℝ) (y : ℝ)
    (hw : ∀ d : ℕ, ¬d ^ 2 ≤ y → w d = 0) (d : ℕ) (hd : ¬d ≤ y) :
    lambdaSquared w d = 0 := by
  dsimp only [lambdaSquared]
  by_cases hy : 0 ≤ y
  swap
  · push Not at hd hy
    have : ∀ d' : ℕ, w d' = 0 := by
      intro d'; apply hw
      have : (0:ℝ) ≤ (d') ^ 2 := by norm_num
      linarith
    apply sum_eq_zero; intro d1 _
    apply sum_eq_zero; intro d2 _
    rw [this d1, this d2]
    simp only [mul_zero, ite_self]
  apply sum_eq_zero; intro d1 _
  apply sum_eq_zero; intro d2 _
  split_ifs with h
  swap
  · rfl
  rcases Nat.le_or_le d1 d2 with hle | hle
  · apply lambdaSquared_eq_zero_of_support_wlog hw hd d1 d2 h hle
  · rw [mul_comm]
    apply lambdaSquared_eq_zero_of_support_wlog hw hd d2 d1
      (Nat.lcm_comm d1 d2 ▸ h) hle

theorem upperMoebius_of_lambda_sq (weights : ℕ → ℝ) (hw : weights 1 = 1) :
    IsUpperMoebius <| lambdaSquared weights := by
  dsimp [IsUpperMoebius, lambdaSquared]
  intro n
  have h_sq :
    (∑ d ∈ n.divisors, ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
      if d = Nat.lcm d1 d2 then weights d1 * weights d2 else 0) =
      (∑ d ∈ n.divisors, weights d) ^ 2 := by
    rw [sq, mul_sum, conv_lambda_sq_larger_sum _ n, sum_comm]
    apply sum_congr rfl; intro d1 hd1
    rw [sum_mul, sum_comm]
    apply sum_congr rfl; intro d2 hd2
    rw [sum_ite_eq_of_mem']
    · ring
    rw [mem_divisors, Nat.lcm_dvd_iff]
    exact ⟨⟨dvd_of_mem_divisors hd1, dvd_of_mem_divisors hd2⟩, (mem_divisors.mp hd1).2⟩
  rw [h_sq]
  split_ifs with hn
  · rw [hn]; simp [hw]
  · apply sq_nonneg

theorem lambdaSquared_mainSum_eq_quad_form (w : ℕ → ℝ) :
    mainSum (s := s) (lambdaSquared w) =
      ∑ d1 ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d2 ∈ divisors (BoundingSieve.prodPrimes (self := s)),
        (BoundingSieve.nu (self := s)) d1 * w d1 * (BoundingSieve.nu (self := s)) d2 * w d2 * ((BoundingSieve.nu (self := s)) (d1.gcd d2))⁻¹ := by
  dsimp only [mainSum, lambdaSquared]
  trans (∑ d ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d1 ∈ divisors d, ∑ d2 ∈ divisors d,
          if d = d1.lcm d2 then w d1 * w d2 * (BoundingSieve.nu (self := s)) d else 0)
  · rw [sum_congr rfl]; intro d _
    rw [sum_mul, sum_congr rfl]; intro d1 _
    rw [sum_mul, sum_congr rfl]; intro d2 _
    rw [ite_zero_mul]

  trans (∑ d ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d1 ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d2 ∈ divisors (BoundingSieve.prodPrimes (self := s)),
          if d = d1.lcm d2 then w d1 * w d2 * (BoundingSieve.nu (self := s)) d else 0)
  · apply conv_lambda_sq_larger_sum
  rw [sum_comm, sum_congr rfl]; intro d1 hd1
  rw [sum_comm, sum_congr rfl]; intro d2 hd2
  have h : d1.lcm d2 ∣ (BoundingSieve.prodPrimes (self := s)) :=
    Nat.lcm_dvd_iff.mpr ⟨dvd_of_mem_divisors hd1, dvd_of_mem_divisors hd2⟩
  rw [sum_ite_eq_of_mem' (divisors (BoundingSieve.prodPrimes (self := s))) (d1.lcm d2) _ (mem_divisors.mpr ⟨h, prodPrimes_ne_zero⟩)]
  rw [s.nu_mult.map_lcm]
  · ring
  refine ne_of_gt (nu_pos_of_dvd_prodPrimes ?_)
  trans d1
  · exact Nat.gcd_dvd_left d1 d2
  · exact dvd_of_mem_divisors hd1

theorem lambdaSquared_mainSum_eq_diag_quad_form (w : ℕ → ℝ) :
    mainSum (s := s) (lambdaSquared w) =
      ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)),
        1 / (SelbergSieve.selbergTerms s) l * (∑ d ∈ divisors (BoundingSieve.prodPrimes (self := s)), if l ∣ d then (BoundingSieve.nu (self := s)) d * w d else 0) ^ 2 :=
  by
  rw [lambdaSquared_mainSum_eq_quad_form s w]
  trans (∑ d1 ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d2 ∈ divisors (BoundingSieve.prodPrimes (self := s)), (∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)),
          if l ∣ d1.gcd d2 then 1 / (SelbergSieve.selbergTerms s) l * ((BoundingSieve.nu (self := s)) d1 * w d1) * ((BoundingSieve.nu (self := s)) d2 * w d2) else 0))
  · apply sum_congr rfl; intro d1 hd1; apply sum_congr rfl; intro d2 _
    have hgcd_dvd: d1.gcd d2 ∣ (BoundingSieve.prodPrimes (self := s)) := Trans.trans (Nat.gcd_dvd_left d1 d2) (dvd_of_mem_divisors hd1)
    rw [nu_eq_conv_one_div_selbergTerms s _ hgcd_dvd, mul_sum]
    apply sum_congr rfl; intro l _
    rw [mul_ite_zero]; apply if_congr Iff.rfl _ rfl
    ring
  trans (∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d1 ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d2 ∈ divisors (BoundingSieve.prodPrimes (self := s)),
        if l ∣ Nat.gcd d1 d2 then 1 / selbergTerms s l * ((BoundingSieve.nu (self := s)) d1 * w d1) * ((BoundingSieve.nu (self := s)) d2 * w d2) else 0)
  · apply symm; rw [sum_comm, sum_congr rfl]; intro d1 _
    rw [sum_comm]
  apply sum_congr rfl; intro l _
  rw [sq, sum_mul, mul_sum, sum_congr rfl]; intro d1 _
  rw [mul_sum, mul_sum, sum_congr rfl]; intro d2 _
  rw [ite_zero_mul_ite_zero, mul_ite_zero]
  apply if_congr (Nat.dvd_gcd_iff) _ rfl;
  ring

end LambdaSquared

end SelbergSieve
