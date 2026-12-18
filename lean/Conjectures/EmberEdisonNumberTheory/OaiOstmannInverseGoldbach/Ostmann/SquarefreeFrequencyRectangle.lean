import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSieveDuality
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DivisorWeightedCoefficient
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CardinalKernelNorm
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MoebiusSquareRemoval

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/OuterDivisorNorm.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap

noncomputable def primeDivisorMultiples (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (a : ∀ U : Finset ℕ, ZMod U.toList.prod)
    (θ : Finset ℕ → ℝ) (Φ : 𝓢(ℝ, ℂ)) (R v : ℝ) (P : ℕ) (U : Finset ℕ) (s : ℕ) : ℂ :=
  (P : ℂ)⁻¹ * primeDivisorPositive Q hQ D a θ Φ R v U (s * P ^ 2)

theorem primeDivisorMultiples_combination_bound (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (a : ∀ U : Finset ℕ, ZMod U.toList.prod)
    (θ : Finset ℕ → ℝ) (Φ : 𝓢(ℝ, ℂ)) (R v H : ℝ) (s P : ℕ)
    (hP : 0 < P) (hs : 0 < s) (hR : 0 < R) (hv : 0 < v) (hH : 0 ≤ H)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) (c : Finset ℕ → ℂ)
    (hc : ∀ U ∈ Q.powerset, ‖c U‖ ≤ (1 / 16 : ℝ) ^ U.card) :
    ‖∑ U ∈ Q.powerset, c U * primeDivisorMultiples Q hQ D a θ Φ R v P U s‖ ≤
      (Real.sqrt Q.toList.prod * SchwartzMap.seminorm ℝ 0 0 Φ * Real.sqrt H) *
        (1 + 1 / 16 : ℝ) ^ Q.card / P := by
  have he : (∑ U ∈ Q.powerset, c U * primeDivisorMultiples Q hQ D a θ Φ R v P U s) =
      (P : ℂ)⁻¹ * ∑ U ∈ Q.powerset, c U * primeDivisorPositive Q hQ D a θ Φ R v U (s * P ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro U _
    unfold primeDivisorMultiples
    ring
  rw [he, norm_mul, norm_inv, Complex.norm_natCast]
  have hp := primeDivisorPositive_combination_uniform_bound Q hQ D a θ Φ R v H (s * P ^ 2)
    hR hv hH (Nat.mul_pos hs (pow_pos hP _)) hΦ c hc
  apply (mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr (Nat.cast_nonneg P))).trans_eq
  ring

theorem primeDivisorMultiples_norm_bound (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (a : ∀ U : Finset ℕ, ZMod U.toList.prod)
    (θ : Finset ℕ → ℝ) (Φ : 𝓢(ℝ, ℂ)) (R v H u : ℝ) (P : ℕ) (S : Finset ℕ)
    (hP : 0 < P) (hS : ∀ s ∈ S, 0 < s) (hR : 0 < R) (hv : 0 < v) (hH : 0 ≤ H) (hu : 0 ≤ u)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) (c : Finset ℕ → ℂ)
    (hc : ∀ U ∈ Q.powerset, ‖c U‖ ≤ (1 / 16 : ℝ) ^ U.card) :
    Real.sqrt (∑ s ∈ S, (u ^ s.primeFactors.card / (s : ℝ)) *
      ‖∑ U ∈ Q.powerset, c U * primeDivisorMultiples Q hQ D a θ Φ R v P U s‖ ^ 2) ≤
      ((Real.sqrt Q.toList.prod * SchwartzMap.seminorm ℝ 0 0 Φ * Real.sqrt H) *
        (1 + 1 / 16 : ℝ) ^ Q.card / P) *
          Real.sqrt (∑ s ∈ S, u ^ s.primeFactors.card / (s : ℝ)) := by
  apply sqrt_weighted_energy_le_uniform
  · positivity
  · intro s _; positivity
  · intro s hs
    exact primeDivisorMultiples_combination_bound Q hQ D a θ Φ R v H s P hP (hS s hs)
      hR hv hH hΦ c hc

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/OuterDivisorDecay.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap

theorem outer_divisor_factor_decay (T C mass : ℝ) (L K P : ℕ)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hmass : 0 ≤ mass)
    (hL : (L : ℝ) ≤ Real.exp (T / 25)) (hK : (K : ℝ) ≤ T)
    (hP : Real.exp T ≤ P) (hCbound : C ≤ Real.exp (T / 100))
    (hmassbound : mass ≤ Real.exp (T / 1000)) :
    (Real.sqrt L * C * (1 + 1 / 16 : ℝ) ^ K / P) * mass ≤ Real.exp (-9 * T / 10) := by
  have hsqrt : Real.sqrt L ≤ Real.exp (T / 50) := by
    apply (Real.sqrt_le_sqrt hL).trans_eq
    rw [← Real.exp_half]
    congr 1
    ring
  have heuler : (1 + 1 / 16 : ℝ) ^ K ≤ Real.exp (T / 16) := by
    have hbase : (1 + 1 / 16 : ℝ) ≤ Real.exp (1 / 16) := by linarith [Real.add_one_le_exp (1 / 16 : ℝ)]
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 + 1 / 16) hbase K
    rw [← Real.exp_nat_mul] at hp
    exact hp.trans (Real.exp_le_exp.mpr (by linarith))
  have hP0 : (0 : ℝ) < P := lt_of_lt_of_le (Real.exp_pos _) hP
  calc
    _ ≤ (Real.exp (T / 50) * Real.exp (T / 100) * Real.exp (T / 16) / Real.exp T) *
        Real.exp (T / 1000) := by gcongr
    _ = Real.exp (T / 50 + T / 100 + T / 16 - T + T / 1000) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub, ← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem eventual_outer_divisor_norm_decay (C₀ H : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hH : 0 ≤ H) (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (M P : ℕ) (S : Finset ℕ) (u : ℝ),
      (M : ℝ) ≤ Real.exp (C₀ * T) →
      (Q.card : ℝ) ≤ T ^ (9999999 / 10000000 : ℝ) →
      (Q.toList.prod : ℝ) ≤ Real.exp (T / 25) → Real.exp T ≤ P →
      (∀ s ∈ S, Squarefree s ∧ s ≤ M) → 0 ≤ u → u ≤ 2 * T ^ (1 / 1000000 : ℝ) →
      ∀ (D : ∀ p : ℕ, Finset (ZMod p))
        (a : ∀ U : Finset ℕ, ZMod U.toList.prod) (θ : Finset ℕ → ℝ)
        (R v : ℝ) (c : Finset ℕ → ℂ),
      0 < R → 0 < v → (∀ U ∈ Q.powerset, ‖c U‖ ≤ (1 / 16 : ℝ) ^ U.card) →
      Real.sqrt (∑ s ∈ S, (u ^ s.primeFactors.card / (s : ℝ)) *
        ‖∑ U ∈ Q.powerset, c U * primeDivisorMultiples Q hQ D a θ Φ R v P U s‖ ^ 2) ≤
        Real.exp (-9 * T / 10) := by
  let C := SchwartzMap.seminorm ℝ 0 0 Φ * Real.sqrt H
  have hC : 0 ≤ C := by dsimp [C]; positivity
  filter_upwards [squarefree_coefficient_budget C₀ (1 / 500) (by norm_num),
    eventually_ge_atTop (100 * C), eventually_ge_atTop (1 : ℝ)] with T hbudget hTC hT
  intro Q hQ M P S u hM hcard hL hP hS hu huU D a θ R v c hR hv hc
  have hT0 : 0 ≤ T := by linarith
  have hκ : T ^ (9999999 / 10000000 : ℝ) ≤ T := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hT (show (9999999 / 10000000 : ℝ) ≤ 1 by norm_num)
  have hmass := hbudget M S u hM hS hu (show u ≤ 4 * T ^ (1 / 1000000 : ℝ) by
    have hh : 0 ≤ T ^ (1 / 1000000 : ℝ) := Real.rpow_nonneg hT0 _
    linarith)
  have hmassroot : Real.sqrt (∑ s ∈ S, u ^ s.primeFactors.card / (s : ℝ)) ≤ Real.exp (T / 1000) := by
    apply (Real.sqrt_le_sqrt hmass).trans
    rw [← Real.exp_half]
    apply Real.exp_le_exp.mpr
    linarith
  have hCbound : C ≤ Real.exp (T / 100) := by linarith [Real.add_one_le_exp (T / 100)]
  have hPpos : 0 < P := by
    have hh : (0 : ℝ) < P := lt_of_lt_of_le (Real.exp_pos _) hP
    exact_mod_cast hh
  apply (primeDivisorMultiples_norm_bound Q hQ D a θ Φ R v H u P S hPpos
    (fun s hs => Nat.pos_of_ne_zero (hS s hs).1.ne_zero) hR hv hH hu hΦ c hc).trans
  have hdecay := outer_divisor_factor_decay T C
    (Real.sqrt (∑ s ∈ S, u ^ s.primeFactors.card / (s : ℝ))) Q.toList.prod Q.card P
    hT0 hC (Real.sqrt_nonneg _) hL (hcard.trans hκ) hP hCbound hmassroot
  convert hdecay using 1; dsimp [C]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/FullQuadraticCoefficient.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap

noncomputable def divisorQuadraticScalar
    (a : ∀ U : Finset ℕ, ZMod U.toList.prod) (V U : Finset ℕ) : ZMod U.toList.prod :=
  a U * (V.toList.prod : ZMod U.toList.prod)

theorem divisorQuadraticScalar_congr_point
    (a b : ∀ U : Finset ℕ, ZMod U.toList.prod) (V U : Finset ℕ) (h : a U = b U) :
    divisorQuadraticScalar a V U = divisorQuadraticScalar b V U := by
  exact congrArg (fun x : ZMod U.toList.prod => x * (V.toList.prod : ZMod U.toList.prod)) h

noncomputable def fullQuadraticCoefficient (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (D : ∀ p : ℕ, Finset (ZMod p))
    (a : ∀ U : Finset ℕ, ZMod U.toList.prod) (θ : Finset ℕ → ℝ)
    (Φ : 𝓢(ℝ, ℂ)) (R : ℝ) (P : ℕ) (c ξ : Finset ℕ → ℂ) (s : ℕ) : ℂ :=
  divisorWeightedCoefficient Q ξ (fun V s =>
    ∑ U ∈ Q.powerset, c U *
      primeDivisorMultiples Q hQ D (divisorQuadraticScalar a V) θ Φ R V.toList.prod P U s) s

theorem fullQuadraticCoefficient_one (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (D : ∀ p : ℕ, Finset (ZMod p))
    (a : ∀ U : Finset ℕ, ZMod U.toList.prod) (θ : Finset ℕ → ℝ)
    (Φ : 𝓢(ℝ, ℂ)) (R : ℝ) (c ξ : Finset ℕ → ℂ) (s : ℕ) :
    fullQuadraticCoefficient Q hQ D a θ Φ R 1 c ξ s =
      divisorWeightedCoefficient Q ξ (fun V s => ∑ U ∈ Q.powerset, c U *
        primeDivisorPositive Q hQ D (divisorQuadraticScalar a V) θ Φ R V.toList.prod U s) s := by
  simp only [fullQuadraticCoefficient, primeDivisorMultiples, one_pow, mul_one,
    Nat.cast_one, inv_one, one_mul]

theorem eventual_full_large_kernel_norm (C₀ H ε : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hC₀ : 0 ≤ C₀) (hH : 0 ≤ H) (hε : 0 < ε)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (M : ℕ) (S : Finset ℕ) (u : ℝ),
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      (∀ p ∈ Q, 1000000 ≤ p) → (M : ℝ) ≤ Real.exp (C₀ * T) →
      (∀ s ∈ S, Squarefree s) →
      (∀ s ∈ S, 4 * Q.toList.prod ^ 2 ≤ s ∧ s ≤ M) →
      (∀ s ∈ S, Q.toList.prod.Coprime s) →
      2 ≤ u → u ≤ 2 * T ^ (1 / 1000000 : ℝ) →
      ∀ (D : ∀ p : ℕ, Finset (ZMod p))
        (a : ∀ U : Finset ℕ, ZMod U.toList.prod) (θ : Finset ℕ → ℝ)
        (R : ℝ) (c ξ : Finset ℕ → ℂ),
      0 < R → (∀ U ∈ Q.powerset, ‖c U‖ ≤ (1 / 16 : ℝ) ^ U.card) →
      (∀ V ∈ Q.powerset, ‖ξ V‖ ≤ 1) →
      Real.sqrt (∑ s ∈ S, (u ^ s.primeFactors.card / (s : ℝ)) *
        ‖fullQuadraticCoefficient Q hQ D a θ Φ R 1 c ξ s‖ ^ 2) ≤
        Real.exp ((7 / 1000 + ε) * Q.card) := by
  filter_upwards [eventual_large_kernel_norm_card C₀ H ε Φ hC₀ hH hε hΦ] with T hn
  intro Q hQ M S u hK hlarge hM hS hrange hcop hu huU D a θ R c ξ hR hc hξ
  simp_rw [fullQuadraticCoefficient_one]
  refine (divisorWeightedCoefficient_energy_exp_le Q ξ _ S _
    (Real.exp ((3 / 500 + ε) * Q.card)) hlarge (fun _ _ => by positivity)
    (Real.exp_nonneg _) hξ ?_).trans_eq ?_
  · intro V hV
    have hVQ := Finset.mem_powerset.mp hV
    have hv : 0 < V.toList.prod := prime_list_prod_pos _
      (primeSet_list_prime V (fun p hp => hQ p (hVQ hp)))
    exact hn Q hQ M S u hK (fun p hp => by have := hlarge p hp; omega)
      hM hS hrange hcop hu huU D (divisorQuadraticScalar a V) θ R V.toList.prod c hR (by exact_mod_cast hv) hc
  · rw [← Real.exp_add]
    congr 1
    ring

theorem eventual_full_small_kernel_norm (C₀ H ε : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hC₀ : 0 ≤ C₀) (hH : 0 ≤ H) (hε : 0 < ε)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (M : ℕ) (S : Finset ℕ) (u : ℝ),
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      (∀ p ∈ Q, 1000000 ≤ p) → (M : ℝ) ≤ Real.exp (C₀ * T) →
      (∀ s ∈ S, Squarefree s ∧ s ≤ M ∧ s ≤ Q.toList.prod ^ 4) →
      0 ≤ u → u ≤ 2 * T ^ (1 / 1000000 : ℝ) →
      ∀ (D : ∀ p : ℕ, Finset (ZMod p))
        (a : ∀ U : Finset ℕ, ZMod U.toList.prod) (θ : Finset ℕ → ℝ)
        (R : ℝ) (c ξ : Finset ℕ → ℂ),
      (Q.toList.prod : ℝ) ^ 6 ≤ R →
      (∀ U ∈ Q.powerset, ‖c U‖ ≤ (1 / 16 : ℝ) ^ U.card) →
      (∀ V ∈ Q.powerset, ‖ξ V‖ ≤ 1) →
      Real.sqrt (∑ s ∈ S, (u ^ s.primeFactors.card / (s : ℝ)) *
        ‖fullQuadraticCoefficient Q hQ D a θ Φ R 1 c ξ s‖ ^ 2) ≤
        Real.exp ((101 / 1000 + ε) * Q.card) := by
  filter_upwards [eventual_small_kernel_norm_card C₀ H ε Φ hC₀ hH hε hΦ] with T hn
  intro Q hQ M S u hK hlarge hM hS hu huU D a θ R c ξ hR hc hξ
  simp_rw [fullQuadraticCoefficient_one]
  refine (divisorWeightedCoefficient_energy_exp_le Q ξ _ S _
    (Real.exp ((1 / 10 + ε) * Q.card)) hlarge (fun _ _ => by positivity)
    (Real.exp_nonneg _) hξ ?_).trans_eq ?_
  · intro V hV
    have hVQ := Finset.mem_powerset.mp hV
    have hv : 0 < V.toList.prod := prime_list_prod_pos _
      (primeSet_list_prime V (fun p hp => hQ p (hVQ hp)))
    have hvL := primeSet_prod_le_of_subset Q V hQ hVQ
    exact hn Q hQ M S u hK hM hS hu huU D (divisorQuadraticScalar a V) θ R V.toList.prod c hR
      (by exact_mod_cast hv) (by exact_mod_cast hvL) hc
  · rw [← Real.exp_add]
    congr 1
    ring

theorem eventual_full_outer_divisor_decay (C₀ H : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hH : 0 ≤ H) (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (M P : ℕ) (S : Finset ℕ) (u : ℝ),
      (M : ℝ) ≤ Real.exp (C₀ * T) →
      (Q.card : ℝ) ≤ T ^ (9999999 / 10000000 : ℝ) →
      (∀ p ∈ Q, 1000000 ≤ p) →
      (Q.toList.prod : ℝ) ≤ Real.exp (T / 25) → Real.exp T ≤ P →
      (∀ s ∈ S, Squarefree s ∧ s ≤ M) → 0 ≤ u → u ≤ 2 * T ^ (1 / 1000000 : ℝ) →
      ∀ (D : ∀ p : ℕ, Finset (ZMod p))
        (a : ∀ U : Finset ℕ, ZMod U.toList.prod) (θ : Finset ℕ → ℝ)
        (R : ℝ) (c ξ : Finset ℕ → ℂ),
      0 < R → (∀ U ∈ Q.powerset, ‖c U‖ ≤ (1 / 16 : ℝ) ^ U.card) →
      (∀ V ∈ Q.powerset, ‖ξ V‖ ≤ 1) →
      Real.sqrt (∑ s ∈ S, (u ^ s.primeFactors.card / (s : ℝ)) *
        ‖fullQuadraticCoefficient Q hQ D a θ Φ R P c ξ s‖ ^ 2) ≤
        Real.exp (-4 * T / 5) := by
  filter_upwards [eventual_outer_divisor_norm_decay C₀ H Φ hH hΦ,
    eventually_ge_atTop (1 : ℝ)] with T hn hT
  intro Q hQ M P S u hM hK hlarge hL hP hS hu huU D a θ R c ξ hR hc hξ
  have hKT : (Q.card : ℝ) ≤ T := hK.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hT (show (9999999 / 10000000 : ℝ) ≤ 1 by norm_num))
  refine (divisorWeightedCoefficient_energy_exp_le Q ξ _ S _
    (Real.exp (-9 * T / 10)) hlarge (fun _ _ => by positivity)
    (Real.exp_nonneg _) hξ ?_).trans ?_
  · intro V hV
    have hVQ := Finset.mem_powerset.mp hV
    have hv : 0 < V.toList.prod := prime_list_prod_pos _
      (primeSet_list_prime V (fun p hp => hQ p (hVQ hp)))
    exact hn Q hQ M P S u hM hK hL hP hS hu huU D (divisorQuadraticScalar a V) θ R V.toList.prod c hR
      (by exact_mod_cast hv) hc
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/DivisorCoefficientError.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap

theorem sixteenth_divisor_weight_bound (K : ℕ) :
    (1 + 1 / 16 : ℝ) ^ K ≤ Real.exp ((K : ℝ) / 16) := by
  have hb : (1 + 1 / 16 : ℝ) ≤ Real.exp (1 / 16) := by
    linarith [Real.add_one_le_exp (1 / 16 : ℝ)]
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 + 1 / 16) hb K
  simpa only [← Real.exp_nat_mul, div_eq_mul_inv, one_mul] using hp

theorem divisor_combination_difference_bound (Q : Finset ℕ)
    (c f g : Finset ℕ → ℂ) (δ : ℝ) (_hδ : 0 ≤ δ)
    (hc : ∀ U ∈ Q.powerset, ‖c U‖ ≤ (1 / 16 : ℝ) ^ U.card)
    (he : ∀ U ∈ Q.powerset, ‖f U - g U‖ ≤ δ) :
    ‖(∑ U ∈ Q.powerset, c U * f U) - ∑ U ∈ Q.powerset, c U * g U‖ ≤
      δ * (1 + 1 / 16 : ℝ) ^ Q.card := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ U ∈ Q.powerset, δ * (1 / 16 : ℝ) ^ U.card := by
      apply Finset.sum_le_sum
      intro U hU
      rw [norm_mul, mul_comm δ]
      exact mul_le_mul (hc U hU) (he U hU) (norm_nonneg _) (by positivity)
    _ = _ := by rw [← Finset.mul_sum, sum_powerset_power_card]

theorem fullQuadraticCoefficient_difference_bound (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (D : ∀ p : ℕ, Finset (ZMod p))
    (a : ∀ U : Finset ℕ, ZMod U.toList.prod) (θ θ' : Finset ℕ → ℝ)
    (Φ : 𝓢(ℝ, ℂ)) (R R' : ℝ) (P : ℕ) (c ξ : Finset ℕ → ℂ) (s : ℕ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hc : ∀ U ∈ Q.powerset, ‖c U‖ ≤ (1 / 16 : ℝ) ^ U.card)
    (hξ : ∀ V ∈ Q.powerset, ‖ξ V‖ ≤ 1)
    (he : ∀ V ∈ Q.powerset, ∀ U ∈ Q.powerset,
      ‖primeDivisorMultiples Q hQ D (divisorQuadraticScalar a V) θ Φ R V.toList.prod P U s -
        primeDivisorMultiples Q hQ D (divisorQuadraticScalar a V) θ' Φ R' V.toList.prod P U s‖ ≤ δ) :
    ‖fullQuadraticCoefficient Q hQ D a θ Φ R P c ξ s -
      fullQuadraticCoefficient Q hQ D a θ' Φ R' P c ξ s‖ ≤
      (δ * (1 + 1 / 16 : ℝ) ^ Q.card) *
        ∑ V ∈ Q.powerset, (Real.sqrt (V.toList.prod : ℝ))⁻¹ := by
  let F : Finset ℕ → ℕ → ℂ := fun V s =>
    (∑ U ∈ Q.powerset, c U * primeDivisorMultiples Q hQ D (divisorQuadraticScalar a V) θ Φ R V.toList.prod P U s) -
      ∑ U ∈ Q.powerset, c U * primeDivisorMultiples Q hQ D (divisorQuadraticScalar a V) θ' Φ R' V.toList.prod P U s
  have hd : fullQuadraticCoefficient Q hQ D a θ Φ R P c ξ s -
      fullQuadraticCoefficient Q hQ D a θ' Φ R' P c ξ s =
        divisorWeightedCoefficient Q ξ F s := by
    simp only [fullQuadraticCoefficient, divisorWeightedCoefficient, F, mul_sub,
      Finset.sum_sub_distrib]
  rw [hd]
  exact divisorWeightedCoefficient_norm_le Q ξ F s _ (by positivity) hξ
    (fun V hV => divisor_combination_difference_bound Q c _ _ δ hδ hc (he V hV))

theorem full_coefficient_grid_error_budget (Q : Finset ℕ) (T : ℝ)
    (hT : 0 ≤ T) (hcard : (Q.card : ℝ) ≤ T) (hQ : ∀ p ∈ Q, 1000000 ≤ p) :
    (Real.exp (-128 * T) * (1 + 1 / 16 : ℝ) ^ Q.card) *
      (∑ V ∈ Q.powerset, (Real.sqrt (V.toList.prod : ℝ))⁻¹) ≤ Real.exp (-127 * T) := by
  calc
    _ ≤ (Real.exp (-128 * T) * Real.exp ((Q.card : ℝ) / 16)) *
        Real.exp ((Q.card : ℝ) / 1000) := by
      gcongr
      · exact sixteenth_divisor_weight_bound Q.card
      · exact reciprocal_sqrt_divisor_mass_le Q hQ
    _ = Real.exp (-128 * T + Q.card / 16 + Q.card / 1000) := by
      rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/UniformQuadraticGrid.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped SchwartzMap


theorem eventual_uniform_quadratic_grid (H : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hH : 0 ≤ H) (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ θ R : ℝ,
      0 ≤ θ → θ ≤ 1 → 1 ≤ R → R ≤ Real.exp (14 * T) →
      ∃ j ∈ quadraticParameterGrid (Real.exp (14 * T)) (Real.exp (-200 * T)),
        0 ≤ quadraticGridPhase (Real.exp (-200 * T)) j ∧
        quadraticGridPhase (Real.exp (-200 * T)) j ≤ 1 ∧
        1 ≤ quadraticGridScale (Real.exp (-200 * T)) j ∧
        quadraticGridScale (Real.exp (-200 * T)) j ≤ Real.exp (14 * T) ∧
        |R - quadraticGridScale (Real.exp (-200 * T)) j| ≤ Real.exp (-200 * T) ∧
        ∀ (q s : ℕ) [NeZero q] (g : ZMod q → ℂ) (B : ℝ) (a : ZMod q) (v h₀ : ℝ),
          (∀ x, ‖g x‖ ≤ B) → 1 ≤ q → (q : ℝ) ≤ Real.exp T →
          1 ≤ s → (s : ℝ) ≤ Real.exp (28 * T) →
          1 ≤ v → v ≤ Real.exp T → 0 ≤ B → B ≤ Real.exp T →
          ‖positiveQuadraticSum g a (h₀ + θ) Φ R v s -
            positiveQuadraticSum g a (h₀ + quadraticGridPhase (Real.exp (-200 * T)) j) Φ
              (quadraticGridScale (Real.exp (-200 * T)) j) v s‖ ≤ Real.exp (-128 * T) := by
  filter_upwards [Real.tendsto_exp_atTop.eventually_ge_atTop (2 : ℝ),
    Real.tendsto_exp_atTop.eventually_ge_atTop (2 * Real.pi),
    Real.tendsto_exp_atTop.eventually_ge_atTop H,
    Real.tendsto_exp_atTop.eventually_ge_atTop (SchwartzMap.seminorm ℝ 0 0 Φ),
    Real.tendsto_exp_atTop.eventually_ge_atTop (SchwartzMap.seminorm ℝ 0 1 Φ)] with T hX hpi hHX hΦ0 hΦ1
  intro θ R hθ0 hθ1 hR hRR
  obtain ⟨j, hj, hjθ0, hjθ, hjR1, hjR, hjθδ, hjRδ⟩ :=
    quadraticParameterGrid_covers (Real.exp (14 * T)) (Real.exp (-200 * T)) θ R
      (Real.exp_pos _) hθ0 hθ1 hR hRR
  refine ⟨j, hj, hjθ0, hjθ.trans hθ1, hjR1, hjR.trans hRR, hjRδ.le, ?_⟩
  intro q s _ g B a v h₀ hg hq1 hq hs1 hs hv1 hv hB0 hB
  have hs' : (s : ℝ) ≤ (Real.exp T) ^ 28 := by simpa only [← Real.exp_nat_mul, Nat.cast_ofNat] using hs
  have hR' : Real.exp (14 * T) ≤ (Real.exp T) ^ 14 := by rw [← Real.exp_nat_mul]; norm_num
  have herror := quadraticGridError_le_power (Real.exp T) q s B (Real.exp (14 * T)) v H Φ
    hX hpi hq1 hq hs1 hs' hv1 hv hB0 hB (Real.exp_nonneg _) hR' hH hHX hΦ0 hΦ1
  have hpoint := positiveQuadraticSum_parameter_sub_bound g B hg a (h₀ + θ)
    (h₀ + quadraticGridPhase (Real.exp (-200 * T)) j) Φ R
    (quadraticGridScale (Real.exp (-200 * T)) j) (Real.exp (14 * T)) v H
    (Real.exp (-200 * T)) s hR hjR1 hRR (hjR.trans hRR) (by linarith) hH (by omega)
    (by simpa only [add_sub_add_left_eq_sub] using hjθδ.le) hjRδ.le hΦ
  apply hpoint.trans
  calc
    _ ≤ (Real.exp T) ^ 72 * Real.exp (-200 * T) :=
      mul_le_mul_of_nonneg_right herror (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/OuterDivisorGrid.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped SchwartzMap

theorem eventual_uniform_outer_divisor_grid (H : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hH : 0 ≤ H) (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ θ R : ℝ,
      0 ≤ θ → θ ≤ 1 → 1 ≤ R → R ≤ Real.exp (14 * T) →
      ∃ j ∈ quadraticParameterGrid (Real.exp (14 * T)) (Real.exp (-200 * T)),
        0 ≤ quadraticGridPhase (Real.exp (-200 * T)) j ∧
        quadraticGridPhase (Real.exp (-200 * T)) j ≤ 1 ∧
        1 ≤ quadraticGridScale (Real.exp (-200 * T)) j ∧
        quadraticGridScale (Real.exp (-200 * T)) j ≤ Real.exp (14 * T) ∧
        |R - quadraticGridScale (Real.exp (-200 * T)) j| ≤ Real.exp (-200 * T) ∧
        ∀ (q s P : ℕ) [NeZero q] (g : ZMod q → ℂ) (B : ℝ) (a : ZMod q) (v h₀ : ℝ),
          (∀ x, ‖g x‖ ≤ B) → 1 ≤ q → (q : ℝ) ≤ Real.exp T →
          1 ≤ s → (s : ℝ) ≤ Real.exp (14 * T) →
          0 < P → (P : ℝ) ≤ Real.exp (7 * T) →
          1 ≤ v → v ≤ Real.exp T → 0 ≤ B → B ≤ Real.exp T →
          ‖positiveQuadraticMultiples g a (h₀ + θ) Φ R v s P -
            positiveQuadraticMultiples g a (h₀ + quadraticGridPhase (Real.exp (-200 * T)) j) Φ
              (quadraticGridScale (Real.exp (-200 * T)) j) v s P‖ ≤ Real.exp (-128 * T) := by
  filter_upwards [eventual_uniform_quadratic_grid H Φ hH hΦ] with T hgrid
  intro θ R hθ0 hθ1 hR hRR
  obtain ⟨j, hj, hjθ0, hjθ1, hjR1, hjRmax, hjRδ, hpoint⟩ := hgrid θ R hθ0 hθ1 hR hRR
  refine ⟨j, hj, hjθ0, hjθ1, hjR1, hjRmax, hjRδ, ?_⟩
  intro q s P _ g B a v h₀ hg hq1 hq hs1 hs hP hPU hv1 hv hB0 hB
  have hsp1 : 1 ≤ s * P ^ 2 := Nat.mul_pos hs1 (pow_pos hP _)
  have hsp : ((s * P ^ 2 : ℕ) : ℝ) ≤ Real.exp (28 * T) := by
    push_cast
    calc
      _ ≤ Real.exp (14 * T) * (Real.exp (7 * T)) ^ 2 := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num; ring
  have hp := hpoint q (s * P ^ 2) g B a v h₀ hg hq1 hq hsp1 hsp hv1 hv hB0 hB
  rw [positiveQuadraticMultiples_eq g a (h₀ + θ) Φ R v s P hP (by linarith) (by linarith),
    positiveQuadraticMultiples_eq g a _ Φ _ v s P hP (by linarith) (by linarith),
    ← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr (Nat.cast_nonneg P))).trans
  exact mul_le_of_le_one_left (Real.exp_nonneg _) (inv_le_one_of_one_le₀ (by exact_mod_cast hP))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/SquarefreeFrequencyRectangle.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def squarefreeKernelSupport (L N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun s => Squarefree s ∧ s.Coprime L)

theorem mem_squarefreeKernelSupport (L N s : ℕ) :
    s ∈ squarefreeKernelSupport L N ↔ 1 ≤ s ∧ s ≤ N ∧ Squarefree s ∧ s.Coprime L := by
  simp only [squarefreeKernelSupport, Finset.mem_filter, Finset.mem_Icc]
  tauto

theorem frequencyTriples_rectangle (L N : ℕ) (hL : Squarefree L) :
    frequencyTriples L N =
      ((squarefreeKernelSupport L N).product (L.divisors.product (Finset.Icc 1 N))).filter
        (fun z => z.1 * z.2.1 * z.2.2 ^ 2 ≤ N) := by
  classical
  ext z
  rcases z with ⟨s, v, w⟩
  simp only [mem_frequencyTriples, Finset.mem_filter, Finset.product_eq_sprod,
    Finset.mem_product, Finset.mem_Icc, mem_squarefreeKernelSupport]
  constructor
  · rintro ⟨hs, hsN, hv, hw, hwN, hsv, hcop, hval⟩
    exact ⟨⟨⟨hs, hsN, hsv.of_mul_left, hcop⟩, hv, hw, hwN⟩, hval⟩
  · rintro ⟨⟨⟨hs, hsN, hsf, hcop⟩, hv, hw, hwN⟩, hval⟩
    have hvd := (Nat.mem_divisors.mp hv).1
    have hvf : Squarefree v := hL.squarefree_of_dvd hvd
    have hsv : Squarefree (s * v) := squarefree_mul_iff.mpr
      ⟨Nat.coprime_iff_isRelPrime.mp (hcop.of_dvd_right hvd), hsf, hvf⟩
    exact ⟨hs, hsN, hv, hw, hwN, hsv, hcop, hval⟩

theorem sum_frequencyTriples_rectangle (L N : ℕ) (hL : Squarefree L)
    (F : ℕ × ℕ × ℕ → ℂ)
    (hF : ∀ z, N < z.1 * z.2.1 * z.2.2 ^ 2 → F z = 0) :
    (∑ z ∈ frequencyTriples L N, F z) =
      ∑ s ∈ squarefreeKernelSupport L N, ∑ v ∈ L.divisors, ∑ w ∈ Finset.Icc 1 N, F (s, v, w) := by
  classical
  rw [frequencyTriples_rectangle L N hL]
  calc
    _ = ∑ z ∈ (squarefreeKernelSupport L N).product (L.divisors.product (Finset.Icc 1 N)), F z := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro z hz hn
      apply hF
      by_contra hh
      exact hn (Finset.mem_filter.mpr ⟨hz, by omega⟩)
    _ = _ := by simp only [Finset.product_eq_sprod, Finset.sum_product]


theorem rectangular_frequency_moebius_expansion (L N : ℕ) (hL : Squarefree L)
    {M : ℕ} (hM : 0 < M) (χ : DirichletCharacter ℂ M) (hχ : χ.IsQuadratic)
    (F : ℕ → ℂ) (hF : ∀ u, N < u → F u = 0) :
    (∑ u ∈ Finset.Icc 1 N, χ (u : ZMod M) * F u) =
      ∑ P ∈ M.divisors, (ArithmeticFunction.moebius P : ℂ) *
        ∑ s ∈ squarefreeKernelSupport L N, χ (s : ZMod M) *
          ∑ v ∈ L.divisors, χ (v : ZMod M) *
            ∑ w ∈ (Finset.Icc 1 N).filter (fun w => P ∣ w), F (s * v * w ^ 2) := by
  classical
  rw [squarefree_frequency_moebius_expansion L N (Nat.pos_of_ne_zero hL.ne_zero) hM χ hχ F]
  apply Finset.sum_congr rfl
  intro P _
  congr 1
  rw [Finset.sum_filter]
  rw [sum_frequencyTriples_rectangle L N hL _ (by
    intro z hz
    simp only [hF _ hz, mul_zero, ite_self])]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  split_ifs <;> ring

end Ostmann

end OAI

end
