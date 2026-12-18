import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PageRegularAverage
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WeightedQuadraticCorrelation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeSetDivisorSum
import Mathlib.Algebra.BigOperators.Intervals
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticCommonCutoff
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseKernelMeans
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DivisorPowerBound

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/HighWeightQuadraticWaves.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators ComplexConjugate SchwartzMap

theorem eventual_high_weight_quadratic_waves (C : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ (U V : Finset ℕ)
      (hpU : ∀ p ∈ U, p.Prime) (hpV : ∀ p ∈ V, p.Prime)
      (N : ℕ) (S : Finset ℕ) (u : ℝ),
      0 < N → 2 * (U ∪ V).toList.prod ^ 2 ≤ N → (2 * N : ℝ) ≤ Real.exp (C * T) →
      (∀ s ∈ S, Squarefree s) → (∀ s ∈ S, s ∈ Finset.Ioc N (2 * N)) →
      (∀ s ∈ S, (U ∪ V).toList.prod.Coprime s) →
      2 ≤ u → u ≤ 4 * T ^ (1 / 1000000 : ℝ) →
      (∀ s ∈ S, Real.exp (T ^ (9999999 / 10000000 : ℝ) / 200) < u ^ s.primeFactors.card) →
      ∀ {ι κ : Type*} (D : ∀ p : ℕ, Finset (ZMod p)) (W : Finset ι) (W' : Finset κ)
        (a : ι → (ZMod U.toList.prod)ˣ) (b : κ → (ZMod V.toList.prod)ˣ)
        (Φ Ψ : 𝓢(ℝ, ℂ)) (α Y : ι → ℝ) (β Z : κ → ℝ) (R v H : ℝ),
      0 < R → 0 < v →
      (W.card : ℝ) * W'.card ≤ H * R * Real.sqrt ((U.toList.prod : ℝ) * V.toList.prod) / ((N : ℝ) * v) →
      let : NeZero U.toList.prod := ⟨(prime_list_prod_pos _ (primeSet_list_prime U hpU)).ne'⟩
      let : NeZero V.toList.prod := ⟨(prime_list_prod_pos _ (primeSet_list_prime V hpV)).ne'⟩
      ‖∑ s ∈ S, (u ^ s.primeFactors.card : ℂ) *
        (normalizedDensityWaveSum (densityFourier
          (densityCRTList U.toList (primeSet_list_prime U hpU) (primeSet_list_coprime U hpU) D).value)
          W a Φ α Y R v s *
        conj (normalizedDensityWaveSum (densityFourier
          (densityCRTList V.toList (primeSet_list_prime V hpV) (primeSet_list_coprime V hpV) D).value)
          W' b Ψ β Z R v s) / (s : ℂ))‖ ≤
        H * (SchwartzMap.seminorm ℝ 0 0 Φ * SchwartzMap.seminorm ℝ 0 0 Ψ) *
          Real.exp (-10 * T ^ (9999999 / 10000000 : ℝ)) := by
  filter_upwards [eventual_high_weight_density_wave C] with T hT
  intro U V hpU hpV N S u hN hsize hcut hS hrange hcop hu huU hhigh ι κ D W W' a b
    Φ Ψ α Y β Z R v H hR hv hcount _ _
  let g := densityFourier
    (densityCRTList U.toList (primeSet_list_prime U hpU) (primeSet_list_coprime U hpU) D).value
  let h := densityFourier
    (densityCRTList V.toList (primeSet_list_prime V hpV) (primeSet_list_coprime V hpV) D).value
  let B := SchwartzMap.seminorm ℝ 0 0 Φ * SchwartzMap.seminorm ℝ 0 0 Ψ
  let E := Real.exp (-10 * T ^ (9999999 / 10000000 : ℝ))
  have hpair (w : ι) (_hw : w ∈ W) (z : κ) (_hz : z ∈ W') :
      ‖∑ s ∈ S, (u ^ s.primeFactors.card : ℂ) *
        (densityWave g (a w) Φ (α w) (Y w) s *
          conj (densityWave h (b z) Ψ (β z) (Z z) s))‖ ≤ B * ((N : ℝ) * E) :=
    hT U V hpU hpV N S u hsize hcut hS hrange hcop hu huU hhigh D (a w) (b z)
      Φ Ψ (α w) (β z) (Y w) (Z z)
  have hd : (0 : ℝ) < U.toList.prod := by
    exact_mod_cast prime_list_prod_pos _ (primeSet_list_prime U hpU)
  have he : (0 : ℝ) < V.toList.prod := by
    exact_mod_cast prime_list_prod_pos _ (primeSet_list_prime V hpV)
  have hn := weighted_normalized_quadratic_pair_bound S W W' (fun s => (s : ℝ))
    (fun s => (u ^ s.primeFactors.card : ℂ))
    (fun w s => densityWave g (a w) Φ (α w) (Y w) s)
    (fun z s => densityWave h (b z) Ψ (β z) (Z z) s)
    R U.toList.prod V.toList.prod v (B * ((N : ℝ) * E)) hR hd he hv
    (by intro s hs; exact_mod_cast lt_of_le_of_lt (Nat.zero_le N) (Finset.mem_Ioc.mp (hrange s hs)).1) hpair
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  change _ ≤ H * B * E
  apply hn.trans
  have hc := quadratic_pair_count_cancellation R U.toList.prod V.toList.prod v N B E H
    hR hd he hv hNR (by dsimp [B]; positivity) (by dsimp [E]; positivity) W.card W'.card hcount
  convert hc using 1
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/HighWeightPrimeSet.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators ComplexConjugate SchwartzMap

theorem eventual_high_weight_primeSet_correlation (C₀ : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ (U V : Finset ℕ)
      (hpU : ∀ p ∈ U, p.Prime) (hpV : ∀ p ∈ V, p.Prime)
      (N : ℕ) (S : Finset ℕ) (u : ℝ),
      0 < N → 2 * (U ∪ V).toList.prod ^ 2 ≤ N → (2 * N : ℝ) ≤ Real.exp (C₀ * T) →
      (∀ s ∈ S, Squarefree s) → (∀ s ∈ S, s ∈ Finset.Ioc N (2 * N)) →
      (∀ s ∈ S, (U ∪ V).toList.prod.Coprime s) →
      2 ≤ u → u ≤ 4 * T ^ (1 / 1000000 : ℝ) →
      (∀ s ∈ S, Real.exp (T ^ (9999999 / 10000000 : ℝ) / 200) < u ^ s.primeFactors.card) →
      ∀ (D : ∀ p : ℕ, Finset (ZMod p)) (W W' : Finset ℕ)
        (a : ZMod U.toList.prod) (b : ZMod V.toList.prod)
        (Φ Ψ : 𝓢(ℝ, ℂ)) (θ η R v H : ℝ),
      0 < R → 0 < v → 0 ≤ H →
      (∀ w ∈ W, 0 < w ∧ (w : ℝ) ^ 2 ≤ H * R * U.toList.prod / ((N : ℝ) * v)) →
      (∀ w ∈ W', 0 < w ∧ (w : ℝ) ^ 2 ≤ H * R * V.toList.prod / ((N : ℝ) * v)) →
      ‖∑ s ∈ S, (u ^ s.primeFactors.card : ℂ) *
        (primeSetQuadraticSum U hpU D W a θ Φ R v s *
          conj (primeSetQuadraticSum V hpV D W' b η Ψ R v s) / (s : ℂ))‖ ≤
        H * (SchwartzMap.seminorm ℝ 0 0 Φ * SchwartzMap.seminorm ℝ 0 0 Ψ) *
          Real.exp (-10 * T ^ (9999999 / 10000000 : ℝ)) := by
  filter_upwards [eventual_high_weight_quadratic_waves C₀] with T hT
  intro U V hpU hpV N S u hN hsize hcut hS hrange hcop hu huU hhigh D W W' a b
    Φ Ψ θ η R v H hR hv hH hW hW'
  let : NeZero U.toList.prod := ⟨(prime_list_prod_pos _ (primeSet_list_prime U hpU)).ne'⟩
  let : NeZero V.toList.prod := ⟨(prime_list_prod_pos _ (primeSet_list_prime V hpV)).ne'⟩
  have heU (s : ℕ) := primeSetQuadraticSum_eq_unit_waves U hpU D W a θ Φ R v s
    (fun w hw => (hW w hw).1) hR hv
  have heV (s : ℕ) := primeSetQuadraticSum_eq_unit_waves V hpV D W' b η Ψ R v s
    (fun w hw => (hW' w hw).1) hR hv
  simp_rw [heU, heV]
  apply hT U V hpU hpV N S u hN hsize hcut hS hrange hcop hu huU hhigh D
    (unitQuadraticSupport W a) (unitQuadraticSupport W' b)
    (quadraticUnitScalar a) (quadraticUnitScalar b) Φ Ψ
    (fun w => θ * v * (w : ℝ) ^ 2 / U.toList.prod)
    (fun w => R * U.toList.prod / (v * (w : ℝ) ^ 2))
    (fun w => η * v * (w : ℝ) ^ 2 / V.toList.prod)
    (fun w => R * V.toList.prod / (v * (w : ℝ) ^ 2)) R v H hR hv
  exact quadratic_support_pair_count _ _ R U.toList.prod V.toList.prod v N H hR
    (by exact_mod_cast prime_list_prod_pos _ (primeSet_list_prime U hpU)) hv
    (by exact_mod_cast hN) hH
    (fun w hw => hW w (unitQuadraticSupport_subset W a hw))
    (fun w hw => hW' w (unitQuadraticSupport_subset W' b hw))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/HighWeightDivisorEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators ComplexConjugate SchwartzMap

theorem eventual_high_weight_divisor_energy (C₀ : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
      (N : ℕ) (S : Finset ℕ) (u : ℝ),
      0 < N → 2 * P.toList.prod ^ 2 ≤ N → (2 * N : ℝ) ≤ Real.exp (C₀ * T) →
      (P.card : ℝ) ≤ T ^ (9999999 / 10000000 : ℝ) →
      (∀ s ∈ S, Squarefree s) → (∀ s ∈ S, s ∈ Finset.Ioc N (2 * N)) →
      (∀ s ∈ S, P.toList.prod.Coprime s) → 2 ≤ u → u ≤ 4 * T ^ (1 / 1000000 : ℝ) →
      (∀ s ∈ S, Real.exp (T ^ (9999999 / 10000000 : ℝ) / 200) < u ^ s.primeFactors.card) →
      ∀ (D : ∀ p : ℕ, Finset (ZMod p)) (W : Finset ℕ → Finset ℕ)
        (a : ∀ U : Finset ℕ, ZMod U.toList.prod) (θ : Finset ℕ → ℝ)
        (Φ : 𝓢(ℝ, ℂ)) (R v H : ℝ) (c : Finset ℕ → ℂ),
      0 < R → 0 < v → 0 ≤ H →
      (∀ U ⊆ P, ∀ w ∈ W U, 0 < w ∧ (w : ℝ) ^ 2 ≤ H * R * U.toList.prod / ((N : ℝ) * v)) →
      (∀ U ∈ P.powerset, ‖c U‖ ≤ (1 / 16 : ℝ) ^ U.card) →
      (∑ s ∈ S, (u ^ s.primeFactors.card / (s : ℝ)) *
        ‖∑ U ∈ P.powerset, c U * primeDivisorQuadratic P hP D W a θ Φ R v U s‖ ^ 2) ≤
        (H * (SchwartzMap.seminorm ℝ 0 0 Φ) ^ 2) *
          Real.exp (-9 * T ^ (9999999 / 10000000 : ℝ)) := by
  filter_upwards [eventual_high_weight_primeSet_correlation C₀,
    eventually_ge_atTop (1 : ℝ)] with T hT hT1
  intro P hP N S u hN hsize hcut hcard hS hrange hcop hu huU hhigh D W a θ Φ R v H c
    hR hv hH hW hc
  let K := T ^ (9999999 / 10000000 : ℝ)
  let B := H * (SchwartzMap.seminorm ℝ 0 0 Φ) ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpair (U : Finset ℕ) (hU : U ∈ P.powerset) (V : Finset ℕ) (hV : V ∈ P.powerset) :
      ‖∑ s ∈ S, ((u ^ s.primeFactors.card / (s : ℝ) : ℝ) : ℂ) *
        (primeDivisorQuadratic P hP D W a θ Φ R v U s *
          conj (primeDivisorQuadratic P hP D W a θ Φ R v V s))‖ ≤ B * Real.exp (-10 * K) := by
    have hUP := Finset.mem_powerset.mp hU
    have hVP := Finset.mem_powerset.mp hV
    have hUV : U ∪ V ⊆ P := Finset.union_subset hUP hVP
    have hbound := hT U V (fun p hp => hP p (hUP hp)) (fun p hp => hP p (hVP hp))
      N S u hN
      ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (primeSet_prod_le_of_subset P (U ∪ V) hP hUV) 2)).trans hsize)
      hcut hS hrange (fun s hs => (hcop s hs).of_dvd_left (primeSet_prod_dvd_of_subset P (U ∪ V) hUV))
      hu huU hhigh D (W U) (W V) (a U) (a V) Φ Φ (θ U) (θ V) R v H hR hv hH
      (hW U hUP) (hW V hVP)
    have heq : (∑ s ∈ S, ((u ^ s.primeFactors.card / (s : ℝ) : ℝ) : ℂ) *
        (primeDivisorQuadratic P hP D W a θ Φ R v U s *
          conj (primeDivisorQuadratic P hP D W a θ Φ R v V s))) =
        ∑ s ∈ S, (u ^ s.primeFactors.card : ℂ) *
          (primeSetQuadraticSum U (fun p hp => hP p (hUP hp)) D (W U) (a U) (θ U) Φ R v s *
          conj (primeSetQuadraticSum V (fun p hp => hP p (hVP hp)) D (W V) (a V) (θ V) Φ R v s) / (s : ℂ)) := by
      apply Finset.sum_congr rfl
      intro s hs
      simp only [primeDivisorQuadratic, dite_eq_left hUP, dite_eq_left hVP,
        Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
      ring
    rw [heq]
    simpa only [B, K, pow_two] using hbound
  have he := uniform_divisor_combination_energy_bound S P
    (fun s => u ^ s.primeFactors.card / (s : ℝ)) c (primeDivisorQuadratic P hP D W a θ Φ R v)
    (1 / 16) (B * Real.exp (-10 * K)) (by norm_num) (by positivity) hc hpair
  have hpow : (1 + (1 / 16 : ℝ)) ^ (2 * P.card) ≤ Real.exp K := by
    calc
      _ ≤ (Real.exp (1 / 16 : ℝ)) ^ (2 * P.card) :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 16 : ℝ)]) _
      _ = Real.exp ((P.card : ℝ) / 8) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have hK : 0 ≤ K := by dsimp [K]; positivity
        dsimp [K] at hK ⊢
        linarith)
  calc
    _ ≤ _ := he
    _ ≤ (B * Real.exp (-10 * K)) * Real.exp K := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = B * Real.exp (-9 * K) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/DyadicDivisorEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap

theorem sum_Ioc_dyadic (N : ℕ) (f : ℕ → ℝ) :
    (∑ s ∈ Finset.Ioc N (2 * N), f s) = ∑ n ∈ Finset.range N, f (n + (N + 1)) := by
  rw [← Finset.Ico_succ_succ_eq_Ioc, Finset.sum_Ico_eq_sum_range]
  change (∑ k ∈ Finset.range ((2 * N + 1) - (N + 1)), f ((N + 1) + k)) = _
  have he : (2 * N + 1) - (N + 1) = N := by omega
  rw [he]
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
  omega

theorem eventual_dyadic_divisor_energy (C₀ : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
      (N : ℕ) (S : Finset ℕ) (u : ℝ),
      (∀ p ∈ P, 10000 ≤ p) → 0 < N → 2 * P.toList.prod ^ 2 ≤ N →
      (2 * N : ℝ) ≤ Real.exp (C₀ * T) → (P.card : ℝ) ≤ T ^ (9999999 / 10000000 : ℝ) →
      (∀ s ∈ S, Squarefree s) → (∀ s ∈ S, s ∈ Finset.Ioc N (2 * N)) →
      (∀ s ∈ S, P.toList.prod.Coprime s) → 2 ≤ u → u ≤ 4 * T ^ (1 / 1000000 : ℝ) →
      ∀ (D : ∀ p : ℕ, Finset (ZMod p)) (W : Finset ℕ → Finset ℕ)
        (a : ∀ U : Finset ℕ, ZMod U.toList.prod) (θ : Finset ℕ → ℝ)
        (Φ : 𝓢(ℝ, ℂ)) (R v H : ℝ) (c : Finset ℕ → ℂ),
      0 < R → 0 < v → 0 ≤ H →
      (∀ U ⊆ P, ∀ w ∈ W U, 0 < w ∧ (w : ℝ) ^ 2 ≤ H * R * U.toList.prod / ((N : ℝ) * v)) →
      (∀ U ∈ P.powerset, ‖c U‖ ≤ (1 / 16 : ℝ) ^ U.card) →
      (∑ s ∈ S, (u ^ s.primeFactors.card / (s : ℝ)) *
        ‖∑ U ∈ P.powerset, c U * primeDivisorQuadratic P hP D W a θ Φ R v U s‖ ^ 2) ≤
        (H * (4 * correlationWeightBudget Φ Φ H H)) * Real.exp (3 * T ^ (9999999 / 10000000 : ℝ) / 250) +
        (H * (SchwartzMap.seminorm ℝ 0 0 Φ) ^ 2) * Real.exp (-9 * T ^ (9999999 / 10000000 : ℝ)) := by
  classical
  filter_upwards [eventual_high_weight_divisor_energy C₀] with T hT
  intro P hP N S u hlarge hN hsize hcut hcard hS hrange hcop hu huU D W a θ Φ R v H c hR hv hH hW hc
  let K := T ^ (9999999 / 10000000 : ℝ)
  let G := fun s => ∑ U ∈ P.powerset, c U * primeDivisorQuadratic P hP D W a θ Φ R v U s
  let E := fun s : ℕ => (u ^ s.primeFactors.card / (s : ℝ)) * ‖G s‖ ^ 2
  let low := fun s : ℕ => u ^ s.primeFactors.card ≤ Real.exp (K / 200)
  let B := H * (4 * correlationWeightBudget Φ Φ H H)
  have hB : 0 ≤ B := by dsimp [B, correlationWeightBudget]; positivity
  have hlo : (∑ s ∈ S.filter low, E s) ≤ B * Real.exp (3 * K / 250) := by
    have hbase := primeDivisor_quadratic_energy P hP D W a θ Φ R v H (1 / 16) (N + 1) N c
      hR hv hH (by norm_num) (by omega) hN (by omega) hW hc
    have hfull : (∑ s ∈ Finset.Ioc N (2 * N), (1 / (s : ℝ)) * ‖G s‖ ^ 2) ≤
        B * ∏ p ∈ P, (1 + (1 / 16 : ℝ) ^ 2 + 2 * (1 / 16 : ℝ) * (Real.sqrt (p : ℝ))⁻¹) := by
      rw [sum_Ioc_dyadic]
      exact hbase
    calc
      _ ≤ ∑ s ∈ S.filter low, Real.exp (K / 200) * ((1 / (s : ℝ)) * ‖G s‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro s hs
        have hh := mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hs).2
          (show 0 ≤ (1 / (s : ℝ)) * ‖G s‖ ^ 2 by positivity)
        convert hh using 1
        dsimp [E]
        ring
      _ ≤ Real.exp (K / 200) * ∑ s ∈ Finset.Ioc N (2 * N), (1 / (s : ℝ)) * ‖G s‖ ^ 2 := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        apply Finset.sum_le_sum_of_subset_of_nonneg
          (fun s hs => hrange s (Finset.mem_filter.mp hs).1) (fun _ _ _ => by positivity)
      _ ≤ Real.exp (K / 200) * (B * ∏ p ∈ P,
          (1 + (1 / 16 : ℝ) ^ 2 + 2 * (1 / 16 : ℝ) * (Real.sqrt (p : ℝ))⁻¹)) :=
        mul_le_mul_of_nonneg_left hfull (Real.exp_nonneg _)
      _ = B * (Real.exp (K / 200) * ∏ p ∈ P,
          (1 + (1 / 16 : ℝ) ^ 2 + 2 * (1 / 16 : ℝ) * (Real.sqrt (p : ℝ))⁻¹)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (low_weight_euler_bound_scale P hlarge K hcard) hB
  have hhi : (∑ s ∈ S.filter (fun s => ¬low s), E s) ≤
      (H * (SchwartzMap.seminorm ℝ 0 0 Φ) ^ 2) * Real.exp (-9 * K) := by
    exact hT P hP N (S.filter (fun s => ¬low s)) u hN hsize hcut hcard
      (fun s hs => hS s (Finset.mem_filter.mp hs).1)
      (fun s hs => hrange s (Finset.mem_filter.mp hs).1)
      (fun s hs => hcop s (Finset.mem_filter.mp hs).1) hu huU
      (fun s hs => lt_of_not_ge (Finset.mem_filter.mp hs).2) D W a θ Φ R v H c hR hv hH hW hc
  change (∑ s ∈ S, E s) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not S low E]
  exact add_le_add hlo hhi

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/PositiveDivisorEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap

noncomputable def primeDivisorPositive (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (a : ∀ U : Finset ℕ, ZMod U.toList.prod)
    (θ : Finset ℕ → ℝ) (Φ : 𝓢(ℝ, ℂ)) (R v : ℝ) (U : Finset ℕ) (s : ℕ) : ℂ := by
  classical
  exact if hU : U ⊆ P then
    let : NeZero U.toList.prod := ⟨(prime_list_prod_pos _
      (primeSet_list_prime U (fun p hp => hP p (hU hp)))).ne'⟩
    positiveQuadraticSum (densityFourier (densityCRTList U.toList
      (primeSet_list_prime U (fun p hp => hP p (hU hp)))
      (primeSet_list_coprime U (fun p hp => hP p (hU hp))) D).value)
      (a U) (θ U) Φ R v s
  else 0

theorem primeDivisorPositive_eq_cutoff (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (a : ∀ U : Finset ℕ, ZMod U.toList.prod)
    (θ : Finset ℕ → ℝ) (Φ : 𝓢(ℝ, ℂ)) (R v H : ℝ) (N s : ℕ)
    (hR : 0 < R) (hv : 0 < v) (hN : 0 < N) (hs : N ≤ s)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) (U : Finset ℕ) :
    primeDivisorPositive P hP D a θ Φ R v U s =
      primeDivisorQuadratic P hP D (fun U => quadraticCompactCutoff U.toList.prod R v H N)
        a θ Φ R v U s := by
  classical
  by_cases hU : U ⊆ P
  · let : NeZero U.toList.prod := ⟨(prime_list_prod_pos _
      (primeSet_list_prime U (fun p hp => hP p (hU hp)))).ne'⟩
    simp only [primeDivisorPositive, primeDivisorQuadratic, dite_eq_left hU, primeSetQuadraticSum]
    exact positiveQuadraticSum_eq_cutoff _ _ _ _ _ _ _ _ _ hR hv hN hs hΦ
  · simp only [primeDivisorPositive, primeDivisorQuadratic, dite_eq_right hU]

theorem eventual_dyadic_positive_energy (C₀ : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
      (N : ℕ) (S : Finset ℕ) (u : ℝ),
      (∀ p ∈ P, 10000 ≤ p) → 0 < N → 2 * P.toList.prod ^ 2 ≤ N →
      (2 * N : ℝ) ≤ Real.exp (C₀ * T) → (P.card : ℝ) ≤ T ^ (9999999 / 10000000 : ℝ) →
      (∀ s ∈ S, Squarefree s) → (∀ s ∈ S, s ∈ Finset.Ioc N (2 * N)) →
      (∀ s ∈ S, P.toList.prod.Coprime s) → 2 ≤ u → u ≤ 4 * T ^ (1 / 1000000 : ℝ) →
      ∀ (D : ∀ p : ℕ, Finset (ZMod p))
        (a : ∀ U : Finset ℕ, ZMod U.toList.prod) (θ : Finset ℕ → ℝ)
        (Φ : 𝓢(ℝ, ℂ)) (R v H : ℝ) (c : Finset ℕ → ℂ),
      0 < R → 0 < v → 0 ≤ H → (∀ x : ℝ, H < x → Φ x = 0) →
      (∀ U ∈ P.powerset, ‖c U‖ ≤ (1 / 16 : ℝ) ^ U.card) →
      (∑ s ∈ S, (u ^ s.primeFactors.card / (s : ℝ)) *
        ‖∑ U ∈ P.powerset, c U * primeDivisorPositive P hP D a θ Φ R v U s‖ ^ 2) ≤
        (H * (4 * correlationWeightBudget Φ Φ H H)) * Real.exp (3 * T ^ (9999999 / 10000000 : ℝ) / 250) +
        (H * (SchwartzMap.seminorm ℝ 0 0 Φ) ^ 2) * Real.exp (-9 * T ^ (9999999 / 10000000 : ℝ)) := by
  filter_upwards [eventual_dyadic_divisor_energy C₀] with T hT
  intro P hP N S u hlarge hN hsize hcut hcard hS hrange hcop hu huU D a θ Φ R v H c
    hR hv hH hΦ hc
  have he (s : ℕ) (hs : s ∈ S) (U : Finset ℕ) :
      primeDivisorPositive P hP D a θ Φ R v U s =
      primeDivisorQuadratic P hP D (fun U => quadraticCompactCutoff U.toList.prod R v H N)
        a θ Φ R v U s :=
    primeDivisorPositive_eq_cutoff P hP D a θ Φ R v H N s hR hv hN
      (Finset.mem_Ioc.mp (hrange s hs)).1.le hΦ U
  have heSum : (∑ s ∈ S, (u ^ s.primeFactors.card / (s : ℝ)) *
      ‖∑ U ∈ P.powerset, c U * primeDivisorPositive P hP D a θ Φ R v U s‖ ^ 2) =
      ∑ s ∈ S, (u ^ s.primeFactors.card / (s : ℝ)) *
      ‖∑ U ∈ P.powerset, c U * primeDivisorQuadratic P hP D
        (fun U => quadraticCompactCutoff U.toList.prod R v H N) a θ Φ R v U s‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro s hs
    simp only [he s hs]
  rw [heSum]
  apply hT P hP N S u hlarge hN hsize hcut hcard hS hrange hcop hu huU D
    (fun U => quadraticCompactCutoff U.toList.prod R v H N) a θ Φ R v H c hR hv hH _ hc
  intro U _
  exact quadraticCompactCutoff_spec U.toList.prod R v H N hR.le hv.le hH

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/SmallDivisorEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap

theorem sum_powerset_power_card (P : Finset ℕ) (x : ℝ) :
    (∑ U ∈ P.powerset, x ^ U.card) = (1 + x) ^ P.card := by
  simpa only [Finset.prod_const] using (Finset.prod_one_add (f := fun _ : ℕ => x) P).symm

theorem small_divisor_combination_bound (P : Finset ℕ) (c G : Finset ℕ → ℂ)
    (B : ℝ) (_hB : 0 ≤ B)
    (hc : ∀ U ∈ P.powerset, ‖c U‖ ≤ (1 / 16 : ℝ) ^ U.card)
    (hG : ∀ U ∈ P.powerset, ‖G U‖ ≤ B * (Real.sqrt 2) ^ U.card) :
    ‖∑ U ∈ P.powerset, c U * G U‖ ≤ B * (1 + Real.sqrt 2 / 16) ^ P.card := by
  calc
    _ ≤ ∑ U ∈ P.powerset, ‖c U * G U‖ := norm_sum_le _ _
    _ ≤ ∑ U ∈ P.powerset, B * (Real.sqrt 2 / 16) ^ U.card := by
      apply Finset.sum_le_sum
      intro U hU
      rw [norm_mul]
      have hh := mul_le_mul (hc U hU) (hG U hU) (norm_nonneg _) (by positivity)
      convert hh using 1
      simp only [div_pow, one_pow]
      ring
    _ = B * (1 + Real.sqrt 2 / 16) ^ P.card := by
      rw [← Finset.mul_sum, sum_powerset_power_card]

theorem sqrt_weighted_energy_le_uniform {ι : Type*} (S : Finset ι) (μ : ι → ℝ)
    (f : ι → ℂ) (B : ℝ) (hB : 0 ≤ B) (hμ : ∀ s ∈ S, 0 ≤ μ s)
    (hf : ∀ s ∈ S, ‖f s‖ ≤ B) :
    Real.sqrt (∑ s ∈ S, μ s * ‖f s‖ ^ 2) ≤ B * Real.sqrt (∑ s ∈ S, μ s) := by
  have hh : (∑ s ∈ S, μ s * ‖f s‖ ^ 2) ≤ B ^ 2 * ∑ s ∈ S, μ s := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s hs
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hf s hs) 2) (hμ s hs)).trans_eq (by ring)
  apply (Real.sqrt_le_sqrt hh).trans_eq
  rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB]

theorem primeDivisorPositive_small_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (a : ∀ U : Finset ℕ, ZMod U.toList.prod)
    (θ : Finset ℕ → ℝ) (Φ : 𝓢(ℝ, ℂ)) (R v H : ℝ) (s : ℕ)
    (hR : 0 < R) (hv : 0 < v) (hH : 0 ≤ H) (hs : 0 < s)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0)
    (hscale : ∀ U ⊆ P, (U.toList.prod : ℝ) ≤ Real.sqrt (R * U.toList.prod / ((s : ℝ) * v)))
    (U : Finset ℕ) (hU : U ⊆ P) :
    ‖primeDivisorPositive P hP D a θ Φ R v U s‖ ≤
      (SchwartzMap.seminorm ℝ 0 0 Φ * (Real.sqrt H + 1) * Real.sqrt 2) * (Real.sqrt 2) ^ U.card := by
  let : NeZero U.toList.prod := ⟨(prime_list_prod_pos _
    (primeSet_list_prime U (fun p hp => hP p (hU hp)))).ne'⟩
  simp only [primeDivisorPositive, dite_eq_left hU]
  exact primeSet_positive_small_bound U (fun p hp => hP p (hU hp)) D (a U) (θ U) Φ R v H s
    hR hv hH hs hΦ (hscale U hU)

theorem eventual_small_kernel_positive_norm (C₀ H ε : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hH : 0 ≤ H) (hε : 0 < ε) (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
      (M : ℕ) (S : Finset ℕ) (u : ℝ),
      (M : ℝ) ≤ Real.exp (C₀ * T) → (P.card : ℝ) ≤ T ^ (9999999 / 10000000 : ℝ) →
      (∀ s ∈ S, Squarefree s ∧ s ≤ M) → 0 ≤ u → u ≤ 4 * T ^ (1 / 1000000 : ℝ) →
      ∀ (D : ∀ p : ℕ, Finset (ZMod p))
        (a : ∀ U : Finset ℕ, ZMod U.toList.prod) (θ : Finset ℕ → ℝ)
        (R v : ℝ) (c : Finset ℕ → ℂ),
      0 < R → 0 < v → (∀ U ∈ P.powerset, ‖c U‖ ≤ (1 / 16 : ℝ) ^ U.card) →
      (∀ s ∈ S, ∀ U ⊆ P, (U.toList.prod : ℝ) ≤ Real.sqrt (R * U.toList.prod / ((s : ℝ) * v))) →
      Real.sqrt (∑ s ∈ S, (u ^ s.primeFactors.card / (s : ℝ)) *
        ‖∑ U ∈ P.powerset, c U * primeDivisorPositive P hP D a θ Φ R v U s‖ ^ 2) ≤
        Real.exp ((1 / 10 + ε) * T ^ (9999999 / 10000000 : ℝ)) := by
  let B := SchwartzMap.seminorm ℝ 0 0 Φ * (Real.sqrt H + 1) * Real.sqrt 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hk := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9999999 / 10000000)).eventually_ge_atTop (2 * B / ε)
  filter_upwards [squarefree_coefficient_budget C₀ ε hε, hk, eventually_ge_atTop (1 : ℝ)] with T hbudget hlarge hT
  intro P hP M S u hM hcard hS hu huU D a θ R v c hR hv hc hscale
  let K := T ^ (9999999 / 10000000 : ℝ)
  have hconst : B ≤ Real.exp (ε / 2 * K) := by
    have hh := (div_le_iff₀ hε).mp hlarge
    have he := Real.add_one_le_exp (ε / 2 * K)
    nlinarith
  have hpoly : (1 + Real.sqrt 2 / 16) ^ P.card ≤ Real.exp (K / 10) :=
    (small_kernel_divisor_product_bound P.card).trans (Real.exp_le_exp.mpr (by linarith))
  have hpoint (s : ℕ) (hs : s ∈ S) :
      ‖∑ U ∈ P.powerset, c U * primeDivisorPositive P hP D a θ Φ R v U s‖ ≤ B * Real.exp (K / 10) := by
    apply (small_divisor_combination_bound P c _ B hB hc _).trans
      (mul_le_mul_of_nonneg_left hpoly hB)
    intro U hU
    exact primeDivisorPositive_small_bound P hP D a θ Φ R v H s hR hv hH
      (Nat.pos_of_ne_zero (hS s hs).1.ne_zero) hΦ (hscale s hs) U (Finset.mem_powerset.mp hU)
  have hsum := hbudget M S u hM hS hu huU
  have hsqrt : Real.sqrt (∑ s ∈ S, u ^ s.primeFactors.card / (s : ℝ)) ≤ Real.exp (ε / 2 * K) := by
    apply (Real.sqrt_le_sqrt hsum).trans_eq
    rw [← Real.exp_half]
    congr 1
    ring
  apply (sqrt_weighted_energy_le_uniform S (fun s => u ^ s.primeFactors.card / (s : ℝ)) _
    (B * Real.exp (K / 10)) (by positivity) (fun _ _ => by positivity) hpoint).trans
  calc
    _ ≤ (Real.exp (ε / 2 * K) * Real.exp (K / 10)) * Real.exp (ε / 2 * K) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hconst (Real.exp_nonneg _)) hsqrt
        (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/OffWitnessEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators


theorem eventual_off_witness_norm (C₀ ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ (P : Finset ℕ) (M : ℕ) (S : Finset ℕ) (u : ℝ),
      (M : ℝ) ≤ Real.exp (C₀ * T) → (P.card : ℝ) ≤ T ^ (9999999 / 10000000 : ℝ) →
      (∀ s ∈ S, Squarefree s ∧ s ≤ M) → 0 ≤ u → u ≤ 4 * T ^ (1 / 1000000 : ℝ) →
      ∀ (c : Finset ℕ → ℂ) (G : Finset ℕ → ℕ → ℂ),
      (∀ U ∈ P.powerset, ‖c U‖ ≤ (1 / 16 : ℝ) ^ U.card) →
      (∀ s ∈ S, ∀ U ∈ P.powerset,
        ‖G U s‖ ≤ Real.exp (-9 * T ^ (9999999 / 10000000 : ℝ) / 10) * (Real.sqrt 2) ^ U.card) →
      Real.sqrt (∑ s ∈ S, (u ^ s.primeFactors.card / (s : ℝ)) *
        ‖∑ U ∈ P.powerset, c U * G U s‖ ^ 2) ≤
        Real.exp ((-4 / 5 + ε) * T ^ (9999999 / 10000000 : ℝ)) := by
  filter_upwards [squarefree_coefficient_budget C₀ (2 * ε) (by positivity)] with T hb
  intro P M S u hM hcard hS hu huU c G hc hG
  let K := T ^ (9999999 / 10000000 : ℝ)
  have hpoly : (1 + Real.sqrt 2 / 16) ^ P.card ≤ Real.exp (K / 10) :=
    (small_kernel_divisor_product_bound P.card).trans (Real.exp_le_exp.mpr (by linarith))
  have hpoint (s : ℕ) (hs : s ∈ S) :
      ‖∑ U ∈ P.powerset, c U * G U s‖ ≤ Real.exp (-4 * K / 5) := by
    apply (small_divisor_combination_bound P c (fun U => G U s)
      (Real.exp (-9 * K / 10)) (Real.exp_nonneg _) hc (hG s hs)).trans
    apply (mul_le_mul_of_nonneg_left hpoly (Real.exp_nonneg _)).trans_eq
    rw [← Real.exp_add]
    congr 1
    ring
  have hsqrt : Real.sqrt (∑ s ∈ S, u ^ s.primeFactors.card / (s : ℝ)) ≤ Real.exp (ε * K) := by
    apply (Real.sqrt_le_sqrt (hb M S u hM hS hu huU)).trans_eq
    rw [← Real.exp_half]
    congr 1
    ring
  apply (sqrt_weighted_energy_le_uniform S (fun s => u ^ s.primeFactors.card / (s : ℝ)) _
    (Real.exp (-4 * K / 5)) (Real.exp_nonneg _) (fun _ _ => by positivity) hpoint).trans
  apply (mul_le_mul_of_nonneg_left hsqrt (Real.exp_nonneg _)).trans_eq
  rw [← Real.exp_add]
  congr 1
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/UniformDivisorBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem divisors_subexponential_uniform (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ M : ℝ, ∀ m : ℝ, M ≤ m → ∀ n : ℕ, n ≠ 0 → (n : ℝ) ≤ Real.exp (C * m) →
      (n.divisors.card : ℝ) ≤ Real.exp (ε * m) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (C / ε)
  have hgap : 0 < ε * k - C := by
    have h := (div_lt_iff₀ hε).mp hk
    nlinarith
  have hk0 : k ≠ 0 := by
    intro hz
    simp only [hz, Nat.cast_zero, mul_zero] at hgap
    linarith
  obtain ⟨D, hD, hbound⟩ := exists_divisors_power_bound k
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D from hD)
  refine ⟨Real.log D / (ε * k - C), fun m hm n hn hnupper => ?_⟩
  have hlog : Real.log D + C * m ≤ ε * k * m := by
    have h := (div_le_iff₀ hgap).mp hm
    nlinarith
  have hpower : (n.divisors.card : ℝ) ^ k ≤ Real.exp (ε * m) ^ k := by
    calc
      _ ≤ (D : ℝ) * n := by exact_mod_cast hbound n hn
      _ ≤ (D : ℝ) * Real.exp (C * m) := mul_le_mul_of_nonneg_left hnupper hDpos.le
      _ = Real.exp (Real.log D + C * m) := by rw [Real.exp_add, Real.exp_log hDpos]
      _ ≤ Real.exp (ε * k * m) := Real.exp_le_exp.mpr hlog
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.exp_pos _).le hk0).mp hpower

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/SmallKernelScales.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap

theorem small_kernel_scale_bound (L q s : ℕ) (R v : ℝ)
    (hs : 0 < s) (hv : 0 < v) (hqL : q ≤ L) (hsL : s ≤ L ^ 4)
    (hvL : v ≤ L) (hR : (L : ℝ) ^ 6 ≤ R) :
    (q : ℝ) ≤ Real.sqrt (R * q / ((s : ℝ) * v)) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hqR : (q : ℝ) ≤ L := Nat.cast_le.mpr hqL
  have hsR' : (s : ℝ) ≤ (L : ℝ) ^ 4 := by exact_mod_cast hsL
  have hprod : (q : ℝ) * s * v ≤ (L : ℝ) ^ 6 := by
    calc
      _ ≤ ((L : ℝ) * L ^ 4) * L := by gcongr
      _ = _ := by ring
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ (mul_pos hsR hv)).mpr
  have hh := mul_le_mul_of_nonneg_left (hprod.trans hR) (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  nlinarith only [hh]


theorem eventual_small_kernel_norm_from_ranges (C₀ H ε : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hH : 0 ≤ H) (hε : 0 < ε) (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
      (M : ℕ) (S : Finset ℕ) (u : ℝ),
      (M : ℝ) ≤ Real.exp (C₀ * T) → (P.card : ℝ) ≤ T ^ (9999999 / 10000000 : ℝ) →
      (∀ s ∈ S, Squarefree s ∧ s ≤ M ∧ s ≤ P.toList.prod ^ 4) →
      0 ≤ u → u ≤ 4 * T ^ (1 / 1000000 : ℝ) →
      ∀ (D : ∀ p : ℕ, Finset (ZMod p))
        (a : ∀ U : Finset ℕ, ZMod U.toList.prod) (θ : Finset ℕ → ℝ)
        (R v : ℝ) (c : Finset ℕ → ℂ),
      (P.toList.prod : ℝ) ^ 6 ≤ R → 0 < v → v ≤ P.toList.prod →
      (∀ U ∈ P.powerset, ‖c U‖ ≤ (1 / 16 : ℝ) ^ U.card) →
      Real.sqrt (∑ s ∈ S, (u ^ s.primeFactors.card / (s : ℝ)) *
        ‖∑ U ∈ P.powerset, c U * primeDivisorPositive P hP D a θ Φ R v U s‖ ^ 2) ≤
        Real.exp ((1 / 10 + ε) * T ^ (9999999 / 10000000 : ℝ)) := by
  filter_upwards [eventual_small_kernel_positive_norm C₀ H ε Φ hH hε hΦ] with T hT
  intro P hP M S u hM hcard hS hu huU D a θ R v c hR hv hvL hc
  have hL : (0 : ℝ) < P.toList.prod := by exact_mod_cast prime_list_prod_pos _ (primeSet_list_prime P hP)
  have hR0 : 0 < R := lt_of_lt_of_le (pow_pos hL 6) hR
  apply hT P hP M S u hM hcard (fun s hs => ⟨(hS s hs).1, (hS s hs).2.1⟩) hu huU
    D a θ R v c hR0 hv hc
  intro s hs U hU
  exact small_kernel_scale_bound P.toList.prod U.toList.prod s R v
    (Nat.pos_of_ne_zero (hS s hs).1.ne_zero) hv (primeSet_prod_le_of_subset P U hP hU)
    (hS s hs).2.2 hvL hR

end Ostmann

end OAI

end
