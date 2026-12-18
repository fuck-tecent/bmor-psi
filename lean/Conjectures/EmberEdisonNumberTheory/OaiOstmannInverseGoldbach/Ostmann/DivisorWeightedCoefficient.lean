import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeSubsetProducts
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HalfKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FallingFactorialError
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CosecantRowSum

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/HalfKernelRankin.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem high_weight_squarefree_reciprocal (S P : Finset ℕ)
    (hS : ∀ s ∈ S, Squarefree s) (hP : ∀ s ∈ S, s.primeFactors ⊆ P)
    (u t : ℝ) (hu : 0 ≤ u) (ht : 1 ≤ t) (b : ℕ)
    (hb : ∀ s ∈ S, b ≤ s.primeFactors.card) :
    (∑ s ∈ S, u ^ s.primeFactors.card / (s : ℝ)) ≤
      (t ^ b)⁻¹ * Real.exp (u * t * ∑ p ∈ P, (p : ℝ)⁻¹) := by
  have htb : 0 < t ^ b := pow_pos (lt_of_lt_of_le zero_lt_one ht) _
  calc
    _ ≤ (t ^ b)⁻¹ * ∑ s ∈ S, (u * t) ^ s.primeFactors.card / (s : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro s hs
      rw [inv_mul_eq_div]
      apply (le_div_iff₀ htb).mpr
      have hp := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (hb s hs))
        (show 0 ≤ u ^ s.primeFactors.card / (s : ℝ) by positivity)
      calc
        _ = t ^ b * (u ^ s.primeFactors.card / (s : ℝ)) := by ring
        _ ≤ t ^ s.primeFactors.card * (u ^ s.primeFactors.card / (s : ℝ)) := hp
        _ = _ := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (squarefree_weighted_reciprocal_le_exp S P hS hP (u * t) (by positivity)) (by positivity)


theorem high_weight_half_kernel_card (s r : ℕ)
    (hcard : r.primeFactors.card = s.primeFactors.card / 2)
    (u K τ : ℝ) (hu : 1 < u) (hhigh : Real.exp (τ * K) < u ^ s.primeFactors.card) :
    τ * K / (2 * Real.log u) - 1 ≤ r.primeFactors.card := by
  have hlog : 0 < Real.log u := Real.log_pos hu
  have hh := Real.log_lt_log (Real.exp_pos _) hhigh
  rw [Real.log_exp, Real.log_pow] at hh
  have hc : s.primeFactors.card ≤ 2 * r.primeFactors.card + 1 := by omega
  have hcR : (s.primeFactors.card : ℝ) ≤ 2 * r.primeFactors.card + 1 := by exact_mod_cast hc
  have hm := mul_le_mul_of_nonneg_right hcR hlog.le
  apply (sub_le_iff_le_add).mpr
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.log u)).mpr
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/RankinExponentialBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann


theorem rankin_exponential_bound (T u K E : ℝ) (b : ℕ)
    (hT : 1 < T) (hu : 1 < u) (hK : 0 ≤ K)
    (hlog : Real.log u ≤ Real.log T / 100000)
    (hb : K / (400 * Real.log u) - 1 ≤ b)
    (hE : Real.log u + Real.log T / 4 + E ≤ K) :
    u * ((T ^ (1 / 4 : ℝ)) ^ b)⁻¹ * Real.exp E ≤ Real.exp (-20 * K) := by
  have hT0 : 0 < T := lt_trans zero_lt_one hT
  have hu0 : 0 < u := lt_trans zero_lt_one hu
  have hlu : 0 < Real.log u := Real.log_pos hu
  have hlt : 0 < Real.log T := Real.log_pos hT
  have hb' : K ≤ ((b : ℝ) + 1) * (400 * Real.log u) := by
    apply (div_le_iff₀ (by positivity : 0 < 400 * Real.log u)).mp
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (b : ℝ) + 1 by positivity)
  have hexp : Real.log u - (b : ℝ) * (Real.log T / 4) + E ≤ -20 * K := by
    nlinarith
  have hp : (T ^ (1 / 4 : ℝ)) ^ b = Real.exp ((b : ℝ) * (Real.log T / 4)) := by
    rw [Real.rpow_def_of_pos hT0, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [hp, ← Real.exp_neg]
  calc
    _ = Real.exp (Real.log u - (b : ℝ) * (Real.log T / 4) + E) := by
      rw [Real.exp_add, Real.exp_sub, Real.exp_log hu0, div_eq_mul_inv, Real.exp_neg]
      ring
    _ ≤ _ := Real.exp_le_exp.mpr hexp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/RankinParameterBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter Asymptotics

theorem rankin_parameter_budget (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, 2 ≤ u → u ≤ 4 * T ^ (1 / 1000000 : ℝ) →
      Real.log u ≤ Real.log T / 100000 ∧
      Real.log u + Real.log T / 4 + C * u ^ 2 * T ^ (1 / 4 : ℝ) * (1 + Real.log T) ≤
        T ^ (9999999 / 10000000 : ℝ) := by
  let μ : ℝ := 1 / 1000000
  let a : ℝ := 1 / 4 + 2 * μ
  let κ : ℝ := 9999999 / 10000000
  let D : ℝ := 1 + 16 * C
  have hD : 0 < D := by dsimp [D]; positivity
  have hδ : 0 < κ - a := by norm_num [κ, a, μ]
  have hlog := (isLittleO_log_rpow_atTop hδ).bound (show 0 < 1 / (2 * D) by positivity)
  have hpow := (tendsto_rpow_atTop hδ).eventually_ge_atTop (2 * D)
  have hloglarge := Real.tendsto_log_atTop.eventually_ge_atTop (1000000 : ℝ)
  filter_upwards [hlog, hpow, hloglarge, eventually_ge_atTop (1 : ℝ)] with T hl hp hlbig hT u hu huU
  have hT0 : 0 < T := by linarith
  have hu0 : 0 < u := by linarith
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT
  have hulog : Real.log u ≤ 3 + μ * Real.log T := by
    calc
      _ ≤ Real.log (4 * T ^ μ) := Real.log_le_log hu0 huU
      _ = Real.log 4 + μ * Real.log T := by
        rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hT0 μ).ne', Real.log_rpow hT0]
      _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hlu : Real.log u ≤ Real.log T / 100000 := by
    dsimp [μ] at hulog
    linarith
  refine ⟨hlu, ?_⟩
  have hTa : 1 ≤ T ^ a := Real.one_le_rpow hT (by dsimp [a, μ]; positivity)
  have hsquare : u ^ 2 * T ^ (1 / 4 : ℝ) ≤ 16 * T ^ a := by
    calc
      _ ≤ (4 * T ^ μ) ^ 2 * T ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu0.le huU 2) (by positivity)
      _ = 16 * (T ^ μ * T ^ μ * T ^ (1 / 4 : ℝ)) := by ring
      _ = 16 * T ^ a := by
        rw [← Real.rpow_add hT0, ← Real.rpow_add hT0]
        congr 2
        dsimp [a]
        ring
  have hupper : Real.log u + Real.log T / 4 + C * u ^ 2 * T ^ (1 / 4 : ℝ) * (1 + Real.log T) ≤
      D * T ^ a * (1 + Real.log T) := by
    have hlogu : Real.log u + Real.log T / 4 ≤ 1 + Real.log T := by
      dsimp [μ] at hulog
      nlinarith
    have hlin : 1 + Real.log T ≤ T ^ a * (1 + Real.log T) := by
      exact le_mul_of_one_le_left (by positivity) hTa
    have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsquare hC)
      (show 0 ≤ 1 + Real.log T by positivity)
    calc
      _ ≤ (1 + Real.log T) + C * (16 * T ^ a) * (1 + Real.log T) := by
        convert add_le_add hlogu he using 1
        ring
      _ ≤ T ^ a * (1 + Real.log T) + C * (16 * T ^ a) * (1 + Real.log T) :=
        (add_le_add_left) hlin _
      _ = D * T ^ a * (1 + Real.log T) := by dsimp [D]; ring
  have hl' : Real.log T ≤ 1 / (2 * D) * T ^ (κ - a) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hlogT,
      abs_of_nonneg (Real.rpow_nonneg hT0.le _)] using hl
  have hc' : (1 : ℝ) ≤ 1 / (2 * D) * T ^ (κ - a) := by
    rw [one_div_mul_eq_div]
    exact (one_le_div (by positivity : 0 < 2 * D)).mpr hp
  apply hupper.trans
  calc
    _ ≤ D * T ^ a * (1 / D * T ^ (κ - a)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have he : 1 / D * T ^ (κ - a) =
          1 / (2 * D) * T ^ (κ - a) + 1 / (2 * D) * T ^ (κ - a) := by
        field_simp
        ring
      have hh : 1 + Real.log T ≤ 1 / D * T ^ (κ - a) := by linarith
      exact hh
    _ = T ^ κ := by
      have hprod : T ^ a * T ^ (κ - a) = T ^ κ := by
        rw [← Real.rpow_add hT0]
        congr 1
        ring
      calc
        _ = T ^ a * T ^ (κ - a) := by field_simp
        _ = _ := hprod

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/HighWeightResidueMass.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators


theorem half_kernel_residue_mass (S : Finset ℕ) (N L a : ℕ)
    (hL : 0 < L) (hsize : 2 * L ^ 2 ≤ N)
    (hS : ∀ s ∈ S, Squarefree s)
    (hrange : ∀ s ∈ S, s ∈ Finset.Ioc N (2 * N))
    (hres : ∀ s ∈ S, Nat.ModEq L s a)
    (hcop : ∀ s ∈ S, L.Coprime s) (u : ℝ) (hu : 1 ≤ u) :
    (∑ s ∈ S, u ^ s.primeFactors.card) ≤
      (2 * u * N / L) * ∑ r ∈ S.image smallHalfKernel, (u ^ 2) ^ r.primeFactors.card / (r : ℝ) := by
  classical
  have hmaps (s : ℕ) (hs : s ∈ S) : smallHalfKernel s ∈ S.image smallHalfKernel :=
    Finset.mem_image_of_mem smallHalfKernel hs
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  obtain ⟨s₀, hs₀, heq₀⟩ := Finset.mem_image.mp hr
  have hspec₀ := smallHalfKernel_spec s₀ (hS s₀ hs₀)
  rw [heq₀] at hspec₀
  have hr0 : 0 < r := Nat.pos_of_ne_zero hspec₀.1.ne_zero
  have hcopr : L.Coprime r := (hcop s₀ hs₀).of_dvd_right hspec₀.2.1
  have hrN : r ^ 2 ≤ 2 * N := hspec₀.2.2.1.trans (Finset.mem_Ioc.mp (hrange s₀ hs₀)).2
  have hLr := half_kernel_modulus_le L N r hsize hrN
  let T := S.filter (fun s => smallHalfKernel s = r)
  have hsub : T ⊆ (Finset.Ioc N (2 * N)).filter (fun s => Nat.ModEq L s a ∧ r ∣ s) := by
    intro s hs
    obtain ⟨hs, heq⟩ := Finset.mem_filter.mp hs
    have hsp := smallHalfKernel_spec s (hS s hs)
    rw [heq] at hsp
    exact Finset.mem_filter.mpr ⟨hrange s hs, hres s hs, hsp.2.1⟩
  have hcard : (T.card : ℝ) ≤ 2 * (N : ℝ) / (L * r) :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (dyadic_divisible_residue_class_count N L r a hL hr0 hcopr hLr)
  have hweight (s : ℕ) (hs : s ∈ T) :
      u ^ s.primeFactors.card ≤ u * (u ^ 2) ^ r.primeFactors.card := by
    obtain ⟨hs, heq⟩ := Finset.mem_filter.mp hs
    have hsp := smallHalfKernel_spec s (hS s hs)
    rw [heq] at hsp
    exact half_kernel_weight s r hsp.2.2.2 u hu
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr0
  change (∑ s ∈ T, u ^ s.primeFactors.card) ≤ _
  calc
    _ ≤ ∑ _s ∈ T, u * (u ^ 2) ^ r.primeFactors.card := Finset.sum_le_sum hweight
    _ = (T.card : ℝ) * (u * (u ^ 2) ^ r.primeFactors.card) := by simp
    _ ≤ (2 * (N : ℝ) / (L * r)) * (u * (u ^ 2) ^ r.primeFactors.card) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by field_simp


theorem high_weight_residue_mass (S P : Finset ℕ) (N L a b : ℕ)
    (hL : 0 < L) (hsize : 2 * L ^ 2 ≤ N)
    (hS : ∀ s ∈ S, Squarefree s)
    (hrange : ∀ s ∈ S, s ∈ Finset.Ioc N (2 * N))
    (hres : ∀ s ∈ S, Nat.ModEq L s a) (hcop : ∀ s ∈ S, L.Coprime s)
    (hP : ∀ s ∈ S, (smallHalfKernel s).primeFactors ⊆ P)
    (hb : ∀ s ∈ S, b ≤ (smallHalfKernel s).primeFactors.card)
    (u t : ℝ) (hu : 1 ≤ u) (ht : 1 ≤ t) :
    (∑ s ∈ S, u ^ s.primeFactors.card) ≤
      (2 * u * N / L) * (t ^ b)⁻¹ *
        Real.exp (u ^ 2 * t * ∑ p ∈ P, (p : ℝ)⁻¹) := by
  have hu0 : 0 ≤ u := zero_le_one.trans hu
  apply (half_kernel_residue_mass S N L a hL hsize hS hrange hres hcop u hu).trans
  have hrank := high_weight_squarefree_reciprocal (S.image smallHalfKernel) P
    (by intro r hr; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr; exact (smallHalfKernel_spec s (hS s hs)).1)
    (by intro r hr; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr; exact hP s hs)
    (u ^ 2) t (sq_nonneg _) ht b
    (by intro r hr; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr; exact hb s hs)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hrank (by positivity : 0 ≤ 2 * u * N / L)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/DivisorWeightedCoefficient.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def divisorWeightedCoefficient (Q : Finset ℕ)
    (ξ : Finset ℕ → ℂ) (F : Finset ℕ → ℕ → ℂ) (s : ℕ) : ℂ :=
  ∑ V ∈ Q.powerset, (ξ V * (Real.sqrt (V.toList.prod : ℝ) : ℂ)⁻¹) * F V s

theorem divisor_weight_norm_sum_le (Q : Finset ℕ) (ξ : Finset ℕ → ℂ)
    (hξ : ∀ V ∈ Q.powerset, ‖ξ V‖ ≤ 1) :
    (∑ V ∈ Q.powerset, ‖ξ V * (Real.sqrt (V.toList.prod : ℝ) : ℂ)⁻¹‖) ≤
      ∑ V ∈ Q.powerset, (Real.sqrt (V.toList.prod : ℝ))⁻¹ := by
  apply Finset.sum_le_sum
  intro V hV
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_left (by positivity) (hξ V hV)

theorem divisorWeightedCoefficient_norm_le (Q : Finset ℕ)
    (ξ : Finset ℕ → ℂ) (F : Finset ℕ → ℕ → ℂ) (s : ℕ) (B : ℝ)
    (hB : 0 ≤ B) (hξ : ∀ V ∈ Q.powerset, ‖ξ V‖ ≤ 1)
    (hF : ∀ V ∈ Q.powerset, ‖F V s‖ ≤ B) :
    ‖divisorWeightedCoefficient Q ξ F s‖ ≤
      B * ∑ V ∈ Q.powerset, (Real.sqrt (V.toList.prod : ℝ))⁻¹ := by
  unfold divisorWeightedCoefficient
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ V ∈ Q.powerset, ‖ξ V * (Real.sqrt (V.toList.prod : ℝ) : ℂ)⁻¹‖ * B := by
      apply Finset.sum_le_sum
      intro V hV
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hF V hV) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (divisor_weight_norm_sum_le Q ξ hξ) hB

theorem divisorWeightedCoefficient_energy_le (Q : Finset ℕ)
    (ξ : Finset ℕ → ℂ) (F : Finset ℕ → ℕ → ℂ)
    (S : Finset ℕ) (μ : ℕ → ℝ) (B : ℝ)
    (hμ : ∀ s ∈ S, 0 ≤ μ s) (hB : 0 ≤ B)
    (hξ : ∀ V ∈ Q.powerset, ‖ξ V‖ ≤ 1)
    (hF : ∀ V ∈ Q.powerset, Real.sqrt (∑ s ∈ S, μ s * ‖F V s‖ ^ 2) ≤ B) :
    Real.sqrt (∑ s ∈ S, μ s * ‖divisorWeightedCoefficient Q ξ F s‖ ^ 2) ≤
      B * ∑ V ∈ Q.powerset, (Real.sqrt (V.toList.prod : ℝ))⁻¹ := by
  apply (sqrt_weighted_sum_energy_le S Q.powerset μ
    (fun V => ξ V * (Real.sqrt (V.toList.prod : ℝ) : ℂ)⁻¹) F B hμ hB hF).trans
  exact mul_le_mul_of_nonneg_left (divisor_weight_norm_sum_le Q ξ hξ) hB

theorem divisorWeightedCoefficient_energy_exp_le (Q : Finset ℕ)
    (ξ : Finset ℕ → ℂ) (F : Finset ℕ → ℕ → ℂ)
    (S : Finset ℕ) (μ : ℕ → ℝ) (B : ℝ)
    (hQ : ∀ p ∈ Q, 1000000 ≤ p) (hμ : ∀ s ∈ S, 0 ≤ μ s) (hB : 0 ≤ B)
    (hξ : ∀ V ∈ Q.powerset, ‖ξ V‖ ≤ 1)
    (hF : ∀ V ∈ Q.powerset, Real.sqrt (∑ s ∈ S, μ s * ‖F V s‖ ^ 2) ≤ B) :
    Real.sqrt (∑ s ∈ S, μ s * ‖divisorWeightedCoefficient Q ξ F s‖ ^ 2) ≤
      B * Real.exp ((Q.card : ℝ) / 1000) :=
  (divisorWeightedCoefficient_energy_le Q ξ F S μ B hμ hB hξ hF).trans
    (mul_le_mul_of_nonneg_left (reciprocal_sqrt_divisor_mass_le Q hQ) hB)

end Ostmann

end OAI

end
