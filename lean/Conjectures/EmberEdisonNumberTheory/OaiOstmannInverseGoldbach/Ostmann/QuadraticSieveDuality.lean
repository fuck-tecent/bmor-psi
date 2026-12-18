import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeSetDivisorSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RootNormalizedCoefficient
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MoebiusSquareRemoval
import Mathlib.Data.Finset.Prod
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteQuadraticScale
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicInitialStatistic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSieveWeight

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticArrayMass.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap

theorem primeDivisorPositive_uniform_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (a : ∀ U : Finset ℕ, ZMod U.toList.prod)
    (θ : Finset ℕ → ℝ) (Φ : 𝓢(ℝ, ℂ)) (R v H : ℝ) (s : ℕ)
    (hR : 0 < R) (hv : 0 < v) (hH : 0 ≤ H) (hs : 0 < s)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) (U : Finset ℕ) (hU : U ∈ P.powerset) :
    ‖primeDivisorPositive P hP D a θ Φ R v U s‖ ≤
      Real.sqrt P.toList.prod * SchwartzMap.seminorm ℝ 0 0 Φ * Real.sqrt H := by
  classical
  have hUP := Finset.mem_powerset.mp hU
  have hp : ∀ p ∈ U, p.Prime := fun p hp => hP p (hUP hp)
  let : NeZero U.toList.prod := ⟨(prime_list_prod_pos _ (primeSet_list_prime U hp)).ne'⟩
  rw [primeDivisorPositive, dite_eq_left hUP]
  apply (positiveQuadraticSum_energy_uniform_bound _ (densityCRTList_energy _ _ _ _)
    (a U) (θ U) Φ R v H s hR hv hH hs hΦ).trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.sqrt_le_sqrt
  exact_mod_cast primeSet_prod_le_of_subset P U hP hUP

theorem primeDivisorPositive_combination_uniform_bound (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (a : ∀ U : Finset ℕ, ZMod U.toList.prod)
    (θ : Finset ℕ → ℝ) (Φ : 𝓢(ℝ, ℂ)) (R v H : ℝ) (s : ℕ)
    (hR : 0 < R) (hv : 0 < v) (hH : 0 ≤ H) (hs : 0 < s)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) (c : Finset ℕ → ℂ)
    (hc : ∀ U ∈ P.powerset, ‖c U‖ ≤ (1 / 16 : ℝ) ^ U.card) :
    ‖∑ U ∈ P.powerset, c U * primeDivisorPositive P hP D a θ Φ R v U s‖ ≤
      (Real.sqrt P.toList.prod * SchwartzMap.seminorm ℝ 0 0 Φ * Real.sqrt H) *
        (1 + 1 / 16 : ℝ) ^ P.card := by
  let B := Real.sqrt P.toList.prod * SchwartzMap.seminorm ℝ 0 0 Φ * Real.sqrt H
  have hB : 0 ≤ B := by dsimp [B]; positivity
  calc
    _ ≤ ∑ U ∈ P.powerset, ‖c U * primeDivisorPositive P hP D a θ Φ R v U s‖ := norm_sum_le _ _
    _ ≤ ∑ U ∈ P.powerset, (1 / 16 : ℝ) ^ U.card * B := by
      apply Finset.sum_le_sum
      intro U hU
      rw [norm_mul]
      exact mul_le_mul (hc U hU)
        (primeDivisorPositive_uniform_bound P hP D a θ Φ R v H s hR hv hH hs hΦ U hU)
        (norm_nonneg _) (by positivity)
    _ = B * (1 + 1 / 16 : ℝ) ^ P.card := by
      rw [← Finset.sum_mul, sum_powerset_power_card, mul_comm]

theorem rootNormalizedCoefficient_norm_le (F : ℕ → ℂ) (s : ℕ) (hs : 0 < s) :
    ‖rootNormalizedCoefficient F s‖ ≤ ‖F s‖ := by
  have hsq : (1 : ℝ) ≤ Real.sqrt s := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    exact_mod_cast hs
  have hi : (Real.sqrt (s : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsq
  rw [rootNormalizedCoefficient, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) hi

theorem rootNormalizedCoefficient_mass_le (S : Finset ℕ) (F : ℕ → ℂ) (B : ℝ)
    (hS : ∀ s ∈ S, 0 < s) (hF : ∀ s ∈ S, ‖F s‖ ≤ B) :
    (∑ s : S, ‖rootNormalizedCoefficient F s‖) ≤ (S.card : ℝ) * B := by
  calc
    _ = ∑ s ∈ S, ‖rootNormalizedCoefficient F s‖ :=
      Finset.sum_coe_sort S (fun s : ℕ => ‖rootNormalizedCoefficient F s‖)
    _ ≤ ∑ _s ∈ S, B := Finset.sum_le_sum (fun s hs =>
      (rootNormalizedCoefficient_norm_le F s (hS s hs)).trans (hF s hs))
    _ = _ := by simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticMultiples.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap

theorem sum_positive_multiples (P W : ℕ) (hP : 0 < P) (f : ℕ → ℂ) :
    (∑ w ∈ (Finset.Ioc 0 W).filter (fun w => P ∣ w), f w) =
      ∑ n ∈ Finset.Ioc 0 (W / P), f (P * n) := by
  classical
  have hset : (Finset.Ioc 0 W).filter (fun w => P ∣ w) =
      (Finset.Ioc 0 (W / P)).image (fun n => P * n) := by
    ext w
    constructor
    · intro hw
      obtain ⟨hw, hPw⟩ := Finset.mem_filter.mp hw
      obtain ⟨hw0, hwW⟩ := Finset.mem_Ioc.mp hw
      have heq : P * (w / P) = w := Nat.mul_div_cancel' hPw
      apply Finset.mem_image.mpr
      refine ⟨w / P, Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right hwW⟩, heq⟩
      by_contra hn
      have hz : w / P = 0 := Nat.eq_zero_of_not_pos hn
      simp only [hz, mul_zero] at heq
      omega
    · intro hw
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hn0, hnW⟩ := Finset.mem_Ioc.mp hn
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.mul_pos hP hn0, ?_⟩, dvd_mul_right P n⟩
      have hh := (Nat.le_div_iff_mul_le hP).mp hnW
      simpa only [Nat.mul_comm] using hh
  rw [hset, Finset.sum_image]
  intro a _ b _ heq
  exact Nat.eq_of_mul_eq_mul_left hP heq

theorem quadraticDensityTerm_multiple {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (a : ZMod q) (θ : ℝ) (Φ : 𝓢(ℝ, ℂ)) (R v : ℝ)
    (s P w : ℕ) :
    quadraticDensityTerm g a θ Φ R v s (P * w) =
      quadraticDensityTerm g a θ Φ R v (s * P ^ 2) w := by
  unfold quadraticDensityTerm
  have hg : a * ((P * w : ℕ) : ZMod q) ^ 2 * (s : ZMod q) =
      a * (w : ZMod q) ^ 2 * ((s * P ^ 2 : ℕ) : ZMod q) := by push_cast; ring
  have he : realAdditivePhase (θ * v * ((P * w : ℕ) : ℝ) ^ 2 / q) ^ s =
      realAdditivePhase (θ * v * (w : ℝ) ^ 2 / q) ^ (s * P ^ 2) := by
    rw [← realAdditivePhase_nat_mul, ← realAdditivePhase_nat_mul]
    congr 1
    push_cast
    ring
  have hx : (s : ℝ) * v * ((P * w : ℕ) : ℝ) ^ 2 / (R * q) =
      ((s * P ^ 2 : ℕ) : ℝ) * v * (w : ℝ) ^ 2 / (R * q) := by push_cast; ring
  rw [hg, he, hx]

noncomputable def positiveQuadraticMultiples {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (a : ZMod q) (θ : ℝ) (Φ : 𝓢(ℝ, ℂ)) (R v : ℝ)
    (s P : ℕ) : ℂ :=
  ((Real.sqrt (R * q / ((s : ℝ) * v)) : ℝ) : ℂ)⁻¹ *
    ∑' w : ℕ, if 0 < w then quadraticDensityTerm g a θ Φ R v s (P * w) else 0

theorem positiveQuadraticMultiples_eq {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (a : ZMod q) (θ : ℝ) (Φ : 𝓢(ℝ, ℂ)) (R v : ℝ)
    (s P : ℕ) (hP : 0 < P) (hR : 0 ≤ R) (hv : 0 ≤ v) :
    positiveQuadraticMultiples g a θ Φ R v s P =
      (P : ℂ)⁻¹ * positiveQuadraticSum g a θ Φ R v (s * P ^ 2) := by
  have hP0 : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  have hPC : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have hroot : Real.sqrt (R * q / (((s * P ^ 2 : ℕ) : ℝ) * v)) =
      Real.sqrt (R * q / ((s : ℝ) * v)) / P := by
    have he : R * q / (((s * P ^ 2 : ℕ) : ℝ) * v) =
        (R * q / ((s : ℝ) * v)) / (P : ℝ) ^ 2 := by push_cast; ring
    rw [he, Real.sqrt_div (by positivity), Real.sqrt_sq (Nat.cast_nonneg P)]
  unfold positiveQuadraticMultiples positiveQuadraticSum
  simp_rw [quadraticDensityTerm_multiple]
  rw [hroot]
  push_cast
  field_simp

theorem positiveQuadraticMultiples_eq_cutoff {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (a : ZMod q) (θ : ℝ) (Φ : 𝓢(ℝ, ℂ)) (R v H : ℝ)
    (s P : ℕ) (hP : 0 < P) (hR : 0 < R) (hv : 0 < v) (hs : 0 < s)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    positiveQuadraticMultiples g a θ Φ R v s P =
      ((Real.sqrt (R * q / ((s : ℝ) * v)) : ℝ) : ℂ)⁻¹ *
        ∑ w ∈ (quadraticCompactCutoff q R v H s).filter (fun w => P ∣ w),
          quadraticDensityTerm g a θ Φ R v s w := by
  classical
  let W := ⌊Real.sqrt (H * R * q / ((s : ℝ) * v))⌋₊
  unfold positiveQuadraticMultiples
  congr 1
  calc
    _ = ∑ n ∈ Finset.Ioc 0 (W / P),
        if 0 < n then quadraticDensityTerm g a θ Φ R v s (P * n) else 0 := by
      apply tsum_eq_sum
      intro n hn
      by_cases hn0 : 0 < n
      · simp only [ite_eq_left hn0]
        by_contra hterm
        have hm := quadraticDensityTerm_mem_cutoff g a θ Φ R v H s s (P * n)
          hR hv hs le_rfl (Nat.mul_pos hP hn0) hΦ hterm
        have hPnW : P * n ≤ W := (Finset.mem_Ioc.mp hm).2
        have hnW : n ≤ W / P := (Nat.le_div_iff_mul_le hP).mpr (by simpa only [Nat.mul_comm] using hPnW)
        exact hn (Finset.mem_Ioc.mpr ⟨hn0, hnW⟩)
      · simp only [ite_eq_right hn0]
    _ = ∑ n ∈ Finset.Ioc 0 (W / P), quadraticDensityTerm g a θ Φ R v s (P * n) := by
      apply Finset.sum_congr rfl
      intro n hn
      exact ite_eq_left (Finset.mem_Ioc.mp hn).1
    _ = _ := (sum_positive_multiples P W hP (quadraticDensityTerm g a θ Φ R v s)).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticParameterGrid.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def quadraticParameterGrid (Rmax δ : ℝ) : Finset (ℕ × ℕ) :=
  (Finset.range (⌊1 / δ⌋₊ + 1)) ×ˢ (Finset.range (⌊Rmax / δ⌋₊ + 1))

noncomputable def quadraticGridPhase (δ : ℝ) (j : ℕ × ℕ) : ℝ := j.1 * δ

noncomputable def quadraticGridScale (δ : ℝ) (j : ℕ × ℕ) : ℝ := 1 + j.2 * δ

theorem quadraticParameterGrid_covers (Rmax δ θ R : ℝ) (hδ : 0 < δ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hR1 : 1 ≤ R) (hRmax : R ≤ Rmax) :
    ∃ j ∈ quadraticParameterGrid Rmax δ,
      0 ≤ quadraticGridPhase δ j ∧ quadraticGridPhase δ j ≤ θ ∧
      1 ≤ quadraticGridScale δ j ∧ quadraticGridScale δ j ≤ R ∧
      |θ - quadraticGridPhase δ j| < δ ∧ |R - quadraticGridScale δ j| < δ := by
  let j : ℕ × ℕ := (⌊θ / δ⌋₊, ⌊(R - 1) / δ⌋₊)
  have hR0 : 0 ≤ R - 1 := by linarith
  have hjθ : (j.1 : ℝ) ≤ θ / δ := Nat.floor_le (div_nonneg hθ0 hδ.le)
  have hjR : (j.2 : ℝ) ≤ (R - 1) / δ := Nat.floor_le (div_nonneg hR0 hδ.le)
  have hjθ' : θ / δ < (j.1 : ℝ) + 1 := Nat.lt_floor_add_one _
  have hjR' : (R - 1) / δ < (j.2 : ℝ) + 1 := Nat.lt_floor_add_one _
  have hθlo := (le_div_iff₀ hδ).mp hjθ
  have hRlo := (le_div_iff₀ hδ).mp hjR
  have hθhi := (div_lt_iff₀ hδ).mp hjθ'
  have hRhi := (div_lt_iff₀ hδ).mp hjR'
  refine ⟨j, ?_, ?_⟩
  · apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_range.mpr
      have hh : j.1 ≤ ⌊1 / δ⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right hθ1 hδ.le)
      omega
    · apply Finset.mem_range.mpr
      have hh : j.2 ≤ ⌊Rmax / δ⌋₊ := Nat.floor_mono
        (div_le_div_of_nonneg_right (by linarith : R - 1 ≤ Rmax) hδ.le)
      omega
  · dsimp [quadraticGridPhase, quadraticGridScale]
    refine ⟨by positivity, hθlo, ?_, by linarith, ?_, ?_⟩
    · have hh : 0 ≤ (j.2 : ℝ) * δ := by positivity
      linarith
    · rw [abs_of_nonneg (by linarith)]
      nlinarith
    · rw [abs_of_nonneg (by linarith)]
      nlinarith

theorem quadraticParameterGrid_card_le (Rmax δ : ℝ) (hRmax : 0 ≤ Rmax) (hδ : 0 < δ) :
    ((quadraticParameterGrid Rmax δ).card : ℝ) ≤ (1 / δ + 1) * (Rmax / δ + 1) := by
  have ha : (⌊1 / δ⌋₊ : ℝ) ≤ 1 / δ := Nat.floor_le (by positivity)
  have hb : (⌊Rmax / δ⌋₊ : ℝ) ≤ Rmax / δ := Nat.floor_le (div_nonneg hRmax hδ.le)
  simp only [quadraticParameterGrid, Finset.card_product, Finset.card_range, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  gcongr

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticGridApproximation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped SchwartzMap

noncomputable def quadraticGridError (q s : ℕ) (B Rmax v H : ℝ) (Φ : 𝓢(ℝ, ℂ)) : ℝ :=
  let W := ⌊Real.sqrt (H * Rmax * q / ((s : ℝ) * v))⌋₊
  B * SchwartzMap.seminorm ℝ 0 0 Φ * (2 * Real.pi * H * Rmax) * Real.sqrt H +
    Real.sqrt ((s : ℝ) * v / q) * W * B *
      (SchwartzMap.seminorm ℝ 0 0 Φ +
        SchwartzMap.seminorm ℝ 0 1 Φ * ((s : ℝ) * v / q) * W ^ 2)

theorem positiveQuadraticSum_parameter_sub_bound {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (B : ℝ) (hg : ∀ x, ‖g x‖ ≤ B)
    (a : ZMod q) (θ θ' : ℝ) (Φ : 𝓢(ℝ, ℂ)) (R R' Rmax v H δ : ℝ) (s : ℕ)
    (hR : 1 ≤ R) (hR' : 1 ≤ R') (hRR : R ≤ Rmax) (hR'R : R' ≤ Rmax)
    (hv : 0 < v) (hH : 0 ≤ H) (hs : 0 < s)
    (hθδ : |θ - θ'| ≤ δ) (hRδ : |R - R'| ≤ δ)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ‖positiveQuadraticSum g a θ Φ R v s - positiveQuadraticSum g a θ' Φ R' v s‖ ≤
      quadraticGridError q s B Rmax v H Φ * δ := by
  have hB : 0 ≤ B := (norm_nonneg (g 0)).trans (hg 0)
  have hR0 : 0 < R := by linarith
  have hRmax0 : 0 ≤ Rmax := by linarith
  let W := ⌊Real.sqrt (H * Rmax * q / ((s : ℝ) * v))⌋₊
  let Cθ := B * SchwartzMap.seminorm ℝ 0 0 Φ * (2 * Real.pi * H * Rmax) * Real.sqrt H
  let CR := Real.sqrt ((s : ℝ) * v / q) * W * B *
    (SchwartzMap.seminorm ℝ 0 0 Φ +
      SchwartzMap.seminorm ℝ 0 1 Φ * ((s : ℝ) * v / q) * W ^ 2)
  have hCθ : 0 ≤ Cθ := by dsimp [Cθ]; positivity
  have hCR : 0 ≤ CR := by dsimp [CR]; positivity
  have hphase : ‖positiveQuadraticSum g a θ Φ R v s - positiveQuadraticSum g a θ' Φ R v s‖ ≤
      Cθ * δ := by
    apply (positiveQuadraticSum_phase_sub_bound g B hg a θ θ' Φ R v H s hR0 hv hH hs hΦ).trans
    dsimp [Cθ]
    calc
      _ ≤ B * SchwartzMap.seminorm ℝ 0 0 Φ * (2 * Real.pi * H * Rmax * δ) * Real.sqrt H := by gcongr
      _ = _ := by ring
  have hscale : ‖positiveQuadraticSum g a θ' Φ R v s - positiveQuadraticSum g a θ' Φ R' v s‖ ≤
      CR * δ := by
    apply (positiveQuadraticSum_scale_sub_bound g B hg a θ' Φ R R' Rmax v H s
      hR hR' hRR hR'R hv hH hs hΦ).trans
    exact mul_le_mul_of_nonneg_left hRδ hCR
  have he : positiveQuadraticSum g a θ Φ R v s - positiveQuadraticSum g a θ' Φ R' v s =
      (positiveQuadraticSum g a θ Φ R v s - positiveQuadraticSum g a θ' Φ R v s) +
      (positiveQuadraticSum g a θ' Φ R v s - positiveQuadraticSum g a θ' Φ R' v s) := by ring
  rw [he]
  apply (norm_add_le _ _).trans
  apply (add_le_add hphase hscale).trans_eq
  change Cθ * δ + CR * δ = (Cθ + CR) * δ
  ring

theorem positiveQuadraticSum_grid_approximation {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (B : ℝ) (hg : ∀ x, ‖g x‖ ≤ B)
    (a : ZMod q) (θ : ℝ) (Φ : 𝓢(ℝ, ℂ)) (R Rmax v H δ : ℝ) (s : ℕ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hR : 1 ≤ R) (hRR : R ≤ Rmax)
    (hv : 0 < v) (hH : 0 ≤ H) (hs : 0 < s) (hδ : 0 < δ)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∃ j ∈ quadraticParameterGrid Rmax δ,
      0 ≤ quadraticGridPhase δ j ∧ quadraticGridPhase δ j ≤ 1 ∧
      1 ≤ quadraticGridScale δ j ∧ quadraticGridScale δ j ≤ Rmax ∧
      ‖positiveQuadraticSum g a θ Φ R v s -
        positiveQuadraticSum g a (quadraticGridPhase δ j) Φ (quadraticGridScale δ j) v s‖ ≤
        quadraticGridError q s B Rmax v H Φ * δ := by
  obtain ⟨j, hj, hjθ0, hjθ, hjR1, hjR, hjθδ, hjRδ⟩ :=
    quadraticParameterGrid_covers Rmax δ θ R hδ hθ0 hθ1 hR hRR
  refine ⟨j, hj, hjθ0, hjθ.trans hθ1, hjR1, hjR.trans hRR, ?_⟩
  exact positiveQuadraticSum_parameter_sub_bound g B hg a θ (quadraticGridPhase δ j) Φ
    R (quadraticGridScale δ j) Rmax v H δ s hR hjR1 hRR (hjR.trans hRR)
    hv hH hs hjθδ.le hjRδ.le hΦ

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticGridErrorBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped SchwartzMap

theorem quadraticGridError_le_power (X : ℝ) (q s : ℕ) (B Rmax v H : ℝ)
    (Φ : 𝓢(ℝ, ℂ)) (hX : 2 ≤ X) (hpi : 2 * Real.pi ≤ X)
    (hq1 : 1 ≤ q) (hq : (q : ℝ) ≤ X) (hs1 : 1 ≤ s) (hs : (s : ℝ) ≤ X ^ 28)
    (hv1 : 1 ≤ v) (hv : v ≤ X) (hB0 : 0 ≤ B) (hB : B ≤ X)
    (hR0 : 0 ≤ Rmax) (hR : Rmax ≤ X ^ 14) (hH0 : 0 ≤ H) (hH : H ≤ X)
    (hΦ0 : SchwartzMap.seminorm ℝ 0 0 Φ ≤ X)
    (hΦ1 : SchwartzMap.seminorm ℝ 0 1 Φ ≤ X) :
    quadraticGridError q s B Rmax v H Φ ≤ X ^ 72 := by
  have hX0 : 0 ≤ X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hv0 : 0 ≤ v := by linarith
  have hsv : 1 ≤ (s : ℝ) * v := one_le_mul_of_one_le_of_one_le hs1' hv1
  have ha : (s : ℝ) * v / q ≤ X ^ 29 := by
    calc
      _ ≤ (s : ℝ) * v := div_le_self (by positivity) hq1'
      _ ≤ X ^ 28 * X := mul_le_mul hs hv hv0 (by positivity)
      _ = X ^ 29 := by ring
  have harg : H * Rmax * q / ((s : ℝ) * v) ≤ (X ^ 8) ^ 2 := by
    calc
      _ ≤ H * Rmax * q := div_le_self (by positivity) hsv
      _ ≤ X * X ^ 14 * X := by gcongr
      _ = _ := by ring
  let W := ⌊Real.sqrt (H * Rmax * q / ((s : ℝ) * v))⌋₊
  have hW : (W : ℝ) ≤ X ^ 8 := by
    apply (Nat.floor_le (Real.sqrt_nonneg _)).trans
    apply (Real.sqrt_le_sqrt harg).trans_eq
    exact Real.sqrt_sq (pow_nonneg hX0 _)
  have hD : Real.sqrt ((s : ℝ) * v / q) ≤ X ^ 15 := by
    have hh : X ^ 29 ≤ (X ^ 15) ^ 2 := by
      calc
        _ ≤ X ^ 30 := pow_le_pow_right₀ hX1 (by omega)
        _ = _ := by ring
    exact (Real.sqrt_le_sqrt (ha.trans hh)).trans_eq (Real.sqrt_sq (pow_nonneg hX0 _))
  have hsqrtH : Real.sqrt H ≤ X := by
    have hh : X ≤ X ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt (hH.trans hh)).trans_eq (Real.sqrt_sq hX0)
  have htheta : B * SchwartzMap.seminorm ℝ 0 0 Φ * (2 * Real.pi * H * Rmax) * Real.sqrt H ≤ X ^ 19 := by
    calc
      _ ≤ X * X * (X * X * X ^ 14) * X := by gcongr
      _ = _ := by ring
  have hscale : Real.sqrt ((s : ℝ) * v / q) * W * B *
      (SchwartzMap.seminorm ℝ 0 0 Φ +
        SchwartzMap.seminorm ℝ 0 1 Φ * ((s : ℝ) * v / q) * W ^ 2) ≤ X ^ 25 + X ^ 70 := by
    calc
      _ ≤ X ^ 15 * X ^ 8 * X * (X + X * X ^ 29 * (X ^ 8) ^ 2) := by gcongr
      _ = _ := by ring
  unfold quadraticGridError
  change _ + (_ * (W : ℝ) * _ * _) ≤ _
  calc
    _ ≤ X ^ 19 + (X ^ 25 + X ^ 70) := add_le_add htheta hscale
    _ ≤ 3 * X ^ 70 := by
      have ha := pow_le_pow_right₀ hX1 (show 19 ≤ 70 by omega)
      have hb := pow_le_pow_right₀ hX1 (show 25 ≤ 70 by omega)
      linarith
    _ ≤ X ^ 2 * X ^ 70 := by
      have h3 : (3 : ℝ) ≤ X ^ 2 := by nlinarith only [hX, sq_nonneg (X - 2)]
      exact mul_le_mul_of_nonneg_right h3 (pow_nonneg hX0 _)
    _ = _ := by rw [← pow_add]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticGridRates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped SchwartzMap

theorem quadraticParameterGrid_exponential_card (T : ℝ) (hT : 1 ≤ T) :
    ((quadraticParameterGrid (Real.exp (14 * T)) (Real.exp (-200 * T))).card : ℝ) ≤
      Real.exp (416 * T) := by
  have hT0 : 0 ≤ T := by linarith
  have h1 : (1 : ℝ) ≤ Real.exp (200 * T) := Real.one_le_exp_iff.mpr (by positivity)
  have h2 : (1 : ℝ) ≤ Real.exp (214 * T) := Real.one_le_exp_iff.mpr (by positivity)
  have htwo : (2 : ℝ) ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
  have hfour : (4 : ℝ) ≤ Real.exp (2 * T) := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) htwo 2
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat, show (2 : ℝ) ^ 2 = 4 by norm_num] using hh
  apply (quadraticParameterGrid_card_le _ _ (Real.exp_nonneg _) (Real.exp_pos _)).trans
  have hinv : 1 / Real.exp (-200 * T) = Real.exp (200 * T) := by
    rw [one_div, ← Real.exp_neg]
    congr 1
    ring
  have hratio : Real.exp (14 * T) / Real.exp (-200 * T) = Real.exp (214 * T) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hinv, hratio]
  calc
    _ ≤ (2 * Real.exp (200 * T)) * (2 * Real.exp (214 * T)) := by gcongr <;> linarith
    _ = 4 * Real.exp (414 * T) := by
      rw [mul_mul_mul_comm, ← Real.exp_add,
        show 200 * T + 214 * T = 414 * T by ring]
      norm_num
    _ ≤ Real.exp (2 * T) * Real.exp (414 * T) := mul_le_mul_of_nonneg_right hfour (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem eventual_quadratic_grid_approximation (H : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hH : 0 ≤ H) (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (q s : ℕ) [NeZero q] (g : ZMod q → ℂ)
      (B : ℝ) (a : ZMod q) (θ R v : ℝ),
      (∀ x, ‖g x‖ ≤ B) → 1 ≤ q → (q : ℝ) ≤ Real.exp T →
      1 ≤ s → (s : ℝ) ≤ Real.exp (28 * T) →
      1 ≤ v → v ≤ Real.exp T → 0 ≤ B → B ≤ Real.exp T →
      0 ≤ θ → θ ≤ 1 → 1 ≤ R → R ≤ Real.exp (14 * T) →
      ∃ j ∈ quadraticParameterGrid (Real.exp (14 * T)) (Real.exp (-200 * T)),
        0 ≤ quadraticGridPhase (Real.exp (-200 * T)) j ∧
        quadraticGridPhase (Real.exp (-200 * T)) j ≤ 1 ∧
        1 ≤ quadraticGridScale (Real.exp (-200 * T)) j ∧
        quadraticGridScale (Real.exp (-200 * T)) j ≤ Real.exp (14 * T) ∧
        ‖positiveQuadraticSum g a θ Φ R v s -
          positiveQuadraticSum g a (quadraticGridPhase (Real.exp (-200 * T)) j) Φ
            (quadraticGridScale (Real.exp (-200 * T)) j) v s‖ ≤ Real.exp (-128 * T) := by
  filter_upwards [Real.tendsto_exp_atTop.eventually_ge_atTop (2 : ℝ),
    Real.tendsto_exp_atTop.eventually_ge_atTop (2 * Real.pi),
    Real.tendsto_exp_atTop.eventually_ge_atTop H,
    Real.tendsto_exp_atTop.eventually_ge_atTop (SchwartzMap.seminorm ℝ 0 0 Φ),
    Real.tendsto_exp_atTop.eventually_ge_atTop (SchwartzMap.seminorm ℝ 0 1 Φ)] with T hX hpi hHX hΦ0 hΦ1
  intro q s _ g B a θ R v hg hq1 hq hs1 hs hv1 hv hB0 hB hθ0 hθ1 hR hRR
  have hs' : (s : ℝ) ≤ (Real.exp T) ^ 28 := by simpa only [← Real.exp_nat_mul, Nat.cast_ofNat] using hs
  have hR' : Real.exp (14 * T) ≤ (Real.exp T) ^ 14 := by rw [← Real.exp_nat_mul]; norm_num
  have herror := quadraticGridError_le_power (Real.exp T) q s B (Real.exp (14 * T)) v H Φ
    hX hpi hq1 hq hs1 hs' hv1 hv hB0 hB (Real.exp_nonneg _) hR' hH hHX hΦ0 hΦ1
  obtain ⟨j, hj, hjθ0, hjθ1, hjR1, hjRmax, hjerr⟩ := positiveQuadraticSum_grid_approximation
    g B hg a θ Φ R (Real.exp (14 * T)) v H (Real.exp (-200 * T)) s
    hθ0 hθ1 hR hRR (by linarith) hH (by omega) (Real.exp_pos _) hΦ
  refine ⟨j, hj, hjθ0, hjθ1, hjR1, hjRmax, hjerr.trans ?_⟩
  calc
    _ ≤ (Real.exp T) ^ 72 * Real.exp (-200 * T) :=
      mul_le_mul_of_nonneg_right herror (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/KernelAmplificationMargin.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

theorem eventual_kernel_amplification_margin (c : ℝ) (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, ∀ (r : ℕ) (J : ℝ),
      (r : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) → Real.exp (3 * T / 5) ≤ J →
      Real.exp (-T / 10) ≤ c ^ r ∧
      0 < c ^ r - (r : ℝ) ^ 2 / J ∧
      (c ^ r - (r : ℝ) ^ 2 / J)⁻¹ ^ 2 ≤ Real.exp T := by
  have hpoly := ((isLittleO_pow_exp_pos_mul_atTop 2 (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul_left 8).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventual_amplification_log_loss |Real.log c| (1 / 10) (abs_nonneg _) (by norm_num),
    hpoly, eventually_ge_atTop (5 : ℝ)] with T hlog hp hT r J hr hJ
  have hT1 : 1 ≤ T := by linarith
  have hTpos : 0 < T := by linarith
  have hK : T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ T := by
    have hh : T ^ (9999999 / 10000000 : ℝ) ≤ T := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT1
        (show (9999999 / 10000000 : ℝ) ≤ 1 by norm_num)
    linarith [Real.rpow_nonneg hTpos.le (9999999 / 10000000 : ℝ)]
  have hl := hlog r T (Nat.cast_nonneg _) hr hK
  have hlower : -T / 10 ≤ (r : ℝ) * Real.log c := by
    have hh := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log c)) (Nat.cast_nonneg (α := ℝ) r)
    nlinarith [Real.log_nonneg hT1, abs_nonneg (Real.log c)]
  have hcPow : Real.exp (-T / 10) ≤ c ^ r := by
    have hh := Real.exp_le_exp.mpr hlower
    rwa [Real.exp_nat_mul, Real.exp_log hc] at hh
  have hJpos : 0 < J := (Real.exp_pos _).trans_le hJ
  have hrT : (r : ℝ) ≤ 2 * T := hr.trans (by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT1
      (show (3 / 5 : ℝ) ≤ 1 by norm_num))
  have hp' : 8 * T ^ 2 ≤ Real.exp (T / 2) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 8 * T ^ 2),
      abs_of_pos (Real.exp_pos _), one_mul, one_div, inv_mul_eq_div] using hp
  have herror : 2 * (r : ℝ) ^ 2 / J ≤ Real.exp (-T / 10) := by
    apply (div_le_iff₀ hJpos).mpr
    calc
      _ ≤ 8 * T ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
      _ ≤ Real.exp (T / 2) := hp'
      _ = Real.exp (-T / 10) * Real.exp (3 * T / 5) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hJ (Real.exp_nonneg _)
  have hgap : Real.exp (-T / 10) / 2 ≤ c ^ r - (r : ℝ) ^ 2 / J := by
    have he : 2 * ((r : ℝ) ^ 2 / J) ≤ Real.exp (-T / 10) := by simpa only [mul_div_assoc] using herror
    linarith
  have hgapPos : 0 < c ^ r - (r : ℝ) ^ 2 / J := (by positivity : 0 < Real.exp (-T / 10) / 2).trans_le hgap
  refine ⟨hcPow, hgapPos, ?_⟩
  have hinv : (c ^ r - (r : ℝ) ^ 2 / J)⁻¹ ≤ 2 * Real.exp (T / 10) := by
    have hi := one_div_le_one_div_of_le (by positivity : 0 < Real.exp (-T / 10) / 2) hgap
    have he : 1 / (Real.exp (-T / 10) / 2) = 2 * Real.exp (T / 10) := by
      rw [show -T / 10 = -(T / 10) by ring, Real.exp_neg]
      field_simp
    simpa only [one_div, he] using hi
  calc
    _ ≤ (2 * Real.exp (T / 10)) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hgapPos.le) hinv 2
    _ = 4 * Real.exp (T / 5) := by
      rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, ← Real.exp_nat_mul]
      congr 2
      norm_num
      ring
    _ ≤ Real.exp (4 * T / 5) * Real.exp (T / 5) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      linarith [Real.add_one_le_exp (4 * T / 5)]
    _ = Real.exp T := by rw [← Real.exp_add]; congr 1; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSieveDuality.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Matrix
open scoped BigOperators Classical

 theorem QuadraticSieveBound.transpose {M N : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (h : QuadraticSieveBound N M K) : QuadraticSieveBound M N (2 * K) := by
  let U := oddSquarefreeRange M
  let V := oddSquarefreeRange N
  let F : Matrix U V ℂ := .of (fun m n => (jacobiSym (n.val : ℤ) m.val : ℂ))
  have hdual (b : U → ℂ) :
      (∑ n : V, ‖(Fᴴ *ᵥ b) n‖ ^ 2) ≤ 2 * K * ∑ m : U, ‖b m‖ ^ 2 := by
    let b' : ℕ → ℂ := fun m => if hm : m ∈ U then b ⟨m, hm⟩ else 0
    have hE : quadraticSieveEnergy M b' = ∑ m : U, ‖b m‖ ^ 2 := by
      symm
      calc
        _ = ∑ m : U, ‖b' m.val‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro m _
          simp [b']
        _ = ∑ m ∈ U, ‖b' m‖ ^ 2 := Finset.sum_coe_sort U (fun m : ℕ => ‖b' m‖ ^ 2)
    have hpoint (n : V) : (Fᴴ *ᵥ b) n = quadraticTransposeSum M b' n.val := by
      change (∑ m : U, star ((jacobiSym (n.val : ℤ) m.val : ℂ)) * b m) = _
      calc
        _ = ∑ m : U, b' m.val * (jacobiSym (n.val : ℤ) m.val : ℂ) := by
          apply Finset.sum_congr rfl
          intro m _
          simp only [star_intCast]
          simp [b', mul_comm]
        _ = _ := Finset.sum_coe_sort U (fun m : ℕ => b' m * (jacobiSym (n.val : ℤ) m : ℂ))
    have hsum : (∑ n : V, ‖(Fᴴ *ᵥ b) n‖ ^ 2) =
        ∑ n ∈ V, ‖quadraticTransposeSum M b' n‖ ^ 2 := by
      calc
        _ = ∑ n : V, ‖quadraticTransposeSum M b' n.val‖ ^ 2 := by simp_rw [hpoint]
        _ = _ := Finset.sum_coe_sort V (fun n : ℕ => ‖quadraticTransposeSum M b' n‖ ^ 2)
    rw [hsum, ← hE]
    exact quadraticTranspose_of_bound h b'
  intro b
  have hb := finite_matrix_duality F (2 * K) (by positivity) hdual (fun n => b n.val)
  have hpoint (m : U) : (F *ᵥ fun n => b n.val) m = quadraticSieveSum N b m.val := by
    change (∑ n : V, (jacobiSym (n.val : ℤ) m.val : ℂ) * b n.val) = _
    calc
      _ = ∑ n : V, b n.val * (jacobiSym (n.val : ℤ) m.val : ℂ) := by
        apply Finset.sum_congr rfl
        intro n _
        ring
      _ = _ := Finset.sum_coe_sort V (fun n : ℕ => b n * (jacobiSym (n : ℤ) m.val : ℂ))
  have hleft : (∑ m : U, ‖(F *ᵥ fun n => b n.val) m‖ ^ 2) =
      ∑ m ∈ U, ‖quadraticSieveSum N b m‖ ^ 2 := by
    calc
      _ = ∑ m : U, ‖quadraticSieveSum N b m.val‖ ^ 2 := by simp_rw [hpoint]
      _ = _ := Finset.sum_coe_sort U (fun m : ℕ => ‖quadraticSieveSum N b m‖ ^ 2)
  have hright : (∑ n : V, ‖b n.val‖ ^ 2) = quadraticSieveEnergy N b :=
    Finset.sum_coe_sort V (fun n : ℕ => ‖b n‖ ^ 2)
  rw [hleft, hright] at hb
  exact hb

end Ostmann

end OAI

end
