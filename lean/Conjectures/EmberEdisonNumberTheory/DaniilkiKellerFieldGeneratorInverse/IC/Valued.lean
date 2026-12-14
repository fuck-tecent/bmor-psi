import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/IC/Valued.lean
-/

open Polynomial

namespace RationalFibre.IC

variable {L Ω : Type*} [Field L] [Field Ω]

 
theorem exists_comap_eq (f : L →+* Ω) (V : ValuationSubring L) :
    ∃ 𝒱 : ValuationSubring Ω, ∀ a : L, f a ∈ 𝒱 ↔ a ∈ V := by
  obtain ⟨𝒱, hle, hloc⟩ := (LocalSubring.map f V.toLocalSubring).exists_le_valuationSubring
  refine ⟨𝒱, fun a => ⟨fun h => ?_, fun h => hle (Subring.mem_map.mpr ⟨a, h, rfl⟩)⟩⟩
  by_contra ha
  have ha0 : a ≠ 0 := by rintro rfl; exact ha V.zero_mem
  have hinv : a⁻¹ ∈ V := (V.mem_or_inv_mem a).resolve_left ha
  have hb : f a⁻¹ ∈ (LocalSubring.map f V.toLocalSubring).toSubring :=
    Subring.mem_map.mpr ⟨a⁻¹, hinv, rfl⟩
  have hu : IsUnit (Subring.inclusion hle ⟨f a⁻¹, hb⟩) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨f a, h⟩, ?_⟩
    apply Subtype.ext
    change f a⁻¹ * f a = 1
    rw [← map_mul, inv_mul_cancel₀ ha0, map_one]
  have hu2 : IsUnit (⟨f a⁻¹, hb⟩ : (LocalSubring.map f V.toLocalSubring).toSubring) :=
    hloc.map_nonunit _ hu
  obtain ⟨c, hc⟩ := hu2.exists_right_inv
  obtain ⟨d, hd, hdc⟩ := Subring.mem_map.mp c.2
  have h1 : f (a⁻¹ * d) = f 1 := by
    rw [map_mul, hdc, map_one]
    exact congrArg Subtype.val hc
  have h2 : a⁻¹ * d = 1 := f.injective h1
  have h3 : d = a := by
    have := congrArg (a * ·) h2
    simp only [mul_one, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul] at this
    exact this
  exact ha (h3 ▸ hd)

 
theorem valuation_lt_one_iff' (A : ValuationSubring L) (x : L) :
    A.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ A := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]

 
theorem lt_one_comap_iff (f : L →+* Ω) {V : ValuationSubring L} {𝒱 : ValuationSubring Ω}
    (h𝒱 : ∀ a : L, f a ∈ 𝒱 ↔ a ∈ V) (a : L) : 𝒱.valuation (f a) < 1 ↔ V.valuation a < 1 := by
  rw [valuation_lt_one_iff', valuation_lt_one_iff', ← map_inv₀, h𝒱, map_eq_zero]

 
theorem valuation_eq_one_of_mem_of_inv_mem (A : ValuationSubring L) {x : L} (hx0 : x ≠ 0)
    (hx : x ∈ A) (hxi : x⁻¹ ∈ A) : A.valuation x = 1 := by
  have h1 := (A.valuation_le_one_iff x).2 hx
  rcases lt_or_eq_of_le h1 with h | h
  · exfalso
    rcases (valuation_lt_one_iff' A x).1 h with h0 | h0
    · exact hx0 h0
    · exact h0 hxi
  · exact h


 
theorem coeff_lt_one_of_root (A : ValuationSubring L) {p : L[X]} {n : ℕ} (hn : 1 ≤ n)
    (hdeg : p.natDegree ≤ n) (hc : ∀ j, A.valuation (p.coeff j) ≤ 1) {z : L}
    (hz : 1 < A.valuation z) (hroot : p.eval z = 0) : A.valuation (p.coeff n) < 1 := by
  set v := A.valuation
  by_contra hlt
  have h1 : v (p.coeff n) = 1 := le_antisymm (hc n) (not_lt.mp hlt)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ] at hroot
  have hz0 : (0 : _) < v z := lt_trans zero_lt_one hz
  have hlow : v (∑ j ∈ Finset.range n, p.coeff j * z ^ j) < v z ^ n := by
    apply Valuation.map_sum_lt _ (pow_ne_zero _ hz0.ne')
    intro j hj
    rw [Finset.mem_range] at hj
    rw [map_mul, map_pow]
    calc v (p.coeff j) * v z ^ j ≤ 1 * v z ^ j := by gcongr; exact hc j
      _ = v z ^ j := one_mul _
      _ < v z ^ n := pow_lt_pow_right₀ hz hj
  have htop : v (p.coeff n * z ^ n) = v z ^ n := by rw [map_mul, map_pow, h1, one_mul]
  have hsum : v ((∑ j ∈ Finset.range n, p.coeff j * z ^ j) + p.coeff n * z ^ n) = v z ^ n := by
    rw [Valuation.map_add_eq_of_lt_right _ (htop ▸ hlow), htop]
  rw [hroot, map_zero] at hsum
  exact (pow_ne_zero _ hz0.ne') hsum.symm


 
theorem not_two_bad (A : ValuationSubring L) (lam s₀ s₁ : L) (hs₀ : A.valuation s₀ ≤ 1)
    (hs : A.valuation (s₀ - s₁) = 1) (h0 : A.valuation (1 + lam * s₀) < 1)
    (h1 : A.valuation (1 + lam * s₁) < 1) : False := by
  set v := A.valuation
  have hlam1 : v (lam * (s₀ - s₁)) < 1 := by
    have : lam * (s₀ - s₁) = (1 + lam * s₀) - (1 + lam * s₁) := by ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h0 h1)
  have hlam : v lam < 1 := by rwa [map_mul, hs, mul_one] at hlam1
  have hls : v (lam * s₀) < 1 := by
    rw [map_mul]
    calc v lam * v s₀ ≤ v lam * 1 := by gcongr
      _ = v lam := mul_one _
      _ < 1 := hlam
  have : (1 : L) = (1 + lam * s₀) - lam * s₀ := by ring
  have h := lt_of_le_of_lt (Valuation.map_sub v (1 + lam * s₀) (lam * s₀)) (max_lt h0 hls)
  rw [← this, map_one] at h
  exact lt_irrefl _ h


 
theorem exists_scaling [IsAlgClosed L] (A : ValuationSubring L) {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (e : ι → ℕ) (he : ∀ i ∈ s, 0 < e i) (c : ι → L) (hc : ∀ i ∈ s, c i ≠ 0) :
    ∃ lam : L, (∀ i ∈ s, A.valuation (c i * lam ^ e i) ≤ 1) ∧
      ∃ i ∈ s, A.valuation (c i * lam ^ e i) = 1 := by
  classical
  have hμ : ∀ i, ∃ μ : L, i ∈ s → μ ^ e i = (c i)⁻¹ := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (c i)⁻¹ (he i hi)
      exact ⟨μ, fun _ => hμ⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose μ hμ using hμ
  obtain ⟨i₀, hi₀, hmin⟩ := s.exists_min_image (fun i => A.valuation (μ i)) hs
  refine ⟨μ i₀, fun i hi => ?_, i₀, hi₀, ?_⟩
  · rw [map_mul, map_pow]
    calc A.valuation (c i) * A.valuation (μ i₀) ^ e i
        ≤ A.valuation (c i) * A.valuation (μ i) ^ e i :=
          mul_le_mul_right (pow_le_pow_left₀ zero_le' (hmin i hi) _) _
      _ = 1 := by rw [← map_pow, hμ i hi, ← map_mul, mul_inv_cancel₀ (hc i hi), map_one]
  · rw [hμ i₀ hi₀, mul_inv_cancel₀ (hc i₀ hi₀), map_one]

end RationalFibre.IC
