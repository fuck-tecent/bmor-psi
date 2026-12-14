import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.OnePole.Residue

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/OnePole/TwoDisc.lean
-/

open Polynomial IsLocalRing

namespace RationalFibre.OnePole

variable {K' Ω : Type*} [Field K'] [Field Ω] [Algebra K' Ω]

 
def GoodCoord (O : ValuationSubring K') (g : K'[X]) (a lam : K') : Prop :=
  (∀ i, (g.comp (C a + C lam * X)).coeff i ∈ O) ∧
    ∃ i, 1 ≤ i ∧ O.valuation ((g.comp (C a + C lam * X)).coeff i) = 1

 
theorem not_goodCoord_of_integral (O : ValuationSubring K') {g : K'[X]} {a μ lam : K'} (hμ : μ ≠ 0)
    (hP : ∀ i, (g.comp (C a + C μ * X)).coeff i ∈ O) (hr : O.valuation (lam / μ) < 1)
    (h : GoodCoord O g a lam) : False := by
  obtain ⟨-, i, hi, hv⟩ := h
  have hμl : μ * (lam / μ) = lam := by field_simp
  have hcomp : g.comp (C a + C lam * X) = (g.comp (C a + C μ * X)).comp (C (lam / μ) * X) := by
    rw [comp_assoc]
    congr 1
    simp only [add_comp, mul_comp, C_comp, X_comp]
    rw [← mul_assoc, ← C_mul, hμl]
  rw [hcomp, comp_C_mul_X_coeff, map_mul, map_pow] at hv
  have h1 : O.valuation ((g.comp (C a + C μ * X)).coeff i) ≤ 1 := (O.valuation_le_one_iff _).2 (hP i)
  have h2 : O.valuation (lam / μ) ^ i < 1 := pow_lt_one₀ zero_le' hr (by omega)
  have h3 : O.valuation ((g.comp (C a + C μ * X)).coeff i) * O.valuation (lam / μ) ^ i < 1 :=
    calc _ ≤ 1 * O.valuation (lam / μ) ^ i := by gcongr
      _ < 1 := by rw [one_mul]; exact h2
  rw [hv] at h3
  exact lt_irrefl _ h3


 
theorem false_of_not_integral [IsAlgClosed Ω] (O : ValuationSubring K') (𝒪 : ValuationSubring Ω)
    [CharZero (ResidueField 𝒪)] (h𝒪 : ∀ z, algebraMap K' Ω z ∈ 𝒪 ↔ z ∈ O) {g : K'[X]}
    (hcrit : ∀ θ : Ω, aeval θ (derivative g) = 0 → aeval θ g ∈ 𝒪) {a μ : K'} (hμ : μ ≠ 0)
    (hnot : ∃ i, (g.comp (C a + C μ * X)).coeff i ∉ O)
    (h0 : g.eval a ∈ O) (h1 : g.eval (a + μ) ∈ O) : False := by
  set ι := algebraMap K' Ω with hι
  set P := g.comp (C a + C μ * X) with hPdef
  have hPne : P ≠ 0 := by
    rintro h
    obtain ⟨i, hi⟩ := hnot
    rw [h, coeff_zero] at hi
    exact hi O.zero_mem
  obtain ⟨j, hj, hmax⟩ :=
    P.support.exists_max_image (fun i => O.valuation (P.coeff i)) (nonempty_support_iff.2 hPne)
  set β := P.coeff j with hβdef
  have hβ0 : β ≠ 0 := mem_support_iff.1 hj
  have hβ : 1 < O.valuation β := by
    obtain ⟨i, hi⟩ := hnot
    have hi0 : P.coeff i ≠ 0 := fun h => hi (h ▸ O.zero_mem)
    have : 1 < O.valuation (P.coeff i) := by rw [← not_le, O.valuation_le_one_iff]; exact hi
    exact lt_of_lt_of_le this (hmax i (mem_support_iff.2 hi0))
  have hβi : O.valuation β⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hβ
  
  have hsmall : ∀ x ∈ O, O.valuation (β⁻¹ * x) < 1 := by
    intro x hx
    rw [map_mul]
    calc O.valuation β⁻¹ * O.valuation x ≤ O.valuation β⁻¹ * 1 := by
          gcongr; exact (O.valuation_le_one_iff _).2 hx
      _ < 1 := by rw [mul_one]; exact hβi
  set P₀ := C β⁻¹ * P with hP₀def
  have hP₀ : ∀ i, P₀.coeff i ∈ O := by
    intro i
    rw [hP₀def, coeff_C_mul, ← O.valuation_le_one_iff, map_mul]
    by_cases hi : P.coeff i = 0
    · rw [hi, map_zero, mul_zero]; exact zero_le'
    · calc O.valuation β⁻¹ * O.valuation (P.coeff i) ≤ O.valuation β⁻¹ * O.valuation β := by
            gcongr; exact hmax i (mem_support_iff.2 hi)
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hβ0, map_one]
  set Pm := P₀.map ι with hPm
  have hev : ∀ y : K', Pm.eval (ι y) = ι (P₀.eval y) := fun y => eval_map_apply _ y
  have hP₀ev : ∀ y : K', P₀.eval y = β⁻¹ * g.eval (a + μ * y) := by
    intro y; rw [hP₀def, hPdef]; simp [eval_comp]
  
  have hPmc : ∀ i, Pm.coeff i ∈ 𝒪 := by
    intro i; rw [hPm, coeff_map, h𝒪]; exact hP₀ i
  have hPmu : ∃ i, 𝒪.valuation (Pm.coeff i) = 1 := by
    refine ⟨j, ?_⟩
    rw [hPm, coeff_map, hP₀def, coeff_C_mul, ← hβdef, inv_mul_cancel₀ hβ0, map_one, map_one]
  have hPm0 : 𝒪.valuation (Pm.eval 0) < 1 := by
    have := hev 0
    rw [map_zero] at this
    rw [this, IC.lt_one_comap_iff ι h𝒪, hP₀ev, mul_zero, add_zero]
    exact hsmall _ h0
  have hPm1 : 𝒪.valuation (Pm.eval 1) < 1 := by
    have := hev 1
    rw [map_one] at this
    rw [this, IC.lt_one_comap_iff ι h𝒪, hP₀ev, mul_one]
    exact hsmall _ h1
  obtain ⟨σ, -, hσd, hσv⟩ := exists_crit_unit 𝒪 hPmc hPmu hPm0 (map_one _) hPm1
  
  set θ := ι a + ι μ * σ with hθ
  have hPmσ : Pm.eval σ = ι β⁻¹ * aeval θ g := by
    rw [hPm, hι, eval_map_algebraMap, hP₀def, hPdef, map_mul, aeval_C, aeval_comp]
    congr 2
    simp [hθ, hι]
  have hdσ : Pm.derivative.eval σ = ι β⁻¹ * (ι μ * aeval θ (derivative g)) := by
    rw [hPm, derivative_map, hι, eval_map_algebraMap, hP₀def, hPdef, derivative_C_mul, derivative_comp,
      map_mul, map_mul, aeval_C, aeval_comp]
    simp [hθ, hι]
  have hβι : ι β⁻¹ ≠ 0 := (map_ne_zero ι).2 (inv_ne_zero hβ0)
  have hμι : ι μ ≠ 0 := (map_ne_zero ι).2 hμ
  have hcθ : aeval θ (derivative g) = 0 := by
    rw [hσd] at hdσ
    rcases mul_eq_zero.1 hdσ.symm with h | h
    · exact absurd h hβι
    · rcases mul_eq_zero.1 h with h' | h'
      · exact absurd h' hμι
      · exact h'
  have hg𝒪 := (𝒪.valuation_le_one_iff _).2 (hcrit θ hcθ)
  have hlt : 𝒪.valuation (ι β⁻¹) < 1 := (IC.lt_one_comap_iff ι h𝒪 _).2 hβi
  have : 𝒪.valuation (Pm.eval σ) < 1 := by
    rw [hPmσ, map_mul]
    calc 𝒪.valuation (ι β⁻¹) * 𝒪.valuation (aeval θ g) ≤ 𝒪.valuation (ι β⁻¹) * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact hlt
  rw [hσv] at this
  exact lt_irrefl _ this

 
theorem GoodCoord.eval_mem {O : ValuationSubring K'} {g : K'[X]} {a lam : K'} (h : GoodCoord O g a lam) :
    g.eval a ∈ O := by
  have := h.1 0
  rw [coeff_zero_eq_eval_zero, eval_comp] at this
  simpa using this

 
theorem two_disc_aux [IsAlgClosed Ω] (O : ValuationSubring K') (𝒪 : ValuationSubring Ω)
    [CharZero (ResidueField 𝒪)] (h𝒪 : ∀ z, algebraMap K' Ω z ∈ 𝒪 ↔ z ∈ O) {g : K'[X]}
    (hcrit : ∀ θ : Ω, aeval θ (derivative g) = 0 → aeval θ g ∈ 𝒪) {a₁ a₂ lam₁ lam₂ : K'}
    (hl₁ : lam₁ ≠ 0) (h₁ : GoodCoord O g a₁ lam₁) (h₂ : GoodCoord O g a₂ lam₂)
    (h21 : lam₂ / lam₁ ∈ O) : lam₁ / lam₂ ∈ O ∧ (a₁ - a₂) / lam₁ ∈ O := by
  by_cases hδ : (a₁ - a₂) / lam₁ ∈ O
  · by_cases h12 : lam₁ / lam₂ ∈ O
    · exact ⟨h12, hδ⟩
    · exfalso
      
      have hr : O.valuation (lam₂ / lam₁) < 1 := by
        rw [IC.valuation_lt_one_iff']; right; rwa [inv_div]
      refine not_goodCoord_of_integral O hl₁ ?_ hr h₂
      have hs : g.comp (C a₂ + C lam₁ * X) =
          (g.comp (C a₁ + C lam₁ * X)).comp (X - C ((a₁ - a₂) / lam₁)) := by
        rw [comp_assoc]
        congr 1
        simp only [add_comp, mul_comp, C_comp, X_comp]
        have e : a₂ = a₁ - lam₁ * ((a₁ - a₂) / lam₁) := by field_simp; ring
        conv_lhs => rw [e]
        rw [C_sub, C_mul]
        ring
      intro i
      rw [hs]
      refine coeff_comp_mem O h₁.1 (fun n => ?_) i
      rw [coeff_sub]
      refine sub_mem ?_ ?_
      · rw [coeff_X]
        split_ifs
        exacts [O.one_mem, O.zero_mem]
      · rw [coeff_C]
        split_ifs
        exacts [hδ, O.zero_mem]
  · exfalso
    
    have hδ0 : a₁ - a₂ ≠ 0 := by
      intro h; apply hδ; rw [h, zero_div]; exact O.zero_mem
    have hsm : O.valuation (lam₁ / (a₁ - a₂)) < 1 := by
      rw [IC.valuation_lt_one_iff']; right; rwa [inv_div]
    have hr : O.valuation (lam₂ / (a₁ - a₂)) < 1 := by
      have e : lam₂ / (a₁ - a₂) = (lam₂ / lam₁) * (lam₁ / (a₁ - a₂)) := by field_simp
      rw [e, map_mul]
      calc O.valuation (lam₂ / lam₁) * O.valuation (lam₁ / (a₁ - a₂))
          ≤ 1 * O.valuation (lam₁ / (a₁ - a₂)) := by
            gcongr; exact (O.valuation_le_one_iff _).2 h21
        _ < 1 := by rw [one_mul]; exact hsm
    by_cases hint : ∀ i, (g.comp (C a₂ + C (a₁ - a₂) * X)).coeff i ∈ O
    · exact not_goodCoord_of_integral O hδ0 hint hr h₂
    · push Not at hint
      refine false_of_not_integral O 𝒪 h𝒪 hcrit hδ0 hint h₂.eval_mem ?_
      have e : a₂ + (a₁ - a₂) = a₁ := by ring
      rw [e]
      exact h₁.eval_mem


 
theorem two_disc [IsAlgClosed Ω] (O : ValuationSubring K') (𝒪 : ValuationSubring Ω)
    [CharZero (ResidueField 𝒪)] (h𝒪 : ∀ z, algebraMap K' Ω z ∈ 𝒪 ↔ z ∈ O) {g : K'[X]}
    (hcrit : ∀ θ : Ω, aeval θ (derivative g) = 0 → aeval θ g ∈ 𝒪) {a₁ a₂ lam₁ lam₂ : K'}
    (hl₁ : lam₁ ≠ 0) (hl₂ : lam₂ ≠ 0) (h₁ : GoodCoord O g a₁ lam₁) (h₂ : GoodCoord O g a₂ lam₂) :
    O.valuation (lam₁ / lam₂) = 1 ∧ (a₁ - a₂) / lam₁ ∈ O := by
  rcases O.mem_or_inv_mem (lam₂ / lam₁) with h | h
  · obtain ⟨h12, hδ⟩ := two_disc_aux O 𝒪 h𝒪 hcrit hl₁ h₁ h₂ h
    exact ⟨IC.valuation_eq_one_of_mem_of_inv_mem O (div_ne_zero hl₁ hl₂) h12 (by rwa [inv_div]), hδ⟩
  · rw [inv_div] at h
    obtain ⟨h21, hδ⟩ := two_disc_aux O 𝒪 h𝒪 hcrit hl₂ h₂ h₁ h
    refine ⟨IC.valuation_eq_one_of_mem_of_inv_mem O (div_ne_zero hl₁ hl₂) h (by rwa [inv_div]), ?_⟩
    have e : (a₁ - a₂) / lam₁ = -((a₂ - a₁) / lam₂) * (lam₂ / lam₁) := by
      field_simp
      ring
    rw [e]
    exact O.mul_mem _ _ (O.neg_mem _ hδ) h21

end RationalFibre.OnePole
